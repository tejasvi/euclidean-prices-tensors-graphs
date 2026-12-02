"""Scheduler used for the verification runs of 2026-12-01/02; kept as a record, not needed to check the results.
It ran (L) the LRAT certifications of 39 subcase formulas via lrat_task.sh, (R) the full coC7 re-run with subq in 40 chunks,
and (S) SAT cross-check samples via prof_mvq.py.  This copy differs from the run version only in: this header, tool paths
from environment variables (SUBQ, PYTHON; lrat_task.sh reads CADICAL, CAKE_LPR, PYTHON), removal of a slot reserved for a
separate pilot run, and parsing of the final END line of each chunk (the run version summed the first progress line, so
its FINAL.txt count is wrong; the per-chunk KEY R lines in results.txt are authoritative)."""
import os, re, signal, subprocess, time, resource, glob
os.chdir(os.path.dirname(os.path.abspath(__file__)))
CAP_L, BUDGET, POLL, MAXP = 4 * 3600, 75 * 3600, 30, 4
TICK = os.sysconf('SC_CLK_TCK')
PRIORITY = [(16, j) for j in range(4)] + [(c, j) for c, own in ((1, 0), (2, 1), (4, 2), (8, 3)) for j in range(5) if j != own] \
           + [(31, j) for j in range(5)] + [(c, j) for c in (3, 5, 6, 9, 10, 12, 17, 18, 20, 24) for j in range(5)]
def lid(s, f):
    import hashlib; return hashlib.sha256(f"{s}|{f}\n".encode()).hexdigest()[:12]
# ---- task list
done_keys = set()
if os.path.exists('results.txt'):
    for l in open('results.txt'):
        if l.startswith('KEY '): done_keys.add(l.split()[1])
pilot_ok = set(l.split()[0] for l in open('../drat_pilot/results.txt') if 'VERIFIED UNSAT' in l) if os.path.exists('../drat_pilot/results.txt') else set()
leaves = [tuple(l.rstrip('\n').split('|')) for l in open('../drat_test/leaves.txt')][31:]          # 40 subcase leaves
cpu_old = {}
for l in open('../out_c9_5d/b45_results.log'):
    m = re.match(r'NOT GOOD \[([0-9 ]+)\] FIX=(\S+) cpu=(\d+)s', l)
    if m: cpu_old[(m.group(1), m.group(2))] = int(m.group(3))
pilot_hard = ('1 1 1 2 4', '1:0:3;2:1:3;4:2:3;8:3:2;16:4:1')
L = [lf for lf in leaves if lid(*lf) not in pilot_ok and lf != pilot_hard]
L.sort(key=lambda lf: -cpu_old.get(lf, 600))
L.append(pilot_hard)                       # last: skipped if the pilot run verified it meanwhile
queue = [('L', s, f) for s, f in L] + [('R', c, '') for c in sorted(os.listdir('r7chunks'))] + \
        [('S', c, '') for c in sorted(os.listdir('sat')) if re.match(r'q[79]s_\d\d$', c)]
queue = [t for t in queue if f'{t[0]}:{t[1]}:{t[2]}' not in done_keys]
nL_total = sum(1 for t in queue if t[0] == 'L')
def cmd(t):
    k, a, b = t
    if k == 'L': return f'./lrat_task.sh "{a}|{b}" {CAP_L}'
    if k == 'R': return f'nice -n 19 {os.environ.get("SUBQ", "./subq")} 7 0 1 2 4 8 < r7chunks/{a}'
    q = 7 if a.startswith('q7') else 9; idx = int(a[-2:])
    nosym = (q == 7 and idx >= 8) or (q == 9 and idx >= 4)
    lb, cap = ('2', '4') if q == 7 else ('1', '5')
    return (f'{"NOSYM=1 " if nosym else ""}Q={q} LB={lb} CAP={cap} WCAP=8 nice -n 19 {os.environ.get("PYTHON", "python3")} ./prof_mvq.py sat/{a} 0 1')
ENV = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', RAYON_NUM_THREADS='1')
running = {}     # pgid -> dict
def tree_cpu(pgid):
    tot = 0.0
    for d in os.listdir('/proc'):
        if not d.isdigit(): continue
        try:
            f = open(f'/proc/{d}/stat').read().rsplit(')', 1)[1].split()
            if int(f[2]) == pgid: tot += (int(f[11]) + int(f[12])) / TICK
        except Exception: pass
    return tot
def log(x):
    with open('results.txt', 'a') as fh: fh.write(x + '\n')
def write(name, text): open(name, 'w').write(text + '\n')
def children(s, f):
    have = set(tuple(map(int, t.split(':')[:2])) for t in f.split(';') if t)
    for (c, j) in PRIORITY:
        if (c, j) not in have: return [('L', s, f + f';{c}:{j}:{v}') for v in range(1, 5)]
    return []
cpu_done_base = resource.getrusage(resource.RUSAGE_CHILDREN); hi = lo = 0; limit = MAXP; t0 = time.time()
nLok = sum(1 for k in done_keys if k.startswith('L:')); nLcap = 0; r7 = [0, 0]; sat = {}
log(f'# driver start {time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())} UTC; queue {len(queue)} tasks')
while True:
    load1 = float(open('/proc/loadavg').read().split()[0])
    hi, lo = (hi + 1, 0) if load1 > 500 else (0, lo + 1)
    if hi >= 3: limit = 2
    if lo >= 3: limit = MAXP
    pilot_alive = False
    slots = limit - (1 if pilot_alive else 0)
    active = [g for g, r in running.items() if not r['stopped']]
    if len(active) > slots:
        for g in sorted(active, key=lambda g: running[g]['start'])[max(slots, 0):]:
            os.killpg(g, signal.SIGSTOP); running[g]['stopped'] = True
    elif len(active) < slots:
        for g in [g for g, r in running.items() if r['stopped']][:slots - len(active)]:
            os.killpg(g, signal.SIGCONT); running[g]['stopped'] = False
    for g in list(running):
        r = running[g]; r['cpu'] = max(r['cpu'], tree_cpu(g))
        if r['proc'].poll() is None: continue
        out = open(r['out']).read(); k, a, b = r['task']; del running[g]
        key = f'{k}:{a}:{b}'
        if k == 'L':
            if 'VERIFIED UNSAT' in out:
                nLok += 1; log(f'KEY {key} ' + out.strip().splitlines()[-1])
            elif ' CAP ' in out:
                ch = children(a, b); nLcap += 1; log(f'SPLIT {key} -> {len(ch)} children :: ' + out.strip()[-200:])
                queue[0:0] = ch; nL_total += len(ch)
            else:
                log(f'LERR {key} :: ' + out.strip()[-300:])
        elif k == 'R':
            m = re.search(r'done=(\d+) sat=(\d+)', out.strip().splitlines()[-1] if out.strip() else '')
            if m: r7[0] += int(m.group(1)); r7[1] += int(m.group(2)); log(f'KEY {key} ' + out.strip().splitlines()[-1])
            else: log(f'RERR {key} :: ' + out.strip()[-300:])
            if 'FOUND' in out: log(f'R-FOUND {key} :: ' + out[:2000])
        else:
            m = re.search(r'done=(\d+) found=(\d+)', out)
            if m: sat[a] = (int(m.group(1)), int(m.group(2))); log(f'KEY {key} ' + out.strip().splitlines()[-1])
            else: log(f'SERR {key} :: ' + out.strip()[-300:])
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    used = (ru.ru_utime + ru.ru_stime - cpu_done_base.ru_utime - cpu_done_base.ru_stime) + sum(r['cpu'] for r in running.values())
    Lleft = sum(1 for t in queue if t[0] == 'L') + sum(1 for r in running.values() if r['task'][0] == 'L')
    if Lleft == 0 and not os.path.exists('LRAT_DONE.txt') and not (pilot_alive and pilot_hard in L):
        write('LRAT_DONE.txt', f'{time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())} UTC  LRAT leaves verified this run: {nLok}, splits: {nLcap}')
    Rleft = sum(1 for t in queue if t[0] == 'R') + sum(1 for r in running.values() if r['task'][0] == 'R')
    if Rleft == 0 and not os.path.exists('R7_DONE.txt'):
        write('R7_DONE.txt', f'{time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())} UTC  coC7 re-run: done {r7[0]} sat {r7[1]}')
    if used >= BUDGET:
        for g in running:
            try: os.killpg(g, signal.SIGKILL)
            except Exception: pass
        write('FINAL.txt', f'BUDGET STOP at {used/3600:.2f} CPU-h; open tasks: ' + ', '.join(f'{t[0]}:{t[1]}:{t[2]}' for t in queue + [r["task"] for r in running.values()]))
        raise SystemExit
    while queue and len([1 for r in running.values() if not r['stopped']]) < slots and len(running) < MAXP:
        t = queue.pop(0)
        if t[0] == 'L' and (t[1], t[2]) == pilot_hard:
            pilot_ok = set(l.split()[0] for l in open('../drat_pilot/results.txt') if 'VERIFIED UNSAT' in l)
            if pilot_alive: queue.append(t); break        # wait for the pilot to decide this leaf
            if lid(*pilot_hard) in pilot_ok:
                nLok += 1; log(f'KEY L:{t[1]}:{t[2]} verified in pilot (drat_pilot/results.txt)'); continue
        outf = f'logs_{len(os.listdir(".")) % 100000}_{int(time.time()*1000) % 10**9}.out'
        os.makedirs('tasklogs', exist_ok=True); outf = 'tasklogs/' + outf
        p = subprocess.Popen(['bash', '-c', cmd(t)], env=ENV, stdout=open(outf, 'w'), stderr=subprocess.STDOUT, start_new_session=True)
        running[p.pid] = dict(task=t, proc=p, start=time.time(), cpu=0.0, stopped=False, out=outf)
    write('status.txt', f'{time.strftime("%H:%M:%S", time.gmtime())} UTC load1={load1:.0f} limit={limit} pilot_alive={pilot_alive} running={len(running)} '
          f'(stopped {sum(r["stopped"] for r in running.values())}) queue={len(queue)} [L left {Lleft}, R left {Rleft}] '
          f'L_verified={nLok} L_splits={nLcap} R7 done={r7[0]} sat={r7[1]} SAT samples={len(sat)} cpu_used={used/3600:.2f}h/75h wall={(time.time()-t0)/3600:.2f}h')
    if not queue and not running:
        tot = sum(v[0] for v in sat.values()); fnd = sum(v[1] for v in sat.values())
        write('FINAL.txt', f'DONE {time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())} UTC: LRAT verified {nLok} (splits {nLcap}); '
              f'coC7 re-run done {r7[0]} sat {r7[1]}; SAT samples {tot} matrices, found {fnd}; cpu {used/3600:.2f} h')
        raise SystemExit
    time.sleep(POLL)
