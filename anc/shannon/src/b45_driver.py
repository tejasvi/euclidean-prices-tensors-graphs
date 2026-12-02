"""Scheduler to finish the B(4^5) decision (orthant family of 33-packings in coC9^{x5}).
Limits (user): <= 4 solver processes (2 while 1-min load stays > 500), nice 19, threads 1, 2 CPU-hour cap per
sub-case (ulimit -t), capped sub-cases split 4-way on the next free entry and re-queued, hard stop at 52 CPU-hours.
Files: out_c9_5d/b45_results.log (one line per finished task), out_c9_5d/b45_status.txt (rewritten every poll),
out_c9_5d/b45_FINAL.txt (written once at the end: DONE / GOOD / BUDGET STOP)."""
import os, re, signal, subprocess, time, resource
os.chdir(os.path.dirname(os.path.abspath(__file__)))
CAP = int(os.environ.get('B45_CAP', 7200)); BUDGET = float(os.environ.get('B45_BUDGET', 52 * 3600)); POLL = int(os.environ.get('B45_POLL', 30))
NK = os.environ.get('B45_NK', '4 5'); PFX = os.environ.get('B45_PFX', 'out_c9_5d/b45')
TICK = os.sysconf('SC_CLK_TCK')
ENV = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', RAYON_NUM_THREADS='1')
RES, STATUS, FINAL = PFX + '_results.log', PFX + '_status.txt', PFX + '_FINAL.txt'
PRIORITY = [(16, j) for j in range(4)] + [(c, j) for c, own in ((1, 0), (2, 1), (4, 2), (8, 3)) for j in range(5) if j != own] \
           + [(31, j) for j in range(5)] + [(c, j) for c in (3, 5, 6, 9, 10, 12, 17, 18, 20, 24) for j in range(5)]
queue = []
for line in open(os.environ.get('B45_TASKS', 'out_c9_5d/decide_b45.log')):
    m = re.match(r'B\(\d\^\d\) case \[([0-9 ]+)\] FIX=(\S*): UNKNOWN', line)
    if m: queue.append((m.group(1), m.group(2), 0))
def children(s, fix):
    have = set(tuple(map(int, t.split(':')[:2])) for t in fix.split(';') if t)
    for (c, j) in PRIORITY:
        if (c, j) not in have: return [(s, fix + f';{c}:{j}:{v}') for v in range(1, 5)]
    return []
running = {}          # pid -> dict(task, proc, start, cpu, stopped)
cpu_done = 0.0; n_ng = n_split = 0; hi = lo = 0; limit = 4; t_start = time.time()
def log(msg):
    with open(RES, 'a') as f: f.write(msg + '\n')
def proc_cpu(pid):
    try:
        f = open(f'/proc/{pid}/stat').read().rsplit(')', 1)[1].split()
        return (int(f[11]) + int(f[12])) / TICK
    except Exception: return None
def launch(task):
    s, fix, lvl = task
    cmd = f'ulimit -c 0; ulimit -t {CAP}; exec nice -n 19 ../.venv/bin/python goodbox_mu2.py {NK} "{s}" 1000000'
    p = subprocess.Popen(['bash', '-c', cmd], env=dict(ENV, FIX=fix), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    running[p.pid] = dict(task=task, proc=p, start=time.time(), cpu=0.0, stopped=False)
def finish(final_msg):
    for r in running.values():
        try: r['proc'].kill()
        except Exception: pass
    open(FINAL, 'w').write(final_msg + '\n')
log(f'# driver start {time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())} UTC, {len(queue)} tasks')
while True:
    # 1. load control (hysteresis: 3 consecutive readings)
    load1 = float(open('/proc/loadavg').read().split()[0])
    hi, lo = (hi + 1, 0) if load1 > 500 else (0, lo + 1)
    if hi >= 3: limit = 2
    if lo >= 3: limit = 4
    active = [pid for pid, r in running.items() if not r['stopped']]
    if len(active) > limit:
        for pid in sorted(active, key=lambda p: running[p]['start'])[limit:]:
            os.kill(pid, signal.SIGSTOP); running[pid]['stopped'] = True
    elif len(active) < limit:
        for pid in [p for p, r in running.items() if r['stopped']][:limit - len(active)]:
            os.kill(pid, signal.SIGCONT); running[pid]['stopped'] = False
    # 2. collect finished
    for pid in list(running):
        r = running[pid]; c = proc_cpu(pid)
        if c is not None: r['cpu'] = c
        if r['proc'].poll() is None: continue
        out = r['proc'].stdout.read(); rc = r['proc'].returncode; s, fix, lvl = r['task']
        cpu_done += r['cpu']; del running[pid]
        if ': GOOD' in out:
            log(out.strip()); finish('GOOD FOUND ' + out.strip()); raise SystemExit
        if 'NOT GOOD' in out:
            n_ng += 1; log(f'NOT GOOD [{s}] FIX={fix} cpu={r["cpu"]:.0f}s lvl={lvl}')
        else:   # CPU cap (SIGXCPU/SIGKILL) or other failure -> split
            ch = children(s, fix); n_split += 1
            log(f'CAP/ERR rc={rc} [{s}] FIX={fix} cpu={r["cpu"]:.0f}s lvl={lvl} -> {len(ch)} children')
            if not ch: finish(f'ERROR: cannot split [{s}] FIX={fix}'); raise SystemExit
            queue[0:0] = [(cs, cf, lvl + 1) for cs, cf in ch]
    # 3. budget
    used = cpu_done + sum(r['cpu'] for r in running.values())
    if used >= BUDGET:
        rem = [f'[{r["task"][0]}] {r["task"][1]}' for r in running.values()] + [f'[{t[0]}] {t[1]}' for t in queue]
        finish(f'BUDGET STOP at {used/3600:.2f} CPU-h; NOT GOOD {n_ng}; open tasks {len(rem)}:\n' + '\n'.join(rem)); raise SystemExit
    # 4. launch
    while queue and len(running) < 4 and len([1 for r in running.values() if not r['stopped']]) < limit:
        launch(queue.pop(0))
    with open(STATUS, 'w') as f:
        f.write(f'{time.strftime("%H:%M:%S", time.gmtime())} UTC load1={load1:.0f} limit={limit} running={len(running)} '
                f'(stopped {sum(r["stopped"] for r in running.values())}) queue={len(queue)} NOT_GOOD={n_ng} splits={n_split} '
                f'cpu_used={used/3600:.2f}h of 52h wall={(time.time()-t_start)/3600:.2f}h\n')
    if not queue and not running:
        finish(f'DONE: all tasks NOT GOOD ({n_ng} leaves, {n_split} splits, {used/3600:.2f} CPU-h) => B(4^5) is NOT good'); raise SystemExit
    time.sleep(POLL)
