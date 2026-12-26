#!/usr/bin/env python3
"""regen_v27.py --data DIR [--jobs N] : regenerate the 11,427 certificate modules of Lean package 2.7.

Run from anywhere; the package root is the parent of this gen/ folder. DIR is the folder graphs/census7 of the
version 8 ancillary files of the paper (it holds r42_certificates.json and box/ with LIST_box.txt, the certificate
files and r42_gap_analysis.json).

Each module was generated in the recorded build by one of two pinned versions of the generator, gen/launch/ or
gen/rev1/ (GENERATED_V27_UNITS.tsv names the version for every module). For each version and each graph, this script
runs that version's run_box8.py once, with a PLAN listing the files of that graph made by that version ("K files ..."
in full-file mode, plus "K graph" for the Graph modules, which rev1 made). It refuses to start if any of the
modules already exists in the tree. Each run uses its own scratch folder, which
holds the package's gen/ helpers and the version's two scripts. The scratch folder links CapsetPaper/ to the package's
CapsetPaper/, so the modules are written into the package tree. The launch runs go first, then the rev1 runs. Then
every file listed in GENERATED_V27.sha256 is checked. Exit status 0 iff all hashes match.
Standard library only. Needs about 4 GB of memory per parallel run, and about 3 GB of disk for the modules.
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ap = argparse.ArgumentParser()
ap.add_argument('--data', required=True, help='the folder graphs/census7 of the version 8 ancillary files')
ap.add_argument('--jobs', type=int, default=4, help='parallel generator runs (about 4 GB of memory each)')
args = ap.parse_args()
DATA = os.path.abspath(args.data)
for f in ('r42_certificates.json', 'box/LIST_box.txt', 'box/r42_gap_analysis.json'):
    if not os.path.isfile(os.path.join(DATA, f)):
        sys.exit(f'regen_v27: {f} not found under {DATA}')
BOX8 = re.compile(r'^CapsetPaper/PartII/V27/Box8/G(\d+)q?/(\w+)\.lean$')
need, targets = {}, []
for line in open(os.path.join(ROOT, 'GENERATED_V27_UNITS.tsv')):
    w = line.rstrip('\n').split('\t')
    if w[0] == 'path':
        continue
    path, gen = w[0], w[1]
    targets.append(path)
    m = BOX8.match(path)
    assert m and gen in ('launch', 'rev1'), line
    n = need.setdefault((gen, int(m.group(1))), {'files': set(), 'graph': False})
    name = m.group(2)
    if name.startswith('F'):
        n['files'].add(int(name[1:].split('_')[0]))
    elif name == 'Graph':
        n['graph'] = True

# refuse to run on a tree that already holds any target module: a skipped file would then pass the hash check
present = [path for path in targets if os.path.exists(os.path.join(ROOT, path))]
if present:
    sys.exit(f'regen_v27: {len(present)} of the {len(targets)} target modules already exist (e.g. {present[0]}); '
             'run on a tree without CapsetPaper/PartII/V27/Box8')

def plan(gen, k, n):
    lines = []
    if n['files']:
        lines.append(f"{k} files " + ' '.join(map(str, sorted(n['files']))))
    if n['graph'] or not n['files']:
        assert gen == 'rev1' or not n['files'], (gen, k)   # the launch driver keeps only the last line of a graph
        lines.append(f"{k} graph")
    return '\n'.join(lines) + '\n'

helpers = [f for f in os.listdir(os.path.join(ROOT, 'gen')) if f.endswith('.py') and f != 'regen_v27.py']
tmp = tempfile.mkdtemp(prefix='regen_v27_', dir=ROOT)
def start(job):
    gen, k = job
    s = os.path.join(tmp, f'{gen}_{k}')
    os.makedirs(os.path.join(s, 'gen'))
    for f in helpers:
        shutil.copy(os.path.join(ROOT, 'gen', f), os.path.join(s, 'gen', f))
    for f in ('gen_box8.py', 'run_box8.py'):
        shutil.copy(os.path.join(ROOT, 'gen', gen, f), os.path.join(s, 'gen', f))
    os.symlink(DATA, os.path.join(s, 'data'))
    os.symlink(os.path.join(ROOT, 'CapsetPaper'), os.path.join(s, 'CapsetPaper'))
    open(os.path.join(s, 'gen', 'PLAN'), 'w').write(plan(gen, k, need[job]))
    log = open(os.path.join(tmp, f'log_{gen}_{k}.txt'), 'w')
    return subprocess.Popen([sys.executable, 'gen/run_box8.py', '.'], cwd=s, stdout=log, stderr=subprocess.STDOUT)
failed = []
for gen in ('launch', 'rev1'):
    todo = sorted((j for j in need if j[0] == gen), key=lambda j: -len(need[j]['files']))
    running = {}
    while todo or running:
        while todo and len(running) < args.jobs:
            j = todo.pop(0)
            running[j] = start(j)
        for j, p in list(running.items()):
            if p.poll() is not None:
                del running[j]
                print(f'{j[0]} G7.{j[1]}: rc={p.returncode}', flush=True)
                if p.returncode != 0:
                    failed.append(j)
        time.sleep(1)
if failed:
    sys.exit(f'regen_v27: generator runs failed: {failed} (logs in {tmp})')
ok = bad = 0
for line in open(os.path.join(ROOT, 'GENERATED_V27.sha256')):
    if line.startswith('#') or not line.strip():
        continue
    h, p = line.split()
    f = os.path.join(ROOT, p[2:] if p.startswith('./') else p)
    if os.path.isfile(f) and hashlib.sha256(open(f, 'rb').read()).hexdigest() == h:
        ok += 1
    else:
        bad += 1
        print('MISMATCH or missing:', p)
shutil.rmtree(tmp)
print(f'regen_v27: {ok} files match GENERATED_V27.sha256, {bad} do not')
sys.exit(0 if bad == 0 else 1)
