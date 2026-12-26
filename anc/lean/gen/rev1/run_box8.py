#!/usr/bin/env python3
"""run_box8.py ROOT K [K ...] : Lean 2.7 generation run.

For each v8 census graph G7.K, generate its modules with gen_box8.gen_graph8 (packed leaves, covered boxes,
delegation; graphs certified on a weighted false-twin quotient G7.Kq with its twin classes from
data/box/r42_gap_analysis.json, as package 2.6 does), check the file and leaf counts against data/box/LIST_box.txt
(v8), print the totals, and write ROOT/DEPS.txt, the import closure of the generated `Graph` modules.
Optional files in ROOT/gen: BENCH (lines "K i": timing modules for file i of G7.K), NOBUILD (graphs generated but
left out of DEPS.txt), EXTRA (further module names for DEPS.txt), PLAN (lines "K all", "K files i j ...", "K graph",
"K chunks i a b", "K top i": all files and Graph, only the listed files, only Base and Graph, the chunk modules
M_a..M_(b-1) of file i, or the top and file modules of file i; with a PLAN the graphs come from it), STORE (build
folders of earlier units and of the base closure: modules with an .olean there are taken as built and not compiled). The file and
leaf counts of every graph are checked against LIST_box.txt by count_box8.py over whole graphs; here the file count
always, and the leaf count when all files are generated. Standard library only; reads ROOT/data and STORE, writes
only under ROOT.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_gen as RG          # helpers only (best_colouring, full_deps, field, write); its main() is not run
import gen_box8 as G8

ROOT = sys.argv[1]
KS = [int(a) for a in sys.argv[2:]]
DATA = os.path.join(ROOT, 'data')
recs = json.load(open(os.path.join(DATA, 'r42_certificates.json')))
assert len(recs) == 853
edges = []
for k, r in enumerate(recs):
    assert r['gid'] == f'7.{k}' and int(RG.field(r, 'idx')) == k
    edges.append([tuple(e) for e in RG.field(r, 'E')])
listing = [l.split() for l in open(os.path.join(DATA, 'box', 'LIST_box.txt')) if l.strip() and not l.startswith('#')]
assert len(listing) == 83, len(listing)
rows = {r[0]: r for r in listing}
certdir = os.path.join(DATA, 'box', 'certs')
def opt(name):
    f = os.path.join(ROOT, 'gen', name)
    return open(f).read().split() if os.path.exists(f) else []
plan = {}
pl = os.path.join(ROOT, 'gen', 'PLAN')
if os.path.exists(pl):
    for line in open(pl):
        w = line.split()
        if not w:
            continue
        k = int(w[0])
        p_ = plan.setdefault(k, dict(only=set(), chunk_range={}, top=set(), graph=False, all=False))
        if w[1] == 'all':
            p_['all'] = True; p_['graph'] = True
        elif w[1] == 'files':
            p_['only'] |= {int(x) for x in w[2:]}
        elif w[1] == 'graph':
            p_['graph'] = True
        elif w[1] == 'chunks':
            i_, a_, b_ = int(w[2]), int(w[3]), int(w[4])
            p_['only'].add(i_); p_['chunk_range'][i_] = (a_, b_)
        elif w[1] == 'top':
            p_['only'].add(int(w[2])); p_['top'].add(int(w[2]))
        else:
            raise ValueError(line)
    KS = list(plan)
stores = opt('STORE')
bench = {}
b_ = opt('BENCH')
for i in range(0, len(b_), 2):
    bench[int(b_[i])] = int(b_[i + 1])
nobuild = {int(x) for x in opt('NOBUILD')}
gap = {g['gid']: g for g in json.load(open(os.path.join(DATA, 'box', 'r42_gap_analysis.json')))['gap_graphs']}
roots = []
tot = dict(graphs=0, files=0, leaves=0, deleg=0, local_files=0, chunks=0, modules=0)
for k in KS:
    row = rows[f'G7.{k}']
    assert row[5] == 'Ptolemaic', row
    if row[1] == row[0]:                  # certificate graph = census graph
        classes = None
    else:                                 # weighted false-twin quotient G7.kq
        assert row[1] == row[0] + 'q', row
        classes = gap[f'7.{k}']['twin_classes']
    files = sorted(os.path.join(certdir, f) for f in os.listdir(certdir)
                   if f.startswith(row[1] + '_F') and f.endswith('_edge.jsonl.xz'))
    assert len(files) == int(row[3]), (k, len(files), row[3])
    p_ = plan.get(k, dict(only=set(), chunk_range={}, top=set(), graph=True, all=True))
    only = None if p_['all'] else p_['only']
    dl, gmod, st = G8.gen_graph8(ROOT, k, files, edges[k], RG.best_colouring(7, edges[k]),
                                 bench_file=bench.get(k), classes=classes, only_files=only, emit_graph=p_['graph'],
                                 chunk_range=p_['chunk_range'], top_only=frozenset(p_['top']))
    if only is None:
        assert st['leaves'] == int(row[4]), (k, st['leaves'], row[4])
    print(f'G7.{k}:', json.dumps({x: y for x, y in st.items()}), 'modules', len(dl),
          '(not built)' if k in nobuild else '', flush=True)
    tot['graphs'] += 1
    for x in ('files', 'leaves', 'deleg', 'local_files', 'chunks', 'modules'):
        tot[x] += st[x]
    if k not in nobuild:
        roots += [d.split()[0][:-5].replace('/', '.') for d in dl]
print('TOTALS', json.dumps(tot), flush=True)
roots += opt('EXTRA')
def deps_closure(roots):
    """RG.full_deps, except that a module with an .olean in STORE is taken as built (not listed, not descended)."""
    import re
    rx = re.compile(r'^(?:public\s+)?import\s+([A-Za-z0-9_.]+)', re.M)
    built = lambda m: any(os.path.isfile(os.path.join(d, m.replace('.', '/') + '.olean')) for d in stores)
    imps, todo = {}, [m for m in roots if not built(m)]
    while todo:
        m = todo.pop()
        if m in imps:
            continue
        path = os.path.join(ROOT, m.replace('.', '/') + '.lean')
        assert os.path.isfile(path), m
        imps[m] = [i for i in rx.findall(open(path).read()) if i.startswith(('CapsetPaper.', 'AxiomsCheck.'))]
        todo += [i for i in imps[m] if not built(i)]
    order, state = [], {}

    def visit(m):
        if state.get(m) == 2:
            return
        assert state.get(m) != 1, ('cycle', m)
        state[m] = 1
        for i in imps[m]:
            if i in imps:
                visit(i)
        state[m] = 2
        order.append(m)
    for m in sorted(imps):
        visit(m)
    rel = lambda m: m.replace('.', '/') + '.lean'
    return [' '.join([rel(m)] + [rel(i) for i in imps[m]]) for m in order]
RG.write(os.path.join(ROOT, 'DEPS.txt'), deps_closure(roots))
print('DEPS', sum(1 for _ in open(os.path.join(ROOT, 'DEPS.txt'))))
