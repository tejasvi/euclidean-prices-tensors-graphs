"""Checks the bookkeeping of Theorem 8.34: census7_partition.json partitions the 853 graphs of
r42_certificates.json into
  metric (status bipartite or certified: part (i)), box (the graphs of box/LIST_box.txt: part (ii)),
  cbar7, subadd, degree_two (part (iii); degree_two by Corollary 8.32), and the open graphs of Remark
  8.35,
and box/LIST_box.txt has a certificate file for every listed case. For every box file it also reads the
configuration and counts the leaves: the class column of LIST_box.txt must match the declared rows (Ptolemaic: use
contained in {T, P, PD}; CAT(0): use contains B or CN), and the leaf counts must match. Standard library only."""
import json, os, sys, lzma
HERE = os.path.dirname(os.path.abspath(__file__))
R = {('G' + r['gid']): r for r in json.load(open(os.path.join(HERE, 'r42_certificates.json')))}
S = json.load(open(os.path.join(HERE, 'census7_partition.json')))
ok = True
def check(c, msg):
    global ok
    print(('OK   ' if c else 'FAIL ') + msg); ok &= bool(c)
box = []; tot_leaves = 0
for line in open(os.path.join(HERE, 'box', 'LIST_box.txt')):
    if line.startswith('#') or not line.strip(): continue
    g, q, L, nf, nl, cls = line.split()
    box.append(g)
    have = sorted(f for f in os.listdir(os.path.join(HERE, 'box', 'certs')) if f.startswith(q + '_F') and f.endswith('.jsonl.xz'))
    check(len(have) == int(nf), f'{g}: {nf} certificate files for {q}')
    uses, leaves = set(), 0
    for f in have:
        with lzma.open(os.path.join(HERE, 'box', 'certs', f), 'rt') as fh:
            cfg = json.loads(fh.readline())['config']
            leaves += sum(1 for line in fh if line.startswith('{"leaf"'))
        check(cfg['graph'] == q and cfg['cap'] == 'edge' and cfg['frame'] == cfg['enorm'] and not cfg.get('sym'),
              f'{f}: graph {q}, cap edge, frame = e*, no symmetry chains')
        uses |= set(cfg.get('use', []))
    if cls == 'Ptolemaic':
        check(uses <= {'T', 'P', 'PD'}, f'{g}: class Ptolemaic and declared rows {sorted(uses)} within T, P, PD')
    else:
        check(cls == 'CAT(0)' and bool(uses & {'B', 'CN'}), f'{g}: class CAT(0) and declared rows {sorted(uses)} include B or CN')
    check(leaves == int(nl), f'{g}: {nl} leaves in LIST_box.txt, {leaves} in the files')
    tot_leaves += leaves
    check(R[g]['L'] == L, f'{g}: L = {L} as in r42_certificates.json')
opn = S['open']['kappa_exceeds_L'] + S['open']['box_unfinished']
parts = dict(metric=S['metric'], box=box, cbar7=S['cbar7'], subadd=S['subadditivity'], degree_two=S['degree_two'], open=opn)
check(sorted(box) == sorted(S['box']), 'box/LIST_box.txt = box part of census7_partition.json')
check(len(R) == 853, '853 graphs in r42_certificates.json')
allp = [g for v in parts.values() for g in v]
check(len(allp) == len(set(allp)) == 853 and set(allp) == set(R), 'the six parts are disjoint and cover all 853 graphs')
check(set(parts['metric']) == {g for g, r in R.items() if r['status'] in ('bipartite', 'certified')}, 'metric part = statuses bipartite/certified (752)')
check(all(R[g]['status'] == 'gap' for g in box + parts['cbar7'] + parts['subadd'] + parts['degree_two'] + parts['open']), 'all other graphs have status gap')
E816 = {tuple(sorted(e)) for e in R['G7.816']['E']}
comp = [(u, v) for u in range(7) for v in range(u + 1, 7) if (u, v) not in E816]
deg = [sum(1 for e in comp if x in e) for x in range(7)]
reach, todo = {0}, [0]
while todo:
    x = todo.pop()
    for u, v in comp:
        for a, b in ((u, v), (v, u)):
            if a == x and b not in reach: reach.add(b); todo.append(b)
check(parts['cbar7'] == ['G7.816'] and len(comp) == 7 and deg == [2] * 7 and len(reach) == 7, 'G7.816 is the complement of the 7-cycle')
check(len(parts['degree_two']) == 11 and len(parts['open']) == 27, 'eleven degree-2 graphs and 27 open graphs')
for g in S['degree_two']:
    E = {tuple(sorted(e)) for e in R[g]['E']}; m = len(E)
    def bip(vs):
        col = {}
        for s0 in vs:
            if s0 in col: continue
            col[s0] = 0; st = [s0]
            while st:
                x = st.pop()
                for u, v in E:
                    for a, b in ((u, v), (v, u)):
                        if a == x and b in vs:
                            if b not in col: col[b] = 1 - col[x]; st.append(b)
                            elif col[b] == col[x]: return False
        return True
    cs = [c for c in range(7) if sum(1 for e in E if c in e) == 2 and bip([v for v in range(7) if v != c])]
    from fractions import Fraction as Fr
    check(bool(cs) and Fr(R[g]['L']) == m - 1 + Fr(1, 4 * (m - 2)), f'{g}: a degree-2 vertex c with G-c bipartite, L = |E|-1+1/(4(|E|-2))')
# subadditivity graphs: E(G) = E1 + E2 with E1 a net (triangle with a pendant edge at each of its vertices) and E2 an
# edge (G7.27, G7.225) or a K4 (G7.768); tau <= 5 + 1 = 6 resp. 4 + 5 = 9 = maxcut = L
SPLIT = {'G7.27': ([(0, 4), (0, 5), (0, 6), (1, 5), (2, 6), (5, 6)], [(3, 6)], 6),
         'G7.225': ([(0, 3), (0, 5), (0, 6), (1, 6), (2, 5), (5, 6)], [(1, 4)], 6),
         'G7.768': ([(0, 5), (1, 3), (1, 4), (1, 5), (3, 5), (3, 6)], [(0, 2), (0, 4), (0, 6), (2, 4), (2, 6), (4, 6)], 9)}
def is_net(E1):
    vs = sorted({x for e in E1 for x in e}); deg = {x: sum(1 for e in E1 if x in e) for x in vs}
    tri = [x for x in vs if deg[x] == 3]; leaves = [x for x in vs if deg[x] == 1]
    return (len(vs) == 6 and len(E1) == 6 and len(tri) == 3 and len(leaves) == 3
            and all(tuple(sorted((a, b))) in E1 for a in tri for b in tri if a < b)
            and len({next(t for t in tri if tuple(sorted((t, l))) in E1) for l in leaves}) == 3)
for g, (E1, E2, val) in SPLIT.items():
    E = {tuple(sorted(e)) for e in R[g]['E']}; E1 = {tuple(sorted(e)) for e in E1}; E2 = {tuple(sorted(e)) for e in E2}
    k4 = len(E2) == 6 and len({x for e in E2 for x in e}) == 4
    check(not (E1 & E2) and E1 | E2 == E and is_net(E1) and (len(E2) == 1 or k4) and R[g]['maxcut'] == val
          and str(R[g]['L']) == str(val) and g in parts['subadd'],
          f'{g}: E = net + {"K4" if k4 else "edge"}, maxcut = L = {val}')
print({k: len(v) for k, v in parts.items()}, 'box leaves', tot_leaves)
print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED'); sys.exit(0 if ok else 1)
