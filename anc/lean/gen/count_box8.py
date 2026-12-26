#!/usr/bin/env python3
"""count_box8.py DATA OUT.json K [K ...] : whole-graph census of the certificate files of the v8 box graphs G7.K.

For each graph: its files (certificate graph G7.K or G7.Kq, as in data/box/LIST_box.txt), and for each file the frame,
the normalized pair, the kind (standard: root = [0, graph distance] on every coordinate, read from the header; main: a
standard file with delegated leaves; local: any other root), and the numbers of leaves and of delegated leaves. The
census verifier class is not needed: the graph distance comes from the census edge lists. Asserts the file and leaf
counts against LIST_box.txt over whole graphs, prints one line per graph and a TOTALS line, and writes OUT.json.
Standard library only; reads DATA (the census7 folder) only.
"""
import json, lzma, os, sys
from fractions import Fraction as Fr

DATA, OUT = sys.argv[1], sys.argv[2]
KS = [int(a) for a in sys.argv[3:]]
listing = [l.split() for l in open(os.path.join(DATA, 'box', 'LIST_box.txt')) if l.strip() and not l.startswith('#')]
assert len(listing) == 83, len(listing)
rows = {r[0]: r for r in listing}
gap = {('G' + g['gid']): g for g in json.load(open(os.path.join(DATA, 'box', 'r42_gap_analysis.json')))['gap_graphs']}
certdir = os.path.join(DATA, 'box', 'certs')
names = sorted(os.listdir(certdir))


def graph_of(name):
    """(n, edge set) of a certificate graph G7.k or its false-twin quotient G7.kq (as r53_verify.build_graph)."""
    if name.endswith('q'):
        g = gap[name[:-1]]
        rep = list(range(7))
        for c in g['twin_classes']:
            for v in c:
                rep[v] = min(c)
        keep = sorted(set(rep)); lab = {v: i for i, v in enumerate(keep)}
        return len(keep), {tuple(sorted((lab[rep[u]], lab[rep[v]]))) for u, v in g['E']}
    return 7, {tuple(sorted(e)) for e in gap[name]['E']}


def dist(n, E):
    INF = 99
    d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for u, v in E:
        d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k] + d[k][j] < d[i][j]:
                    d[i][j] = d[i][k] + d[k][j]
    return d


res = {}
tot = dict(graphs=0, files=0, leaves=0, deleg=0, local_files=0, main_files=0, standard_files=0)
for k in KS:
    row = rows[f'G7.{k}']
    cname = row[1]
    n, E = graph_of(cname)
    gd = dist(n, E)
    P = [(i, j) for i in range(n) for j in range(i + 1, n)]
    files = [f for f in names if f.startswith(cname + '_F') and f.endswith('_edge.jsonl.xz')]
    assert len(files) == int(row[3]), (k, len(files), row[3])
    info = []
    for fi, f in enumerate(files):
        nl = nd = 0
        with lzma.open(os.path.join(certdir, f), 'rt') as fh:
            head = json.loads(fh.readline())
            for line in fh:
                if '"leaf"' in line:
                    nl += 1
                    if '"delegate"' in line:
                        nd += 1
                assert '"unfinished"' not in line, f
        cfg = head['config']
        F = set(cfg['frame']); e = tuple(sorted(cfg['enorm']))
        coords = [kk for kk, (u, v) in enumerate(P) if (u in F or v in F) and (u, v) != e]
        root = {int(kk): (Fr(a), Fr(b)) for kk, (a, b) in head['root'].items()}
        assert set(root) == set(coords), f
        std = all(root[kk] == (Fr(0), Fr(gd[P[kk][0]][P[kk][1]])) for kk in coords)
        kind = ('main' if nd else 'standard') if std else 'local'
        assert nd == 0 or std, f
        info.append(dict(i=fi, file=f, frame=sorted(F), enorm=list(e), kind=kind, leaves=nl, deleg=nd))
    nl = sum(x['leaves'] for x in info)
    assert nl == int(row[4]), (k, nl, row[4])
    res[k] = dict(cert=cname, L=row[2], files=info)
    tot['graphs'] += 1; tot['files'] += len(info); tot['leaves'] += nl
    tot['deleg'] += sum(x['deleg'] for x in info)
    for kd in ('local', 'main', 'standard'):
        tot[kd + '_files'] += sum(1 for x in info if x['kind'] == kd)
    print(f"G7.{k} ({cname}): files {len(info)} leaves {nl} deleg {sum(x['deleg'] for x in info)} "
          f"max-file {max(x['leaves'] for x in info)} kinds "
          f"{ {kd: sum(1 for x in info if x['kind'] == kd) for kd in ('standard', 'main', 'local')} }", flush=True)
print('TOTALS', json.dumps(tot), flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
