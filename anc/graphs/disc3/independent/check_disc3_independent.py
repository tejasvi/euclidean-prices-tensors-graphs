"""Second checker for the disc3 certificates, written from the definitions; it shares no code with r53_verify.py.
Usage:  python3 check_disc3_independent.py <directory with the *_diam.jsonl files>     (exits 1 if any check fails)
Claim inputs hard-coded from the statement: graphs, L values. Checks per file:
  root = [0,1]^K (K = pairs meeting enorm, minus enorm); leaves: inside root, nondegenerate, pairwise disjoint interiors,
  volumes sum to vol(root)  (=> closed leaves cover the root); per leaf: own triangle propagation, stored intervals
  contain it; rows rebuilt from labels T/MC/P/EPI only; weak duality bound WITHOUT the slack variable s, z in [0,2].
Then: own Aut(G) orbits on pairs, each orbit has a verified file whose enorm lies in it."""
import sys, json, glob, os, itertools
from fractions import Fraction as Fr

GRAPHS = {'K3uK2': (5, [(0, 1), (0, 2), (1, 2), (3, 4)], Fr(25, 8)),
          'K3uP3': (6, [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5)], Fr(49, 12)),
          'pawuK2': (6, [(0, 1), (0, 2), (1, 2), (0, 3), (4, 5)], Fr(49, 12))}


class Fail(Exception): pass


def need(c, msg):
    if not c: raise Fail(msg)


def isidx(k, N): return isinstance(k, int) and not isinstance(k, bool) and 0 <= k < N


def check_file(fn):
    lines = open(fn).read().splitlines()
    head = json.loads(lines[0]); cfg = head['config']
    n, E, L = GRAPHS[cfg['graph']]
    P = [(i, j) for i in range(n) for j in range(i + 1, n)]; N = len(P)
    idx = {frozenset(p): k for k, p in enumerate(P)}
    need(cfg['cap'] == 'diam', 'cap'); e = frozenset(cfg['enorm']); need(len(e) == 2, 'enorm'); ke = idx[e]
    K = sorted(k for k, p in enumerate(P) if set(p) & e and k != ke)
    root = {int(k): (Fr(a), Fr(b)) for k, (a, b) in head['root'].items()}
    need(sorted(root) == K and all(root[k] == (0, 1) for k in K), 'root box')
    leaves = []
    for ln in lines[1:]:
        r = json.loads(ln); need(set(r) == {'leaf'}, 'non-leaf line'); leaves.append(r['leaf'])
    boxes = []
    for lf in leaves:
        b = {int(k): (Fr(a), Fr(c)) for k, (a, c) in lf['box'].items()}
        need(sorted(b) == K, 'leaf keys'); need(all(0 <= b[k][0] < b[k][1] <= 1 for k in K), 'leaf box range')
        boxes.append(b)
    for i in range(len(boxes)):
        for j in range(i + 1, len(boxes)):
            need(any(boxes[i][k][1] <= boxes[j][k][0] or boxes[j][k][1] <= boxes[i][k][0] for k in K), 'overlap %d %d' % (i, j))
    vol = Fr(0)
    for b in boxes:
        v = Fr(1)
        for k in K: v *= b[k][1] - b[k][0]
        vol += v
    need(vol == 1, 'volume')
    tri = [(idx[frozenset((i, j))], idx[frozenset((i, m))], idx[frozenset((m, j))])
           for i, j, m in itertools.permutations(range(n), 3)]
    Eidx = [idx[frozenset(x)] for x in E]
    nvac = 0; worst = None
    for b, lf in zip(boxes, leaves):
        need(lf['kind'] == 'lp', 'kind')
        lo = [Fr(0)] * N; hi = [Fr(1)] * N; lo[ke] = hi[ke] = Fr(1)
        for k in K: lo[k] = max(lo[k], b[k][0]); hi[k] = min(hi[k], b[k][1])
        empty = False
        for it in range(100000):
            ch = False
            for a, bb, c in tri:
                if hi[bb] + hi[c] < hi[a]: hi[a] = hi[bb] + hi[c]; ch = True
                if lo[bb] - hi[c] > lo[a]: lo[a] = lo[bb] - hi[c]; ch = True
            if any(lo[k] > hi[k] for k in range(N)): empty = True; break
            if not ch: break
        else: raise Fail('propagation did not converge')
        if empty: nvac += 1; continue
        need(len(lf['lo']) == N and len(lf['hi']) == N, 'interval length')
        slo = [Fr(x) for x in lf['lo']]; shi = [Fr(x) for x in lf['hi']]
        need(all(0 <= slo[k] <= lo[k] and shi[k] >= hi[k] for k in range(N)), 'stored intervals not implied')
        bnd = {('z',): (Fr(0), Fr(2))}
        for k in range(N): bnd[('d', k)] = (slo[k], shi[k])
        res = {}
        def add(var, cf): res[var] = res.get(var, Fr(0)) + cf
        for k in Eidx: add(('d', k), Fr(1))
        add(('z',), -L)
        tot = Fr(0)
        def prod(k1, k2):
            if k1 == ke: return ('d', k2)
            if k2 == ke: return ('d', k1)
            v = ('p', min(k1, k2), max(k1, k2))
            bnd[v] = (slo[k1] * slo[k2], shi[k1] * shi[k2])
            return v
        for lab, ys in lf['cert']:
            y = Fr(ys); need(y >= 0, 'neg y')
            if y == 0: continue
            t = lab[0]; row = {}; rhs = Fr(0)
            def r(var, cf): row[var] = row.get(var, Fr(0)) + cf
            if t == 'T':
                need(len(lab) == 4 and all(isidx(k, N) for k in lab[1:]), 'T fmt')
                A, B, C = (set(P[k]) for k in lab[1:])
                m = B & C; need(len(m) == 1 and not (m & A) and (B | C) - m == A, 'T geometry')
                r(('d', lab[1]), 1); r(('d', lab[2]), -1); r(('d', lab[3]), -1)
            elif t == 'MC':
                need(len(lab) == 4, 'MC fmt'); k1, k2, j = lab[1:]
                need(isidx(k1, N) and isidx(k2, N) and k1 != k2 and ke not in (k1, k2) and j in (0, 1, 2, 3), 'MC fmt2')
                v = prod(k1, k2); l1, h1, l2, h2 = slo[k1], shi[k1], slo[k2], shi[k2]
                if j == 0: r(('d', k1), l2); r(('d', k2), l1); r(v, -1); rhs = l1 * l2      # (d1-l1)(d2-l2) >= 0
                if j == 1: r(('d', k1), h2); r(('d', k2), h1); r(v, -1); rhs = h1 * h2      # (h1-d1)(h2-d2) >= 0
                if j == 2: r(v, 1); r(('d', k1), -h2); r(('d', k2), -l1); rhs = -l1 * h2    # (d1-l1)(h2-d2) >= 0
                if j == 3: r(v, 1); r(('d', k1), -l2); r(('d', k2), -h1); rhs = -h1 * l2    # (h1-d1)(d2-l2) >= 0
            elif t == 'P':
                need(len(lab) == 4, 'P fmt'); mts = []
                for tm in lab[1:]:
                    if tm[0] == 'd': need(len(tm) == 2 and isidx(tm[1], N), 'P d'); mts.append((tm[1], ke))
                    elif tm[0] == 'p': need(len(tm) == 3 and isidx(tm[1], N) and isidx(tm[2], N), 'P p'); mts.append((tm[1], tm[2]))
                    else: raise Fail('P term')
                Q = None
                for k1, k2 in mts:
                    need(not (set(P[k1]) & set(P[k2])), 'P not matching')
                    U = set(P[k1]) | set(P[k2]); need(Q is None or U == Q, 'P quad'); Q = U
                need(len({frozenset((k1, k2)) for k1, k2 in mts}) == 3, 'P repeat')
                for (k1, k2), sg in zip(mts, (1, -1, -1)): r(prod(k1, k2), sg)
            elif t == 'EPI':
                need(len(lab) == 2 and len(lab[1]) == n, 'EPI fmt'); lam = [Fr(s) for s in lab[1]]
                need(all(x >= 0 for x in lam) and sum(lam) == 1, 'EPI lambda')
                for k, (u, w) in enumerate(P): r(('d', k), 4 * lam[u] * lam[w])
                r(('z',), -1)
            else:
                raise Fail('label ' + str(t))
            tot += y * rhs
            for var, cf in row.items(): add(var, -y * cf)
        for var, cf in res.items():
            l, h = bnd[var]
            tot += cf * h if cf > 0 else cf * l
        need(tot <= 0, 'bound %s > 0' % tot)
        worst = tot if worst is None else max(worst, tot)
    return len(leaves), nvac, worst, cfg


if __name__ == '__main__':
    D = sys.argv[1]; ok = {}
    for fn in sorted(glob.glob(os.path.join(D, '*_diam.jsonl'))):
        try:
            nl, nv, w, cfg = check_file(fn); ok[os.path.basename(fn)] = cfg
            print('%-28s OK  leaves %3d  vacuous %2d  max bound %.4g' % (os.path.basename(fn), nl, nv, float(w) if w is not None else float('nan')))
        except Fail as ex:
            print('%-28s FAIL %s' % (os.path.basename(fn), ex))
    allcov = True
    for name, (n, E, L) in GRAPHS.items():
        Es = {frozenset(x) for x in E}
        aut = [p for p in itertools.permutations(range(n)) if {frozenset((p[u], p[v])) for u, v in E} == Es]
        seen = set()
        for pr in itertools.combinations(range(n), 2):
            if frozenset(pr) in seen: continue
            orb = {frozenset((p[pr[0]], p[pr[1]])) for p in aut}; seen |= orb
            hit = [f for f, c in ok.items() if c['graph'] == name and frozenset(c['enorm']) in orb]
            print('%s |Aut|=%d orbit %s -> %s' % (name, len(aut), sorted(tuple(sorted(x)) for x in orb), hit or 'NOT COVERED'))
            allcov &= bool(hit)
    print('INDEPENDENT: %d files OK; coverage %s' % (len(ok), 'COMPLETE' if allcov else 'INCOMPLETE'))
    nfiles = len(glob.glob(os.path.join(D, '*_diam.jsonl')))
    sys.exit(0 if (len(ok) == nfiles and nfiles > 0 and allcov) else 1)
