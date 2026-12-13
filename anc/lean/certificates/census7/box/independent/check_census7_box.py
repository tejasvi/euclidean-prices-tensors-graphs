#!/usr/bin/env python3
"""Second, independent checker for the box certificates of census7/box (Theorem 8.34(ii)).

Written separately from r53_verify.py and r53_assemble.py, from the mathematical definitions only: Section
8.4 (normalization and cases, frames, coordinates, root box, certificates), Definition 8.13 (rows
R1-R4), Lemma 8.14 (Ptolemy difference rows), Lemma 8.33 (weighted false-twin quotient) and Definition
8.1. It shares only the file format with r53_verify.py. Graphs, weights, quotients, L, automorphisms, distances,
enclosures, rows, bounds and the tiling are rebuilt from r42_certificates.json (edge lists) and the definitions.
For each graph of LIST_box.txt it checks L (enumeration), the quotient and L(Q) = L(G), one file per edge orbit of
the weighted automorphism group, the file and leaf counts of LIST_box.txt, and in every file the tiling of the root
box and every leaf: own enclosure, rows rebuilt from their labels and permitted by the class in LIST_box.txt
(Ptolemaic: T, MC, P, PD, EPI and the square bounds SQs, SQt; CAT(0): also BN, CN, CNG), nonnegative multipliers, and the weak-duality
bound in exact rational arithmetic. Exit status 1 if any check fails. Needs numpy; runs NPROC worker processes.

Usage: check_census7_box.py CENSUS_JSON LIST_box.txt CERT_DIR OUT_JSON [NPROC]
   e.g. check_census7_box.py ../../r42_certificates.json ../LIST_box.txt ../_work out.json 4
"""
import sys, os, json, itertools, time, glob
from fractions import Fraction as Fr
import multiprocessing as mp

import numpy as np

# ----------------------------------------------------------------------------------------------- grouping bound
def omega(x, y, z):
    """Definition 8.1: with a >= b >= c the sorted values, (xy+yz+zx)^2/(4xyz) if (a+b)c > ab, else a+b."""
    x, y, z = Fr(x), Fr(y), Fr(z)
    a, b, c = sorted((x, y, z), reverse=True)
    if (a + b) * c > a * b:              # forces c > 0
        s = x * y + y * z + z * x
        return s * s / (4 * x * y * z)
    return a + b


def grouping_bound(n, W):
    """L(G, w) = max over all maps V -> {0,1,2} of omega of the total weights between the classes."""
    best = None
    for pi in itertools.product(range(3), repeat=n):
        t01 = t02 = t12 = Fr(0)
        for (u, v), wt in W.items():
            a, b = pi[u], pi[v]
            if a == b:
                continue
            if {a, b} == {0, 1}: t01 += wt
            elif {a, b} == {0, 2}: t02 += wt
            else: t12 += wt
        val = omega(t01, t02, t12)
        if best is None or val > best:
            best = val
    return best


# ----------------------------------------------------------------------------------------------- graphs
def neighbourhoods(n, E):
    nb = [set() for _ in range(n)]
    for u, v in E:
        nb[u].add(v); nb[v].add(u)
    return nb


def false_twin_classes(n, E):
    """Maximal classes (size >= 2) of vertices with equal open neighbourhoods; such vertices are automatically
    non-adjacent (u in N(v) = N(u) would be a loop), which is re-checked."""
    nb = neighbourhoods(n, E)
    cl = {}
    for v in range(n):
        cl.setdefault(frozenset(nb[v]), []).append(v)
    out = [sorted(c) for c in cl.values() if len(c) >= 2]
    for c in out:
        for a, b in itertools.combinations(c, 2):
            assert b not in nb[a]
    return sorted(out)


def quotient(n, E, classes):
    """Identify each class to its smallest vertex, relabel the kept vertices increasingly; weights add
    (Lemma 8.33 applied to the classes one after the other)."""
    rep = list(range(n))
    for c in classes:
        for v in c:
            rep[v] = min(c)
    keep = sorted(set(rep)); lab = {v: i for i, v in enumerate(keep)}
    W = {}
    for u, v in E:
        a, b = lab[rep[u]], lab[rep[v]]
        assert a != b
        key = (min(a, b), max(a, b)); W[key] = W.get(key, 0) + 1
    return len(keep), W, keep


def connected(n, W):
    seen = {0}; todo = [0]
    while todo:
        x = todo.pop()
        for (u, v) in W:
            for a, b in ((u, v), (v, u)):
                if a == x and b not in seen:
                    seen.add(b); todo.append(b)
    return len(seen) == n


def bfs_dist(n, W):
    adj = [[] for _ in range(n)]
    for (u, v), wt in W.items():
        if wt > 0:
            adj[u].append(v); adj[v].append(u)
    D = [[None] * n for _ in range(n)]
    for s in range(n):
        D[s][s] = 0; fr = [s]
        while fr:
            nx = []
            for x in fr:
                for y in adj[x]:
                    if D[s][y] is None:
                        D[s][y] = D[s][x] + 1; nx.append(y)
            fr = nx
    return D


def weighted_automorphisms(n, W):
    def w(u, v):
        return W.get((min(u, v), max(u, v)), 0)
    return [p for p in itertools.permutations(range(n)) if all(w(p[u], p[v]) == wt for (u, v), wt in W.items())]


def edge_orbits(n, W):
    A = weighted_automorphisms(n, W)
    seen = set(); orbits = []
    for e in sorted(W):
        if e in seen:
            continue
        o = sorted({(min(p[e[0]], p[e[1]]), max(p[e[0]], p[e[1]])) for p in A})
        seen |= set(o); orbits.append(o)
    return len(A), orbits


# ----------------------------------------------------------------------------------------------- per file
class Case:
    def __init__(self, n, W, L, estar, allowed):
        self.n = n; self.W = W; self.L = Fr(L)
        self.pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        self.pidx = {p: k for k, p in enumerate(self.pairs)}
        self.N = len(self.pairs)
        self.estar = (min(estar), max(estar)); self.ke = self.pidx[self.estar]
        self.edge_k = [k for k, p in enumerate(self.pairs) if W.get(p, 0) > 0]
        self.wk = {k: Fr(W[self.pairs[k]]) for k in self.edge_k}
        self.coords = sorted(k for k, p in enumerate(self.pairs) if (set(p) & set(self.estar)) and k != self.ke)
        self.dist = bfs_dist(n, W)
        self.allowed = allowed

    def pk(self, u, v):
        return self.pidx[(min(u, v), max(u, v))]

    # ---- own enclosure: triangle inequalities, d(e) <= 1 on edges, d(e*) = 1, leaf box on the coordinates
    def enclose(self, box):
        n = self.n
        BIG = Fr(10 ** 9)
        lo = [[Fr(0)] * n for _ in range(n)]
        hi = [[(Fr(0) if i == j else BIG) for j in range(n)] for i in range(n)]

        def setb(u, v, a=None, b=None):
            if a is not None and a > lo[u][v]:
                lo[u][v] = lo[v][u] = a
            if b is not None and b < hi[u][v]:
                hi[u][v] = hi[v][u] = b
        for k in self.edge_k:
            u, v = self.pairs[k]; setb(u, v, b=Fr(1))
        u, v = self.estar; setb(u, v, Fr(1), Fr(1))
        for k, (a, b) in box.items():
            u, v = self.pairs[k]; setb(u, v, a, b)
        # upper bounds: shortest-path closure (exact closure for upper bounds)
        for m in range(n):
            for i in range(n):
                him = hi[i][m]
                for j in range(n):
                    s = him + hi[m][j]
                    if s < hi[i][j]:
                        hi[i][j] = s
        # lower bounds: d_ij >= d_ik - d_kj, iterated to a fixpoint (upper bounds do not depend on lower bounds)
        for _ in range(10000):
            ch = False
            for i in range(n):
                for j in range(i + 1, n):
                    cur = lo[i][j]
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        c1 = lo[i][k] - hi[k][j]
                        c2 = lo[k][j] - hi[i][k]
                        c = c1 if c1 > c2 else c2
                        if c > cur:
                            cur = c
                    if cur > lo[i][j]:
                        lo[i][j] = lo[j][i] = cur; ch = True
            if not ch:
                break
        else:
            raise RuntimeError('lower-bound propagation did not converge')
        for i in range(n):
            for j in range(i + 1, n):
                if lo[i][j] > hi[i][j]:
                    return None
        return ([lo[i][j] for (i, j) in self.pairs], [hi[i][j] for (i, j) in self.pairs])

    # ---- rows: (coefficient dict, rhs) meaning sum coef*x <= rhs, valid at x* for every admissible d of the leaf
    def var_prod(self, k1, k2):
        if k1 == k2:
            raise ValueError('product of a distance with itself')
        if k1 == self.ke:
            return ('d', k2)
        if k2 == self.ke:
            return ('d', k1)
        return ('p', min(k1, k2), max(k1, k2))

    def build_row(self, lab, lo, hi):
        t = lab[0]
        if t not in self.allowed:
            raise ValueError('row type %s not allowed for the claimed class' % t)
        P = self.pairs
        if t == 'T':                                  # (R1) d_a <= d_b + d_c, a genuine triangle
            a, b, c = lab[1], lab[2], lab[3]
            sa, sb, sc = set(P[a]), set(P[b]), set(P[c])
            mid = sb & sc
            if not (len(mid) == 1 and not (mid & sa) and (sb | sc) - mid == sa):
                raise ValueError('bad triangle %s' % (lab,))
            return {('d', a): Fr(1), ('d', b): Fr(-1), ('d', c): Fr(-1)}, Fr(0)
        if t == 'MC':                                 # (R2) McCormick: product of two nonnegative factors
            k1, k2, j = lab[1], lab[2], lab[3]
            if k1 == self.ke or k2 == self.ke:
                raise ValueError('MC on the normalized pair')
            v = self.var_prod(k1, k2)
            l1, h1, l2, h2 = lo[k1], hi[k1], lo[k2], hi[k2]
            if j not in (0, 1, 2, 3):
                raise ValueError('bad MC index')
            # factor1 = s1*d1 + c1 >= 0, factor2 = s2*d2 + c2 >= 0
            s1, c1 = (1, -l1) if j in (0, 2) else (-1, h1)
            s2, c2 = (1, -l2) if j in (0, 3) else (-1, h2)
            # s1 s2 p + s1 c2 d1 + s2 c1 d2 + c1 c2 >= 0
            row = {v: Fr(-s1 * s2), ('d', k1): -s1 * c2, ('d', k2): -s2 * c1}
            return row, c1 * c2
        if t == 'P':                                  # (R2) Ptolemy: first matching <= sum of the other two
            terms = lab[1:]
            if len(terms) != 3:
                raise ValueError('bad Ptolemy arity')
            mats = []
            for tm in terms:
                if tm[0] == 'd' and len(tm) == 2:
                    k1, k2 = tm[1], self.ke
                elif tm[0] == 'p' and len(tm) == 3:
                    k1, k2 = tm[1], tm[2]
                else:
                    raise ValueError('bad Ptolemy term')
                if k1 == k2 or set(P[k1]) & set(P[k2]):
                    raise ValueError('Ptolemy term is not a matching')
                mats.append((k1, k2))
            verts = set()
            for k1, k2 in mats:
                verts |= set(P[k1]) | set(P[k2])
            if len(verts) != 4 or len({frozenset(m) for m in mats}) != 3:
                raise ValueError('Ptolemy terms are not the three matchings of a quadruple')
            row = {}
            for (k1, k2), sg in zip(mats, (1, -1, -1)):
                v = self.var_prod(k1, k2)
                row[v] = row.get(v, Fr(0)) + sg
            return row, Fr(0)
        if t == 'PD':                                 # (R2) Lemma 8.14 with e the 4th label
            a, b, c, e = lab[1], lab[2], lab[3], lab[4]
            if len({a, b, c, e}) != 4 or not all(0 <= x < self.n for x in (a, b, c, e)):
                raise ValueError('bad PD points')
            kac, kbc, kab = self.pk(a, c), self.pk(b, c), self.pk(a, b)
            mu, r = (lo[kac] + hi[kac]) / 2, (hi[kac] - lo[kac]) / 2
            mu2, r2 = (lo[kbc] + hi[kbc]) / 2, (hi[kbc] - lo[kbc]) / 2
            h = hi[kab]
            row = {}
            for k, cf in ((self.pk(b, e), mu), (kbc, -mu), (self.pk(a, e), -mu2), (kac, mu2),
                          (self.pk(c, e), -(h + r + r2))):
                row[('d', k)] = row.get(('d', k), Fr(0)) + cf
            return row, Fr(0)
        if t == 'EPI':                                # (R4) mass rows
            lam = [Fr(s) for s in lab[1]]
            if len(lam) != self.n or any(x < 0 for x in lam) or sum(lam) != 1:
                raise ValueError('bad lambda')
            row = {('z',): Fr(-1)}
            for k, (u, v) in enumerate(P):
                cf = 4 * lam[u] * lam[v]
                if cf:
                    row[('d', k)] = cf
            return row, Fr(0)
        if t == 'SQs':                                # secant: (d-l)(h-d) >= 0
            k = lab[1]; l, h = lo[k], hi[k]
            return {('q', k): Fr(1), ('d', k): -(l + h)}, -l * h
        if t == 'SQt':                                # tangent: (d-t)^2 >= 0
            k, tt = lab[1], Fr(lab[2])
            return {('d', k): 2 * tt, ('q', k): Fr(-1)}, tt * tt
        if t == 'BN':                                 # (R3) Berg-Nikolaev
            Dg, S = lab[1], lab[2]
            if len(Dg) != 2 or len(S) != 4:
                raise ValueError('bad BN arity')
            d1, d2 = set(P[Dg[0]]), set(P[Dg[1]])
            if d1 & d2:
                raise ValueError('BN diagonals meet')
            quad = sorted(d1 | d2)
            sides = {frozenset(p) for p in itertools.combinations(quad, 2)} - {frozenset(d1), frozenset(d2)}
            if len(set(S)) != 4 or {frozenset(P[k]) for k in S} != sides:
                raise ValueError('BN sides wrong')
            row = {}
            for k in Dg:
                row[('q', k)] = row.get(('q', k), Fr(0)) + 1
            for k in S:
                row[('q', k)] = row.get(('q', k), Fr(0)) - 1
            return row, Fr(0)
        if t in ('CN', 'CNG'):                        # (R3) book rows eq. (24)
            if t == 'CN':
                c, c2, a, b = lab[1], lab[2], lab[3], lab[4]
            else:
                a, b, c, c2 = lab[1], lab[2], lab[3], lab[4]
            tt, m1, m2 = Fr(lab[5]), Fr(lab[6]), Fr(lab[7])
            if not (0 < tt < 1 and m1 > 0 and m2 > 0):
                raise ValueError('bad book parameters')
            if len({a, b, c, c2}) != 4 or not all(0 <= x < self.n for x in (a, b, c, c2)):
                raise ValueError('bad book points')
            row = {('d', self.pk(c, c2)): Fr(1)}; rhs = Fr(0)
            for vtx, m in ((c, m1), (c2, m2)):
                f = 1 / (2 * m)
                for k, cf in ((self.pk(vtx, a), (1 - tt) * f), (self.pk(vtx, b), tt * f),
                              (self.pk(a, b), -tt * (1 - tt) * f)):
                    row[('q', k)] = row.get(('q', k), Fr(0)) - cf
                rhs += m / 2
            return row, rhs
        raise ValueError('unknown row type %s' % t)

    def bound(self, cert, lo, hi):
        res = {}
        for k in self.edge_k:
            res[('d', k)] = res.get(('d', k), Fr(0)) + self.wk[k]
        res[('z',)] = res.get(('z',), Fr(0)) - self.L
        tot = Fr(0); used = {}
        for lab, ys in cert:
            y = Fr(ys)
            if y < 0:
                raise ValueError('negative multiplier')
            used[lab[0]] = used.get(lab[0], 0) + 1
            row, rhs = self.build_row(lab, lo, hi)      # rebuilt (and type-checked) even if y == 0
            if y == 0:
                continue
            tot += y * rhs
            for v, a in row.items():
                res[v] = res.get(v, Fr(0)) - y * a
        zmax = 2 * max(hi)
        for v, r in res.items():
            if r == 0:
                continue
            if v[0] == 'd':
                l, h = lo[v[1]], hi[v[1]]
            elif v[0] == 'p':
                l, h = lo[v[1]] * lo[v[2]], hi[v[1]] * hi[v[2]]
            elif v[0] == 'q':
                l, h = lo[v[1]] ** 2, hi[v[1]] ** 2
            elif v[0] == 'z':
                l, h = Fr(0), zmax
            else:
                raise ValueError(v)
            tot += r * h if r > 0 else r * l
        return tot, used


def tiling_check(root, boxes, coords):
    """Leaves tile the root box: (1) every leaf lies in the root, (2) sum of volumes = volume of the root,
    (3) interiors pairwise disjoint.  (1)-(3) imply that the union is the root: it is closed and has full measure."""
    inside = all(root[k][0] <= b[k][0] <= b[k][1] <= root[k][1] for b in boxes for k in coords)
    vr = Fr(1)
    for k in coords:
        vr *= root[k][1] - root[k][0]
    vs = Fr(0)
    for b in boxes:
        v = Fr(1)
        for k in coords:
            v *= b[k][1] - b[k][0]
        vs += v
    # ranks per coordinate
    pos = [b for b in boxes if all(b[k][1] > b[k][0] for k in coords)]
    K = len(coords); M = len(pos)
    LO = np.zeros((M, K), dtype=np.int64); HI = np.zeros((M, K), dtype=np.int64)
    for j, k in enumerate(coords):
        vals = sorted({x for b in pos for x in b[k]})
        rk = {x: i for i, x in enumerate(vals)}
        for i, b in enumerate(pos):
            LO[i, j] = rk[b[k][0]]; HI[i, j] = rk[b[k][1]]
    overl = 0
    for i in range(M - 1):
        m = np.all((LO[i + 1:] < HI[i]) & (LO[i] < HI[i + 1:]), axis=1)
        overl += int(m.sum())
    return dict(inside=inside, volume=(vs == vr), overlapping_pairs=overl, zero_volume=len(boxes) - M,
                ok=bool(inside and vs == vr and overl == 0))


def check_file(args):
    fn, qname, n, W, L, allowed = args
    t0 = time.time()
    out = dict(file=os.path.basename(fn), problems=[])
    lines = open(fn).read().splitlines()
    head = json.loads(lines[0]); cfg = head['config']
    e = tuple(sorted(cfg['enorm'])); out['estar'] = list(e)
    if cfg.get('graph') != qname: out['problems'].append('graph name %s' % cfg.get('graph'))
    if cfg.get('cap') != 'edge': out['problems'].append('cap %s' % cfg.get('cap'))
    if sorted(cfg.get('frame', [])) != list(e): out['problems'].append('frame != e*')
    if cfg.get('sym'): out['problems'].append('symmetry chains present')
    if W.get(e, 0) <= 0:
        out['problems'].append('e* not an edge'); out['ok'] = False; return out
    C = Case(n, W, L, e, allowed)
    root = {int(k): (Fr(a), Fr(b)) for k, (a, b) in head['root'].items()}
    if sorted(root) != C.coords: out['problems'].append('root keys != coordinates')
    for k in C.coords:
        u, v = C.pairs[k]
        if root.get(k) != (Fr(0), Fr(C.dist[u][v])):
            out['problems'].append('root interval %s' % (C.pairs[k],))
    leaves = []
    for ln in lines[1:]:
        r = json.loads(ln)
        if set(r) != {'leaf'}:
            out['problems'].append('non-leaf record %s' % sorted(r)); continue
        leaves.append(r['leaf'])
    boxes = []
    for lf in leaves:
        b = {int(k): (Fr(a), Fr(c)) for k, (a, c) in lf['box'].items()}
        if sorted(b) != C.coords:
            out['problems'].append('leaf box keys'); b = None
        boxes.append(b)
    if any(b is None for b in boxes):
        out['ok'] = False; return out
    out['tiling'] = tiling_check(root, boxes, C.coords)
    if not out['tiling']['ok']: out['problems'].append('tiling')
    st = dict(lp=0, empty=0, lp_vacuous=0, failed=0); maxb = None; used_all = {}
    fails = []
    for lf, b in zip(leaves, boxes):
        own = C.enclose(b)
        kind = lf.get('kind')
        if kind == 'empty':
            st['empty'] += 1
            if own is not None:
                st['failed'] += 1; fails.append(('empty leaf not empty', lf['box']))
            continue
        if kind != 'lp':
            st['failed'] += 1; fails.append(('unknown kind %s' % kind, lf['box'])); continue
        st['lp'] += 1
        # rows are always rebuilt (type and label validity) even in vacuous leaves
        lo = [Fr(x) for x in lf['lo']]; hi = [Fr(x) for x in lf['hi']]
        if len(lo) != C.N or len(hi) != C.N:
            st['failed'] += 1; fails.append(('interval length', lf['box'])); continue
        try:
            if own is None:
                st['lp_vacuous'] += 1
                for lab, ys in lf['cert']:
                    C.build_row(lab, lo, hi)
                    used_all[lab[0]] = used_all.get(lab[0], 0) + 1
                continue
            olo, ohi = own
            badint = [C.pairs[k] for k in range(C.N) if not (Fr(0) <= lo[k] <= olo[k] and hi[k] >= ohi[k])]
            if badint:
                st['failed'] += 1; fails.append(('stored intervals not valid %s' % badint[:3], lf['box'])); continue
            tot, used = C.bound(lf['cert'], lo, hi)
            for t_, c_ in used.items():
                used_all[t_] = used_all.get(t_, 0) + c_
            if maxb is None or tot > maxb:
                maxb = tot
            if tot > 0:
                st['failed'] += 1; fails.append(('bound %s > 0' % tot, lf['box']))
        except Exception as ex:   # noqa
            st['failed'] += 1; fails.append(('row error: %s' % ex, lf['box']))
    out.update(st); out['leaves'] = len(leaves); out['max_bound'] = str(maxb); out['rows_used'] = used_all
    out['fails'] = [(m, bx) for m, bx in fails[:5]]
    out['ok'] = (not out['problems']) and st['failed'] == 0 and len(leaves) > 0
    out['time'] = round(time.time() - t0, 1)
    return out


# ----------------------------------------------------------------------------------------------- main
PTOL = {'T', 'MC', 'P', 'PD', 'EPI', 'SQs', 'SQt'}          # SQs/SQt only bound auxiliary q = d^2: valid always
CAT0 = PTOL | {'BN', 'CN', 'CNG'}


def main():
    census, listf, cdir, outj = sys.argv[1:5]
    nproc = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    recs = {('G' + r['gid']): r for r in json.load(open(census))}
    rows = []
    for line in open(listf):
        if line.startswith('#') or not line.strip():
            continue
        g, q, L, nf, nl, cls = line.split()
        rows.append((g, q, Fr(L), int(nf), int(nl), cls))
    report = dict(graphs={}, totals={})
    jobs = []; ginfo = {}
    for g, q, Ls, nf, nl, cls in rows:
        r = recs[g]; n = r['n']; E = [tuple(sorted(e)) for e in r['E']]
        assert n == 7 and len(set(E)) == len(E)
        W0 = {e: 1 for e in E}
        LG = grouping_bound(n, W0)
        info = dict(L_G=str(LG), L_list=str(Ls), L_r42=r['L'], status_r42=r['status'], cls=cls)
        classes = false_twin_classes(n, E)
        info['false_twin_classes'] = classes
        if q.endswith('q'):
            assert q[:-1] == g
            nq, Wq, keep = quotient(n, E, classes)
            info['quotient_kept'] = keep
        else:
            assert q == g
            nq, Wq = n, W0
        info['nq'] = nq; info['Wq'] = {'%d%d' % k: v for k, v in sorted(Wq.items())}
        info['connected_Q'] = connected(nq, Wq)
        LQ = grouping_bound(nq, Wq); info['L_Q'] = str(LQ)
        info['L_ok'] = (LQ == LG == Ls == Fr(r['L']))
        na, orbits = edge_orbits(nq, Wq)
        info['aut'] = na; info['orbits'] = [[list(e) for e in o] for o in orbits]
        files = sorted(glob.glob(os.path.join(cdir, q + '_F*_e*_edge.jsonl')))
        info['nfiles'] = len(files); info['nfiles_list'] = nf; info['nleaves_list'] = nl
        allowed = CAT0 if cls == 'CAT(0)' else PTOL
        if cls not in ('CAT(0)', 'Ptolemaic'):
            raise SystemExit('unknown class ' + cls)
        ginfo[g] = (info, q, orbits)
        for fn in files:
            jobs.append((fn, q, nq, Wq, LQ, allowed))
    t0 = time.time()
    with mp.Pool(nproc) as pool:
        res = pool.map(check_file, jobs, chunksize=1)
    byq = {}
    for (fn, q, *_), r in zip(jobs, res):
        byq.setdefault(q, []).append(r)
    tot_leaves = tot_lp = tot_empty = tot_vac = tot_failed = 0; nfiles = 0; allok = True
    for g, (info, q, orbits) in ginfo.items():
        rs = byq.get(q, [])
        cover = {}
        for r in rs:
            if r['ok']:
                cover.setdefault(tuple(r['estar']), []).append(r['file'])
        orb_ok = []
        for o in orbits:
            hits = [f for e in o for f in cover.get(tuple(e), [])]
            orb_ok.append(len(hits) >= 1)
        info['orbits_covered'] = all(orb_ok)
        info['files_per_orbit'] = [sum(1 for r in rs if [*r['estar']] in [list(e) for e in o]) for o in orbits]
        info['files_ok'] = sum(1 for r in rs if r['ok'])
        info['leaves'] = sum(r.get('leaves', 0) for r in rs)
        info['rows_used'] = {}
        for r in rs:
            for t_, c_ in r.get('rows_used', {}).items():
                info['rows_used'][t_] = info['rows_used'].get(t_, 0) + c_
        info['file_results'] = rs
        gok = (info['L_ok'] and info['connected_Q'] and info['orbits_covered'] and info['files_ok'] == len(rs)
               and len(rs) == info['nfiles_list'] == len(orbits) and info['leaves'] == info['nleaves_list'])
        info['ok'] = gok; allok &= gok
        report['graphs'][g] = info
        tot_leaves += info['leaves']; nfiles += len(rs)
        tot_lp += sum(r.get('lp', 0) for r in rs); tot_empty += sum(r.get('empty', 0) for r in rs)
        tot_vac += sum(r.get('lp_vacuous', 0) for r in rs); tot_failed += sum(r.get('failed', 0) for r in rs)
        print('%-7s %-8s L=%-9s nQ=%d |Aut|=%-3d orbits=%d files=%d ok=%d leaves=%d rows=%s  %s' % (
            g, q, info['L_Q'], info['nq'], info['aut'], len(orbits), len(rs), info['files_ok'], info['leaves'],
            ','.join(sorted(info['rows_used'])), 'OK' if gok else 'FAIL'), flush=True)
    report['totals'] = dict(graphs=len(ginfo), files=nfiles, leaves=tot_leaves, lp=tot_lp, empty=tot_empty,
                            lp_vacuous=tot_vac, failed_leaves=tot_failed, all_ok=allok,
                            time=round(time.time() - t0, 1))
    print('TOTALS', json.dumps(report['totals']))
    json.dump(report, open(outj, 'w'), indent=1, default=str)
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
