#!/usr/bin/env python3
"""
check_independent.py -- packaged copy of the independent audit checker r63c_check.py.
Only changes: the graph table and the dihedral-group report also cover C7bar, C13bar and C15bar (and the graph table, where
listed below, the small graphs of box6/); the checking logic is unchanged.  Select the graph with the environment
variable R63_GRAPH.
"""
"""
r63c_check.py -- independent audit checker for R53 certificates, extended to C11bar (R63c; env R63_GRAPH,
default C11bar).  Derived from r63/r63_check_graph.py (R63/R63b): automorphisms by backtracking (11! is too many to
brute-force), leaves recognised by JSON key, C11bar orbit report.

Written from the mathematical definitions in R53 sections 1-2 only; it imports nothing from r53_verify.py or r53_assemble.py.
For every certificate file it checks:
  A. header: graph (own definition), cap 'edge', normalization pair e*, frame;
     coordinates = pairs meeting the frame minus e*; root box = [0, graph distance] on every coordinate;
     symmetry chains: every permutation of a chain set (fixing all other vertices) is a graph automorphism that
     fixes the frame and e* setwise; chain sets pairwise disjoint; keys outside all chain sets.
  B. tiling: every leaf box lies in the root box; the leaf volumes add up exactly to the root volume; the leaf boxes
     have pairwise disjoint interiors (exact comparison via integer ranks of the endpoints).
  C. leaves: own interval propagation (caps d(edge) <= 1, d(e*) = 1, box, triangle inequality, to a fixpoint);
     'empty' leaves must propagate to an empty box; for 'lp' leaves the stored intervals must contain the own ones,
     every certificate row is rebuilt from its label with its own validity checks, y >= 0, and the weak-duality bound
        sum_i y_i rhs_i + sum_x max_{x in [lo_x, hi_x]} (c - sum_i y_i a_i)_x x
     with c = sum_E w_e d_e - L z (the LP slack variable is omitted, which is valid and never weaker) must be <= 0.
     Variable bounds: d in [lo, hi]; products d_k d_l in [lo_k lo_l, hi_k hi_l]; squares in [lo^2, hi^2];
     z in [0, 2 max hi] (z* := C(d) <= 2(1 - 1/n) max d).
Usage: r63_check.py FILE.jsonl [...]   (optional env R63_SAMPLE=k: check every k-th lp leaf only)
"""
import sys, os, json, itertools, time
from fractions import Fraction as Q
from multiprocessing import Pool

GRAPH = os.environ.get('R63_GRAPH', 'C11bar')
if GRAPH == 'K1K3K2':
    N_PTS = 6
    EDGES = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (0, 4): 1, (0, 5): 1, (1, 5): 1, (2, 3): 1, (2, 4): 1, (3, 4): 1}
elif GRAPH == 'C9bar':
    # complement of the 9-cycle: i ~ j iff the cyclic distance min(|i-j|, 9-|i-j|) is 2, 3 or 4
    N_PTS = 9
    EDGES = {(i, j): 1 for i in range(9) for j in range(i + 1, 9) if min(j - i, 9 - (j - i)) in (2, 3, 4)}
elif GRAPH == 'C7bar':
    # complement of the 7-cycle: i ~ j iff the cyclic distance min(|i-j|, 7-|i-j|) is 2 or 3
    N_PTS = 7
    EDGES = {(i, j): 1 for i in range(7) for j in range(i + 1, 7) if min(j - i, 7 - (j - i)) in (2, 3)}
elif GRAPH == 'G5':
    # r13 census graph 5.10 (G5), L = 49/12
    N_PTS = 5
    EDGES = {(0, 1): 1, (0, 4): 1, (1, 2): 1, (1, 3): 1, (2, 3): 1}
elif GRAPH == 'C5':
    # r13 census graph 5.14 (C5), L = 49/12
    N_PTS = 5
    EDGES = {(0, 3): 1, (0, 4): 1, (1, 2): 1, (1, 4): 1, (2, 3): 1}
elif GRAPH == 'G5pend':
    # r13 census graph 6.15 (G5pend), L = 81/16
    N_PTS = 6
    EDGES = {(0, 1): 1, (0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 3): 1, (2, 3): 1}
elif GRAPH == 'net':
    # r13 census graph 6.21 (net), L = 5
    N_PTS = 6
    EDGES = {(0, 1): 1, (0, 2): 1, (0, 5): 1, (1, 2): 1, (1, 4): 1, (2, 3): 1}
elif GRAPH == 'C5pend':
    # r13 census graph 6.26 (C5pend), L = 81/16
    N_PTS = 6
    EDGES = {(0, 3): 1, (0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 4): 1, (2, 3): 1}
elif GRAPH == 'triP3':
    # r13 census graph 6.31 (triP3), L = 81/16
    N_PTS = 6
    EDGES = {(0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 3): 1, (1, 4): 1, (2, 3): 1}
elif GRAPH == 'bowtiepend':
    # r13 census graph 6.32 (bowtiepend), L = 16/3
    N_PTS = 6
    EDGES = {(0, 1): 1, (0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 3): 1, (1, 4): 1, (2, 3): 1}
elif GRAPH == 'K1K4epend':
    # r13 census graph 6.57 (K1K4epend), L = 36/5
    N_PTS = 6
    EDGES = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 3): 1, (1, 4): 1, (2, 3): 1, (2, 4): 1}
elif GRAPH == 'K5pend':
    # r13 census graph 6.81 (K5pend), L = 36/5
    N_PTS = 6
    EDGES = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (0, 4): 1, (0, 5): 1, (1, 2): 1, (1, 3): 1, (1, 4): 1, (2, 3): 1, (2, 4): 1, (3, 4): 1}
elif GRAPH == 'C11bar':
    # complement of the 11-cycle: i ~ j iff the cyclic distance min(|i-j|, 11-|i-j|) is 2, 3, 4 or 5
    N_PTS = 11
    EDGES = {(i, j): 1 for i in range(11) for j in range(i + 1, 11) if min(j - i, 11 - (j - i)) in (2, 3, 4, 5)}
elif GRAPH == 'C13bar':
    # complement of the 13-cycle: i ~ j iff the cyclic distance min(|i-j|, 13-|i-j|) is 2, 3, 4, 5 or 6
    N_PTS = 13
    EDGES = {(i, j): 1 for i in range(13) for j in range(i + 1, 13) if min(j - i, 13 - (j - i)) in (2, 3, 4, 5, 6)}
elif GRAPH == 'C15bar':
    # complement of the 15-cycle: i ~ j iff the cyclic distance min(|i-j|, 15-|i-j|) is 2, ..., 7
    N_PTS = 15
    EDGES = {(i, j): 1 for i in range(15) for j in range(i + 1, 15) if min(j - i, 15 - (j - i)) in (2, 3, 4, 5, 6, 7)}
else:
    raise SystemExit('unknown graph')
PAIRS = [(i, j) for i in range(N_PTS) for j in range(i + 1, N_PTS)]
PIDX = {p: k for k, p in enumerate(PAIRS)}


def pid(a, b):
    return PIDX[(a, b) if a < b else (b, a)]


# ------------------------------------------------------------------ graph facts, recomputed
def automorphisms():
    """all weight-preserving permutations p (u ~ v with weight w  <=>  p(u) ~ p(v) with weight w), by backtracking."""
    W = [[EDGES.get((min(u, v), max(u, v)), 0) if u != v else None for v in range(N_PTS)] for u in range(N_PTS)]
    out = []

    def ext(p, used):
        v = len(p)
        if v == N_PTS:
            out.append(tuple(p)); return
        for x in range(N_PTS):
            if x in used: continue
            if all(W[u][v] == W[p[u]][x] for u in range(v)):
                p.append(x); used.add(x); ext(p, used); p.pop(); used.discard(x)
    ext([], set())
    return out


def graph_distance():
    D = [[0 if i == j else 10 ** 9 for j in range(N_PTS)] for i in range(N_PTS)]
    for (u, v) in EDGES: D[u][v] = D[v][u] = 1
    changed = True
    while changed:
        changed = False
        for i in range(N_PTS):
            for j in range(N_PTS):
                for k in range(N_PTS):
                    if D[i][k] + D[k][j] < D[i][j]: D[i][j] = D[i][k] + D[k][j]; changed = True
    return D


def L_value():
    """Theorem-M value: max over 3-colourings of Omega(c01, c02, c12) (project formula, own implementation)."""
    def Om(x, y, z):
        best = max(x + y, y + z, x + z)
        s = sorted((x, y, z))
        if s[0] > 0 and Q(1) / s[0] <= Q(1) / s[1] + Q(1) / s[2]:
            best = max(best, Q((x * y + y * z + z * x) ** 2, 4 * x * y * z))
        return best
    best = Q(0)
    for col in itertools.product(range(3), repeat=N_PTS):
        c = {(0, 1): 0, (0, 2): 0, (1, 2): 0}
        for (u, v), w in EDGES.items():
            a, b = sorted((col[u], col[v]))
            if a != b: c[(a, b)] += w
        best = max(best, Om(c[(0, 1)], c[(0, 2)], c[(1, 2)]))
    return best


L = L_value()
GD = graph_distance()


# ------------------------------------------------------------------ interval propagation (own)
def propagate(box, ke):
    lo = [Q(0)] * len(PAIRS); hi = [Q(10 ** 6)] * len(PAIRS)
    for k, (a, b) in box.items():
        lo[k] = max(lo[k], a); hi[k] = min(hi[k], b)
    lo[ke] = max(lo[ke], Q(1)); hi[ke] = min(hi[ke], Q(1))
    for (u, v) in EDGES:
        k = pid(u, v); hi[k] = min(hi[k], Q(1))
    tri = [(pid(i, j), pid(i, k), pid(k, j)) for i in range(N_PTS) for j in range(N_PTS) for k in range(N_PTS)
           if i < j and k not in (i, j)]
    for _ in range(200):
        ch = False
        for a, b, c in tri:              # d_a <= d_b + d_c ;  d_b >= d_a - d_c ; d_c >= d_a - d_b
            if hi[b] + hi[c] < hi[a]: hi[a] = hi[b] + hi[c]; ch = True
            if lo[a] - hi[c] > lo[b]: lo[b] = lo[a] - hi[c]; ch = True
            if lo[a] - hi[b] > lo[c]: lo[c] = lo[a] - hi[b]; ch = True
        if any(lo[k] > hi[k] for k in range(len(PAIRS))): return None
        if not ch: return lo, hi
    return lo, hi      # still valid enclosures even without a fixpoint


# ------------------------------------------------------------------ rows
class Bad(Exception):
    pass


def check_chains(sym, frame, e):
    sets = [frozenset(xs) for _, xs in sym]
    for s1, s2 in itertools.combinations(sets, 2):
        if s1 & s2: return False
    allx = frozenset().union(*sets) if sets else frozenset()
    for key, xs in sym:
        if key in allx or len(xs) < 2: return False
        for perm in itertools.permutations(xs):
            p = list(range(N_PTS))
            for a, b in zip(xs, perm): p[a] = b
            if sorted(tuple(sorted((p[u], p[v]))) for (u, v) in EDGES) != sorted(EDGES): return False
            if {p[f] for f in frame} != set(frame) or {p[e[0]], p[e[1]]} != set(e): return False
    return True


def leaf_bound(leaf, ke, sym):
    """returns (status, bound) ; status in {'ok','empty-ok','fail:...'}"""
    box = {int(k): (Q(a), Q(b)) for k, (a, b) in leaf['box'].items()}
    own = propagate(box, ke)
    if leaf['kind'] == 'empty':
        return ('empty-ok', None) if own is None else ('fail:empty leaf not empty', None)
    if own is None:
        return ('empty-ok', None)
    olo, ohi = own
    lo = [Q(x) for x in leaf['lo']]; hi = [Q(x) for x in leaf['hi']]
    for k in range(len(PAIRS)):
        if lo[k] < 0 or lo[k] > olo[k] or hi[k] < ohi[k]:
            return ('fail:stored interval invalid %s' % (PAIRS[k],), None)

    def dvar(k):
        return ('d', k)

    def prod(k1, k2):            # the variable representing d_k1 * d_k2 (d_e* = 1 exactly)
        if k1 == ke and k2 == ke: return None
        if k1 == ke: return ('d', k2)
        if k2 == ke: return ('d', k1)
        return ('p', min(k1, k2), max(k1, k2))

    g = {}
    for (u, v), w in EDGES.items(): g[('d', pid(u, v))] = g.get(('d', pid(u, v)), 0) + Q(w)
    g['z'] = -L
    B = Q(0)
    for lab, ys in leaf['cert']:
        y = Q(ys)
        if y < 0: return ('fail:negative multiplier', None)
        if y == 0: continue
        t = lab[0]; row = {}; rhs = Q(0)
        if t == 'T':
            a, b, c = lab[1], lab[2], lab[3]
            pa, pb, pc = PAIRS[a], PAIRS[b], PAIRS[c]
            # need a = {i,j}, b = {i,k} or {j,k}, c = the other, k not in a
            common = set(pb) & set(pc)
            if len(common) != 1: return ('fail:T', None)
            kk = common.pop()
            if kk in pa or set(pb) | set(pc) != set(pa) | {kk}: return ('fail:T', None)
            row = {dvar(a): Q(1), dvar(b): Q(-1), dvar(c): Q(-1)}
        elif t == 'MC':
            k1, k2, j = lab[1], lab[2], lab[3]
            v = prod(k1, k2)
            l1, h1, l2, h2 = lo[k1], hi[k1], lo[k2], hi[k2]
            # (d1-l1)(d2-l2)>=0, (h1-d1)(h2-d2)>=0, (d1-l1)(h2-d2)>=0, (h1-d1)(d2-l2)>=0
            if j == 0: lin = {dvar(k1): l2, dvar(k2): l1}; rhs = l1 * l2; sgn = -1
            elif j == 1: lin = {dvar(k1): h2, dvar(k2): h1}; rhs = h1 * h2; sgn = -1
            elif j == 2: lin = {dvar(k1): -h2, dvar(k2): -l1}; rhs = -l1 * h2; sgn = 1
            elif j == 3: lin = {dvar(k1): -l2, dvar(k2): -h1}; rhs = -h1 * l2; sgn = 1
            else: return ('fail:MC index', None)
            row = dict(lin)
            if v is None: return ('fail:MC on e*xe*', None)
            row[v] = row.get(v, 0) + sgn
        elif t == 'P':
            pairs_of = []
            for tm in lab[1:]:
                if tm[0] == 'd': pairs_of.append((tm[1], ke))
                elif tm[0] == 'p': pairs_of.append((tm[1], tm[2]))
                else: return ('fail:P term', None)
            if len(pairs_of) != 3: return ('fail:P arity', None)
            pts = set()
            for k1, k2 in pairs_of:
                s1, s2 = set(PAIRS[k1]), set(PAIRS[k2])
                if s1 & s2: return ('fail:P not a matching', None)
                pts |= s1 | s2
            if len(pts) != 4 or len({frozenset((min(a, b), max(a, b))) for a, b in pairs_of}) != 3:
                return ('fail:P not the three matchings of a quadruple', None)
            for (k1, k2), sg in zip(pairs_of, (1, -1, -1)):
                v = prod(k1, k2); row[v] = row.get(v, 0) + sg
        elif t == 'PD':
            a, b, c, d = lab[1:5]
            if len({a, b, c, d}) != 4: return ('fail:PD', None)
            kac, kbc, kab = pid(a, c), pid(b, c), pid(a, b)
            m, r = (lo[kac] + hi[kac]) / 2, (hi[kac] - lo[kac]) / 2
            m2, r2 = (lo[kbc] + hi[kbc]) / 2, (hi[kbc] - lo[kbc]) / 2
            # m (d_bd - d_bc) - m2 (d_ad - d_ac) <= (hi_ab + r + r2) d_cd
            for k, cf in ((pid(b, d), m), (kbc, -m), (pid(a, d), -m2), (kac, m2), (pid(c, d), -(hi[kab] + r + r2))):
                row[dvar(k)] = row.get(dvar(k), 0) + cf
        elif t == 'SQs':
            k = lab[1]; row = {('q', k): Q(1), dvar(k): -(lo[k] + hi[k])}; rhs = -lo[k] * hi[k]
        elif t == 'SQt':
            k, tt = lab[1], Q(lab[2]); row = {dvar(k): 2 * tt, ('q', k): Q(-1)}; rhs = tt * tt
        elif t == 'BN':
            Dg, S = lab[1], lab[2]
            if len(Dg) != 2 or len(S) != 4: return ('fail:BN arity', None)
            d1, d2 = set(PAIRS[Dg[0]]), set(PAIRS[Dg[1]])
            if d1 & d2: return ('fail:BN diagonals', None)
            pts = d1 | d2
            others = {frozenset(p) for p in itertools.combinations(sorted(pts), 2)} - {frozenset(d1), frozenset(d2)}
            if {frozenset(PAIRS[k]) for k in S} != others or len(set(S)) != 4: return ('fail:BN sides', None)
            for k in Dg: row[('q', k)] = row.get(('q', k), 0) + 1
            for k in S: row[('q', k)] = row.get(('q', k), 0) - 1
        elif t in ('CN', 'CNG'):
            if t == 'CN':
                x, yv, f, f2 = lab[1:5]; C1, C2, Aa, Bb = x, yv, f, f2
            else:
                Aa, Bb, C1, C2 = lab[1:5]
            tt, m1, m2 = Q(lab[5]), Q(lab[6]), Q(lab[7])
            if not (0 < tt < 1 and m1 > 0 and m2 > 0 and len({Aa, Bb, C1, C2}) == 4):
                return ('fail:CN params', None)
            # d(C1,C2) <= sum_v [ (1-t) d(v,A)^2 + t d(v,B)^2 - t(1-t) d(A,B)^2 + m_v^2 ] / (2 m_v)
            row = {dvar(pid(C1, C2)): Q(1)}
            for vv, mv in ((C1, m1), (C2, m2)):
                for k, cf in ((pid(vv, Aa), (1 - tt) / (2 * mv)), (pid(vv, Bb), tt / (2 * mv)),
                              (pid(Aa, Bb), -tt * (1 - tt) / (2 * mv))):
                    row[('q', k)] = row.get(('q', k), 0) - cf
                rhs += mv / 2
        elif t == 'SYM':
            a, x1, x2 = lab[1:4]
            if not any(a == key and (x1, x2) in list(zip(xs, xs[1:])) for key, xs in sym):
                return ('fail:SYM not in a chain', None)
            row = {dvar(pid(a, x1)): Q(1), dvar(pid(a, x2)): Q(-1)}
        elif t == 'EPI':
            lam = [Q(s) for s in lab[1]]
            if len(lam) != N_PTS or any(l < 0 for l in lam) or sum(lam) != 1: return ('fail:EPI lambda', None)
            row = {'z': Q(-1)}
            for k, (u, v) in enumerate(PAIRS):
                cf = 4 * lam[u] * lam[v]
                if cf: row[dvar(k)] = cf
        else:
            return ('fail:unknown row type %s' % t, None)
        B += y * rhs
        for var, cf in row.items():
            g[var] = g.get(var, 0) - y * cf
    zmax = 2 * max(hi)
    tot = B
    for var, cf in g.items():
        if cf == 0: continue
        if var == 'z': l_, h_ = Q(0), zmax
        elif var[0] == 'd': l_, h_ = lo[var[1]], hi[var[1]]
        elif var[0] == 'p': l_, h_ = lo[var[1]] * lo[var[2]], hi[var[1]] * hi[var[2]]
        elif var[0] == 'q': l_, h_ = lo[var[1]] ** 2, hi[var[1]] ** 2
        else: return ('fail:var', None)
        tot += cf * (h_ if cf > 0 else l_)
    return ('ok' if tot <= 0 else 'fail:bound > 0', tot)


def work(args):
    lines, ke, sym = args
    out = []
    for ln in lines:
        leaf = json.loads(ln)['leaf']
        st, b = leaf_bound(leaf, ke, sym)
        if st == 'ok' and leaf.get('bound') is not None and (b == 0) != (Q(leaf['bound']) == 0):
            st = 'zero-flag-differs-ok'
        out.append((st, None if b is None else float(b), leaf['kind'], leaf.get('box') if not st.endswith('ok') else None, b == 0))
    return out


def tiling(root, boxes, coords):
    vol = lambda bx: __import__('functools').reduce(lambda a, k: a * (bx[k][1] - bx[k][0]), coords, Q(1))
    inside = all(root[k][0] <= bx[k][0] <= bx[k][1] <= root[k][1] for bx in boxes for k in coords)
    volok = sum((vol(bx) for bx in boxes), Q(0)) == vol(root)
    import numpy as np
    ranks = {}
    for k in coords:
        vals = sorted({bx[k][0] for bx in boxes} | {bx[k][1] for bx in boxes})
        ranks[k] = {v: i for i, v in enumerate(vals)}
    LO = np.array([[ranks[k][bx[k][0]] for k in coords] for bx in boxes], dtype=np.int64)
    HI = np.array([[ranks[k][bx[k][1]] for k in coords] for bx in boxes], dtype=np.int64)
    pos = np.all(HI > LO, axis=1)
    LO, HI = LO[pos], HI[pos]
    n = LO.shape[0]; overl = 0
    for s in range(0, n, 400):
        a_lo = LO[s:s + 400, None, :]; a_hi = HI[s:s + 400, None, :]
        ov = np.all((np.maximum(a_lo, LO[None]) < np.minimum(a_hi, HI[None])), axis=2)
        idx = np.arange(s, min(s + 400, n))
        ov[np.arange(len(idx)), idx] = False
        overl += int(ov.sum())
    return inside, volok, overl // 2, int((~pos).sum())


def main():
    sample = int(os.environ.get('R63_SAMPLE', '1'))
    AUT = automorphisms()
    print("graph %s: n = %d, |E| = %d, |Aut| = %d; L = %s (own Theorem-M enumeration)" % (GRAPH, N_PTS, len(EDGES), len(AUT), L))
    orbits = []; seen = set()
    for e in sorted(EDGES):
        if e in seen: continue
        o = sorted({tuple(sorted((p[e[0]], p[e[1]]))) for p in AUT}); seen |= set(o); orbits.append(o)
    print("edge orbits:", orbits)
    if GRAPH in ('C7bar', 'C9bar', 'C11bar', 'C13bar', 'C15bar'):
        nn = N_PTS
        print("   cyclic distances per orbit:", [sorted({min(v - u, nn - (v - u)) for u, v in o}) for o in orbits],
              "; |Aut| = %d = |D%d|:" % (2 * nn, nn), len(AUT) == 2 * nn,
              "; Aut = {rotations, reflections}:",
              set(AUT) == {tuple((s * i + r) % nn for i in range(nn)) for r in range(nn) for s in (1, -1)})
    print("   graph distances: max %d (diameter); root-box bound per non-edge pair = graph distance" % max(max(r) for r in GD))
    covered = {}
    allok = True
    for fn in sys.argv[1:]:
        t0 = time.time()
        lines = open(fn).read().splitlines()
        cfg = json.loads(lines[0])['config']; root = json.loads(lines[0])['root']
        e = tuple(sorted(cfg['enorm'])); ke = pid(*e); frame = tuple(cfg['frame'])
        sym = [(a, tuple(xs)) for a, xs in cfg.get('sym', [])]
        coords = sorted(k for k, (u, v) in enumerate(PAIRS) if (u in frame or v in frame) and k != ke)
        rootq = {int(k): (Q(a), Q(b)) for k, (a, b) in root.items()}
        hdr_ok = (cfg['graph'] == GRAPH and cfg['cap'] == 'edge' and e in EDGES and sorted(rootq) == coords
                  and all(rootq[k] == (Q(0), Q(GD[PAIRS[k][0]][PAIRS[k][1]])) for k in coords))
        ch_ok = check_chains(sym, frame, e)
        objs = [json.loads(ln) for ln in lines[1:]]
        leaves = [ln for ln, o in zip(lines[1:], objs) if 'leaf' in o]
        unfinished = sum(1 for o in objs if 'unfinished' in o)
        other = sorted({k for o in objs for k in o if k not in ('leaf', 'sub', 'split', 'nodes', 'subdone')})
        boxes = [{int(k): (Q(a), Q(b)) for k, (a, b) in json.loads(ln)['leaf']['box'].items()} for ln in leaves]
        keys_ok = all(sorted(bx) == coords for bx in boxes)
        inside, volok, overl, degen = tiling(rootq, boxes, coords)
        print("== %s: e* = %s, frame %s, chains %s" % (os.path.basename(fn), e, frame, sym))
        print("   header/root box ok: %s; chains valid: %s; leaves %d (unfinished %d; other line keys %s); box keys ok: %s; coordinates %d" % (
            hdr_ok, ch_ok, len(leaves), unfinished, other, keys_ok, len(coords)))
        print("   tiling: inside root %s, exact volume identity %s, overlapping pairs %d, zero-width leaves %d" % (
            inside, volok, overl, degen))
        lp_idx = [i for i, ln in enumerate(leaves)]
        chosen = [leaves[i] for i in lp_idx if (i % sample == 0) or '"empty"' in leaves[i]]
        CH = 50
        jobs = [(chosen[s:s + CH], ke, sym) for s in range(0, len(chosen), CH)]
        stats = {}; worst = None; fails = []; nzero = 0
        with Pool(8) as pool:
            for res in pool.imap_unordered(work, jobs):
                for st, b, kind, bx, isz in res:
                    stats[st] = stats.get(st, 0) + 1
                    nzero += bool(isz)
                    if b is not None and (worst is None or b > worst): worst = b
                    if not st.endswith('ok'): fails.append((st, bx))
        ok = hdr_ok and ch_ok and keys_ok and inside and volok and overl == 0 and unfinished == 0 and not fails
        print("   leaves checked %d: %s; exact-zero bounds %d; max certified bound %s; [%.0fs]  -> %s" % (
            len(chosen), dict(sorted(stats.items())), nzero, worst, time.time() - t0, 'OK' if ok else 'PROBLEM'))
        for f in fails[:5]: print("   FAIL", f)
        allok &= ok
        if ok: covered[e] = os.path.basename(fn)
    for o in orbits:
        hit = [e for e in o if e in covered]
        print("   orbit %s: %s" % (o, ('covered by ' + covered[hit[0]]) if hit else 'NOT COVERED'))
        allok &= bool(hit)
    print("AUDIT RESULT:", "all checks passed" if allok else "PROBLEMS FOUND")
    return allok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
