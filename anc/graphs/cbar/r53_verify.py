"""R53 independent exact verifier for the certificate files of r53_bb.py.

Does NOT import r53_engine / r53_bb.  For a certificate file it checks, in exact rational arithmetic:
 1. the weighted graph (rebuilt from r42_gap_analysis.json / built-in definitions) and L(w) (own Theorem-M formula,
    own enumeration of 3-colourings);
 2. the root box: every coordinate (pair meeting the frame, except the normalization pair) has the range
    [0, graph distance] (cap=edge: every edge <= 1 forces d <= graph distance) or [0, 1] (cap=diam);
 3. the leaves tile the root box (recursive guillotine reconstruction + volume identity);
 4. every 'empty' leaf: own interval propagation (triangle inequalities, caps, normalization) to a fixpoint yields
    an empty interval;
 5. every 'lp' leaf: the stored intervals contain the verifier's own propagated intervals (hence are valid);
    every certificate row is rebuilt from its label (triangle, McCormick, Ptolemy, Ptolemy difference form,
    square tangent/secant,
    Berg-Nikolaev, CN via-t with AM-GM, epigraph) with the stored intervals; multipliers y >= 0; then the weak-duality
    bound  sum_i y_i b_i + sum_v max_{x_v in [lo_v,hi_v]} (c - A^T y)_v x_v  is computed exactly and must be <= 0.
Usage: r53_verify.py FILE.jsonl [FILE2.jsonl ...]
"""
import sys, os, json, itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
BIG = Fr(1000); SMAX = Fr(10 ** 4)


# ------------------------------------------------------------------------------ graph and L, independently
DISC3 = {'K3uK2': (5, [(0, 1), (0, 2), (1, 2), (3, 4)]),
         'K3uP3': (6, [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5)]),
         'pawuK2': (6, [(0, 1), (0, 2), (1, 2), (0, 3), (4, 5)])}


def build_graph(name):
    if name in DISC3:                   # disconnected graphs of Corollary 8.7 (added for version 5)
        n, E = DISC3[name]; W = {}
        for u, v in E: W[(u, v)] = W.get((u, v), 0) + 1
        return n, W
    if name == 'K1K3K2':
        E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)]
        n = 6; W = {}
        for u, v in E: W[(u, v)] = W.get((u, v), 0) + 1
        return n, W
    if name.startswith('C') and name.endswith('bar'):
        m = int(name[1:-3]); W = {}
        for i in range(m):
            for j in range(i + 1, m):
                if (j - i) % m not in (1, m - 1): W[(i, j)] = 1
        return m, W
    small = {'G5': '5.10', 'C5': '5.14', 'G5pend': '6.15', 'net': '6.21', 'C5pend': '6.26', 'triP3': '6.31',
             'bowtiepend': '6.32', 'K1K4epend': '6.57', 'K5pend': '6.81'}
    if name in small:
        g = next(x for x in json.load(open(os.path.join(HERE, 'r13_certificates.json'))) if x['gid'] == small[name])
        W = {}
        for u, v_ in g['E']:
            W[tuple(sorted((u, v_)))] = 1
        return g['n'], W
    d = json.load(open(os.path.join(HERE, 'r42_gap_analysis.json')))
    gg = {('G' + g['gid']): g for g in d['gap_graphs']}
    if name.endswith('q'):
        g = gg[name[:-1]]
        rep = list(range(7))
        for c in g['twin_classes']:
            for v in c: rep[v] = min(c)
        keep = sorted(set(rep)); lab = {v: i for i, v in enumerate(keep)}
        W = {}
        for u, v in g['E']:
            a, b = sorted((lab[rep[u]], lab[rep[v]]))
            W[(a, b)] = W.get((a, b), 0) + 1
        return len(keep), W
    g = gg[name]; W = {}
    for u, v in g['E']:
        W[tuple(sorted((u, v)))] = 1
    return 7, W


def omega(x, y, z):
    x, y, z = Fr(x), Fr(y), Fr(z)
    fl = max(x + y, y + z, z + x)
    if min(x, y, z) > 0:
        a, b, c = sorted((x, y, z))
        if 1 / a <= 1 / b + 1 / c:
            return max(fl, (x * y + y * z + z * x) ** 2 / (4 * x * y * z))
    return fl


def L_of(n, W):
    best = Fr(0)
    for col in itertools.product(range(3), repeat=n - 1):
        col = (0,) + col; cw = [Fr(0)] * 3   # 01, 02, 12
        for (u, v), w in W.items():
            a, b = sorted((col[u], col[v]))
            if a != b: cw[a + b - 1] += w
        best = max(best, omega(cw[0], cw[1], cw[2]))
    return best


def graph_dist(n, W):
    INF = 99; d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for (u, v), w in W.items():
        if w > 0: d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k] + d[k][j] < d[i][j]: d[i][j] = d[i][k] + d[k][j]
    return d


# ------------------------------------------------------------------------------ verifier
class V:
    def __init__(self, cfg):
        self.cfg = cfg
        self.n, self.W = build_graph(cfg['graph'])
        self.L = L_of(self.n, self.W)
        self.P = [(i, j) for i in range(self.n) for j in range(i + 1, self.n)]
        self.idx = {p: k for k, p in enumerate(self.P)}
        self.F = tuple(cfg['frame']); self.e = tuple(sorted(cfg['enorm'])); self.ke = self.idx[self.e]
        self.cap = cfg['cap']
        # rows permitted by the declared constraint classes: auxiliary-variable rows (MC products, SQs/SQt squares, EPI
        # for C(d)) are always valid; T, P, PD need 'T', 'P', 'PD'; the CAT(0)-only rows BN and CN/CNG need 'B' and 'CN'
        self.use = list(cfg.get('use', []))
        al = {'MC', 'EPI', 'SQs', 'SQt'}
        for u_, labs in (('T', {'T'}), ('P', {'P'}), ('PD', {'PD'}), ('B', {'BN'}), ('CN', {'CN', 'CNG'})):
            if u_ in self.use: al |= labs
        if cfg.get('sym'): al.add('SYM')
        self.allowed = al
        self.coords = [k for k, (u, v) in enumerate(self.P) if (u in self.F or v in self.F) and k != self.ke]
        self.w = [Fr(self.W.get(p, 0)) for p in self.P]
        self.sym = [(a, tuple(xs)) for a, xs in cfg.get('sym', [])]
        self.sym_ok = self.check_sym()
        self.edges = [k for k in range(len(self.P)) if self.w[k] > 0]

    def g(self, i, j): return self.idx[(min(i, j), max(i, j))]

    def check_sym(self):
        """sort chains (a, xs): every permutation of xs (fixing all other vertices) must be a weighted automorphism that
        maps the frame and the normalization pair to themselves; chains have disjoint sets, and no key point lies in
        any chain set.  Then every configuration can be relabelled (within the case) to satisfy all chains at once."""
        sets = [set(xs) for a, xs in self.sym]
        if any(sets[i] & sets[j] for i in range(len(sets)) for j in range(i + 1, len(sets))): return False
        allx = set().union(*sets) if sets else set()
        for a, xs in self.sym:
            if a in allx or len(xs) < 2: return False
            for perm in itertools.permutations(xs):
                p = list(range(self.n))
                for x, y in zip(xs, perm): p[x] = y
                if any(self.W.get(tuple(sorted((p[u], p[v]))), 0) != w for (u, v), w in self.W.items() if w):
                    return False
                if sum(1 for (u, v), w in self.W.items() if w) != sum(
                        1 for (u, v), w in self.W.items() if w and self.W.get(tuple(sorted((p[u], p[v]))), 0)):
                    return False
                if {p[f] for f in self.F} != set(self.F): return False
                if {p[self.e[0]], p[self.e[1]]} != set(self.e): return False
        return True

    def propagate(self, box, rounds=60):
        N = len(self.P); INF = Fr(10 ** 6)
        lo = [Fr(0)] * N; hi = [INF] * N
        lo[self.ke] = hi[self.ke] = Fr(1)
        for k, (a, b) in box.items():
            lo[k] = max(lo[k], a); hi[k] = min(hi[k], b)
        for k in range(N):
            if self.cap == 'diam' or (self.cap == 'edge' and k in self.edges):
                hi[k] = min(hi[k], Fr(1))
        trip = []
        for i, j, k in itertools.permutations(range(self.n), 3):
            if i < j: trip.append((self.g(i, j), self.g(i, k), self.g(j, k)))
        for _ in range(rounds):
            ch = False
            for a, b, c in trip:
                if hi[b] + hi[c] < hi[a]: hi[a] = hi[b] + hi[c]; ch = True
                if lo[a] - hi[c] > lo[b]: lo[b] = lo[a] - hi[c]; ch = True
                if lo[a] - hi[b] > lo[c]: lo[c] = lo[a] - hi[b]; ch = True
            if any(lo[k] > hi[k] for k in range(N)): return None
            if not ch: break
        return lo, hi

    def check_leaf(self, leaf):
        box = {int(k): (Fr(a), Fr(b)) for k, (a, b) in leaf['box'].items()}
        if set(box) != set(self.coords):
            return False, 'box keys'
        own = self.propagate(box)
        if leaf['kind'] == 'empty':
            return own is None, 'empty'
        if own is None:
            return True, 'lp leaf in an empty box'
        lo = [Fr(x) for x in leaf['lo']]; hi = [Fr(x) for x in leaf['hi']]
        olo, ohi = own
        for k in range(len(self.P)):
            if not (lo[k] <= olo[k] and hi[k] >= ohi[k]):
                return False, f'interval {self.P[k]} not valid'
            if lo[k] < 0: return False, 'negative lower bound'
        # variables: ('d',k), ('p',k1,k2), ('q',k), 'z', 's'
        res = {}; tot = Fr(0)

        def add(var, coef):
            res[var] = res.get(var, Fr(0)) + coef

        def bounds(var):
            if var[0] == 'd': return lo[var[1]], hi[var[1]]
            if var[0] == 'p': return lo[var[1]] * lo[var[2]], hi[var[1]] * hi[var[2]]
            if var[0] == 'q': return lo[var[1]] ** 2, hi[var[1]] ** 2
            if var == ('z',): return Fr(0), 2 * max(hi)     # 2 lam^T D lam <= 2 max d
            if var == ('s',): return Fr(0), SMAX
            raise ValueError(var)

        def prodvar(k1, k2):
            if k1 == self.ke: return ('d', k2)
            if k2 == self.ke: return ('d', k1)
            return ('p', min(k1, k2), max(k1, k2))
        for k in self.edges: add(('d', k), self.w[k])
        add(('z',), -self.L); add(('s',), -BIG)
        for lab, ystr in leaf['cert']:
            if lab[0] not in self.allowed:
                return False, 'row ' + str(lab[0]) + ' not permitted by use=' + ','.join(self.use)
            y = Fr(ystr)
            if y < 0: return False, 'negative multiplier'
            if y == 0: continue
            t = lab[0]; row = {}; rhs = Fr(0); slack = True
            if t == 'T':
                a, b, c = lab[1:]
                # must be a genuine triangle: pairs (i,j), (i,k), (k,j)
                pa, pb, pc = self.P[a], self.P[b], self.P[c]
                pts = set(pa) | set(pb) | set(pc)
                if not (len(pts) == 3 and set(pb) | set(pc) == pts and set(pb) & set(pc) and
                        (set(pb) & set(pc)).isdisjoint(pa)):
                    return False, 'bad triangle'
                row = {('d', a): Fr(1), ('d', b): Fr(-1), ('d', c): Fr(-1)}
            elif t == 'MC':
                k1, k2, j = lab[1:]
                if k1 == k2:
                    return False, 'bad MC (repeated coordinate)'
                v = prodvar(k1, k2)
                if v[0] != 'p':
                    return False, 'product variable'
                l1, h1, l2, h2 = lo[k1], hi[k1], lo[k2], hi[k2]
                if j == 0: row = {('d', k1): l2, ('d', k2): l1, v: Fr(-1)}; rhs = l1 * l2
                elif j == 1: row = {('d', k1): h2, ('d', k2): h1, v: Fr(-1)}; rhs = h1 * h2
                elif j == 2: row = {v: Fr(1), ('d', k1): -h2, ('d', k2): -l1}; rhs = -l1 * h2
                elif j == 3: row = {v: Fr(1), ('d', k1): -l2, ('d', k2): -h1}; rhs = -h1 * l2
                else: return False, 'bad MC'
            elif t == 'P':
                terms = lab[1:]
                # verify it is a Ptolemy inequality of a quadruple: three products = three perfect matchings
                def pr(tm):
                    if tm[0] == 'd': return (tm[1], self.ke)
                    return (tm[1], tm[2])
                prs = [pr(tm) for tm in terms]
                quad = set()
                for k1, k2 in prs:
                    quad |= set(self.P[k1]) | set(self.P[k2])
                if len(quad) != 4: return False, 'bad Ptolemy quad'
                for k1, k2 in prs:
                    if set(self.P[k1]) & set(self.P[k2]) or len(set(self.P[k1]) | set(self.P[k2])) != 4:
                        return False, 'bad Ptolemy matching'
                if len({frozenset((min(a, b), max(a, b))) for a, b in prs}) != 3: return False, 'Ptolemy repeat'
                for tm, sg in zip(terms, (1, -1, -1)):
                    var = prodvar(*pr(tm))
                    row[var] = row.get(var, Fr(0)) + sg
            elif t == 'PD':
                a, b, c, d = lab[1:]
                if len({a, b, c, d}) != 4: return False, 'bad PD'
                kac, kbd, kbc, kad, kab, kcd = (self.g(a, c), self.g(b, d), self.g(b, c), self.g(a, d), self.g(a, b),
                                                self.g(c, d))
                m, r = (lo[kac] + hi[kac]) / 2, (hi[kac] - lo[kac]) / 2
                m2, r2 = (lo[kbc] + hi[kbc]) / 2, (hi[kbc] - lo[kbc]) / 2
                # valid: d_ac*v - u*d_bc <= d_ab*d_cd (Ptolemy) with u = d_ad - d_ac, v = d_bd - d_bc, |u|,|v| <= d_cd
                for var, cf in ((('d', kbd), m), (('d', kbc), -m), (('d', kad), -m2), (('d', kac), m2),
                                (('d', kcd), -(hi[kab] + r + r2))):
                    row[var] = row.get(var, Fr(0)) + cf
            elif t == 'SQs':
                k = lab[1]; l, h = lo[k], hi[k]
                row = {('q', k): Fr(1), ('d', k): -(l + h)}; rhs = -l * h
            elif t == 'SQt':
                k, tt = lab[1], Fr(lab[2])
                row = {('d', k): 2 * tt, ('q', k): Fr(-1)}; rhs = tt * tt
            elif t == 'BN':
                D, S = lab[1], lab[2]
                # D = two diagonals, S = four sides of a quadrilateral x y z w (diagonals xz, yw)
                pd = [self.P[k] for k in D]; ps = [self.P[k] for k in S]
                pts = set(pd[0]) | set(pd[1])
                if len(pts) != 4 or set(pd[0]) & set(pd[1]): return False, 'bad BN diagonals'
                allp = {frozenset(p) for p in itertools.combinations(sorted(pts), 2)}
                if {frozenset(p) for p in ps} != allp - {frozenset(p) for p in pd} or len(ps) != 4:
                    return False, 'bad BN sides'
                for k in D: row[('q', k)] = row.get(('q', k), Fr(0)) + 1
                for k in S: row[('q', k)] = row.get(('q', k), Fr(0)) - 1
            elif t == 'CN':
                x, yy, f, f2, tt, m1, m2 = lab[1], lab[2], lab[3], lab[4], Fr(lab[5]), Fr(lab[6]), Fr(lab[7])
                if not (0 < tt < 1 and m1 > 0 and m2 > 0): return False, 'bad CN params'
                if not (f in self.F and f2 in self.F and f != f2 and x not in (f, f2) and yy not in (f, f2) and x != yy):
                    return False, 'bad CN points'
                row = {('d', self.g(x, yy)): Fr(1)}
                for v, m in ((x, m1), (yy, m2)):
                    cc = 1 / (2 * m)
                    for kk, coef in ((self.g(v, f), (1 - tt) * cc), (self.g(v, f2), tt * cc),
                                     (self.g(f, f2), -tt * (1 - tt) * cc)):
                        row[('q', kk)] = row.get(('q', kk), Fr(0)) - coef
                    rhs += m / 2
            elif t == 'CNG':
                A, B, C, C2, tt, m1, m2 = lab[1], lab[2], lab[3], lab[4], Fr(lab[5]), Fr(lab[6]), Fr(lab[7])
                if not (0 < tt < 1 and m1 > 0 and m2 > 0 and len({A, B, C, C2}) == 4):
                    return False, 'bad CNG'
                # CN inequality at m_t on the geodesic [A,B] (any CAT(0) space) + triangle + AM-GM
                row = {('d', self.g(C, C2)): Fr(1)}
                for vv, m in ((C, m1), (C2, m2)):
                    cc = 1 / (2 * m)
                    for kk, coef in ((self.g(vv, A), (1 - tt) * cc), (self.g(vv, B), tt * cc),
                                     (self.g(A, B), -tt * (1 - tt) * cc)):
                        row[('q', kk)] = row.get(('q', kk), Fr(0)) - coef
                    rhs += m / 2
            elif t == 'SYM':
                a, x1, x2 = lab[1:]
                if not self.sym_ok or not any(a == ca and (x1, x2) in zip(xs, xs[1:]) for ca, xs in self.sym):
                    return False, 'SYM row not from a validated chain'
                row = {('d', self.g(a, x1)): Fr(1), ('d', self.g(a, x2)): Fr(-1)}
            elif t == 'EPI':
                lam = [Fr(s) for s in lab[1]]
                if any(l < 0 for l in lam) or sum(lam) != 1 or len(lam) != self.n: return False, 'bad lambda'
                row = {('z',): Fr(-1)}
                for k, (u, v) in enumerate(self.P):
                    cf = 4 * lam[u] * lam[v]
                    if cf: row[('d', k)] = cf
                slack = False
            else:
                return False, 'unknown label ' + str(t)
            if slack:
                row[('s',)] = row.get(('s',), Fr(0)) - 1
            tot += y * rhs
            for var, a in row.items():
                add(var, -y * a)
        for var, r in res.items():
            l, h = bounds(var)
            if r > 0: tot += r * h
            elif r < 0: tot += r * l
        return tot <= 0, f'bound {float(tot):.3e}'


def vol(box, keys):
    v = Fr(1)
    for k in keys:
        v *= box[k][1] - box[k][0]
    return v


def tiles(root, boxes, keys):
    """recursive guillotine check that `boxes` (dicts) partition `root`."""
    stack = [(root, boxes)]
    while stack:
        B, L = stack.pop()
        if len(L) == 1 and all(L[0][k] == B[k] for k in keys):
            continue
        if not L: return False
        done = False
        for k in keys:
            cuts = sorted({b[k][0] for b in L if B[k][0] < b[k][0] < B[k][1]})
            for c in cuts:
                if all(b[k][1] <= c or b[k][0] >= c for b in L):
                    B1 = dict(B); B1[k] = (B[k][0], c); B2 = dict(B); B2[k] = (c, B[k][1])
                    stack.append((B1, [b for b in L if b[k][1] <= c]))
                    stack.append((B2, [b for b in L if b[k][0] >= c]))
                    done = True; break
            if done: break
        if not done: return False
    return True


def verify_file(fn):
    lines = open(fn).read().splitlines()
    head = json.loads(lines[0]); cfg = head['config']
    v = V(cfg)
    print(f"== {os.path.basename(fn)}: graph {cfg['graph']} n={v.n} L={v.L} frame {cfg['frame']} enorm {cfg['enorm']} "
          f"cap {cfg['cap']}")
    root = {int(k): (Fr(a), Fr(b)) for k, (a, b) in head['root'].items()}
    gd = graph_dist(v.n, v.W)
    ok = set(root) == set(v.coords)
    for k in v.coords:
        u, w_ = v.P[k]
        want = (Fr(0), Fr(1) if cfg['cap'] == 'diam' else Fr(gd[u][w_]))
        if root[k] != want: ok = False
    print(f"   root box = [0, graph distance] (resp. [0,1]) on all {len(v.coords)} coordinates: {ok}")
    leaves = []; unf = 0
    for ln in lines[1:]:
        r = json.loads(ln)
        if 'leaf' in r: leaves.append(r['leaf'])
        if 'unfinished' in r: unf += 1
    boxes = [{int(k): (Fr(a), Fr(b)) for k, (a, b) in lf['box'].items()} for lf in leaves]
    tv = sum((vol(b, v.coords) for b in boxes), Fr(0)) == vol(root, v.coords)
    tl = tiles(root, boxes, v.coords) if unf == 0 else False
    print(f"   leaves {len(leaves)}, unfinished {unf}; volume identity {tv}; guillotine tiling {tl}")
    bad = 0; kinds = {}
    for lf in leaves:
        good, msg = v.check_leaf(lf)
        kinds[lf['kind']] = kinds.get(lf['kind'], 0) + 1
        if not good:
            bad += 1
            if bad <= 5: print("   FAILED leaf:", msg, lf['box'])
    allok = ok and tv and tl and bad == 0 and unf == 0
    print(f"   leaf kinds {kinds}; failed {bad}  ->  {'ALL CHECKS PASSED' if allok else 'NOT VERIFIED'}")
    return allok


if __name__ == "__main__":
    res = [verify_file(f) for f in sys.argv[1:]]
    print("SUMMARY:", sum(res), "of", len(res), "files verified")
    sys.exit(0 if res and all(res) else 1)
