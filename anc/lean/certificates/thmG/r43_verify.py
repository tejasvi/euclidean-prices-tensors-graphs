"""R43 INDEPENDENT VERIFIER (sympy + fractions; shares no code with r43_engine.py / r43_*_search.py / r39_*.py).

PART A  local window certificates.  For every certificate file used by the proof (R43's new ones and R39's), every
        leaf and every kappa endpoint: theta in the simplex; window weights >= 0, M0, M1 >= 0 and <= 1/KAPPA1
        (lambda in Delta for every N with N - 2 >= 1/KAPPA1 ... see R43 §2); the localized functional is REBUILT from
        its definition with kappa a symbol (anchor weights 1/kappa - M0, 1/kappa - M1, far-edge count
        1/kappa + 1 - n_int - n_coord) and checked to be a polynomial of degree <= 1 in kappa; the identity
        F = P + sum(mult * hypothesis slack) + sum(c_xy d_xy) is checked with all slacks written in distance symbols,
        c_xy constants >= 0, P free of distances and multilinear in (sigma, delta); P >= 0 at every box vertex
        (exact rationals); the leaves tile the region box recomputed from the eta-pattern.
PART B  coverage (pure combinatorics, exhaustive over sign vectors).
PART C  end to end on explicit graphs: the FULL n x n functional sum_i theta_i Phi_{lambda_i} of an explicit unicyclic
        graph (actual N, L, lambda_i in Delta(V) checked), with the kappa = 1/(N-2) interpolated multipliers, every far
        edge with its own symbol, is checked to equal P + sum mult*slack + sum_far (1 - d_e) + sum c_xy d_xy exactly,
        and P >= 0 at all vertices.
Usage: python3 -I r43_verify.py [A] [B] [C] [M]
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[v] = "1"
import sys, json, itertools, time
from fractions import Fraction
import sympy as sp
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
FAILS = []


def fail(msg):
    FAILS.append(msg)
    print('   FAIL:', msg, flush=True)


def rat(s):
    return sp.Rational(str(s))


# =====================================================================================================================
# PART A
# =====================================================================================================================
def load_local_cases():
    """returns list of dicts: file, name, W, inner (set of frozensets), coord (set of (x,k)), eps (dict), pat, leaves,
    kappas (list of str)"""
    out = []
    # ---- R39 (case I for every unicyclic graph with cycle >= 9; interior windows for II-anchor / II-inner)
    d = json.load(open(os.path.join(HERE, 'r39_certs.json')))
    MV = d['MV']; n = 2 * MV + 1
    cyc = set(frozenset((i, (i + 1) % n)) for i in range(n))
    for name, c in d['cases'].items():
        W = [int(x) for x in c['W']]
        inner = set(e for e in (frozenset(p) for p in itertools.combinations(W, 2)) if e in cyc)
        coord = set()
        for x in W:
            if frozenset((x, 0)) in cyc:
                coord.add((x, 0))
            if frozenset((x, 1)) in cyc:
                coord.add((x, 1))
        eps = {x: (1 if x % 2 == 1 else -1) for x in W}
        out.append(dict(file='r39_certs.json', name=name, W=W, inner=inner, coord=coord, eps=eps,
                        pat={int(k): v for k, v in c['pat'].items()}, leaves=c['leaves'], K1=d['KAPPA1']))
    # ---- R43 Case II-anchor left windows
    for fn in ['r43_caseII_certs_k1_8.json']:
        d = json.load(open(os.path.join(HERE, fn)))
        for name, c in d['cases'].items():
            W = [int(x) for x in c['W']]
            out.append(dict(file=fn, name=name, W=W, inner=set(frozenset(e) for e in c['inner']),
                            coord=set((int(x), int(k)) for x, k in c['coord']),
                            eps={x: (1 if x % 2 == 1 else -1) for x in W},
                            pat={int(k): v for k, v in c['pat'].items()}, leaves=c['leaves'], K1=d['KAPPA1']))
    # ---- R43 Case II-inner D5
    for fn in ['r43_inner_certs_k1_7.json', 'r43_inner_certs_k1_8.json', 'r43_inner_certs_k1_6.json']:
        d = json.load(open(os.path.join(HERE, fn)))
        for name, c in d['cases'].items():
            W = [int(x) for x in c['W']]
            out.append(dict(file=fn, name=name, W=W, inner=set(frozenset(e) for e in c['inner']),
                            coord=set((int(x), int(k)) for x, k in c['coord']),
                            eps={int(x): int(v) for x, v in c['eps'].items()},
                            pat={int(k): v for k, v in c['pat'].items()}, leaves=c['leaves'], K1=d['KAPPA1']))
    # ---- R43 small cycles
    for kind, m, tag in [(k_, m_, '') for k_ in ('I', 'IIa', 'IIi') for m_ in (1, 2, 3)] + [('IIi', 2, '_disc')]:
        if True:
            fn = f'r43_small_{kind}_m{m}{tag}_certs.json'
            p = os.path.join(HERE, fn)
            if not os.path.exists(p):
                continue
            d = json.load(open(p))
            W = [int(x) for x in d['W']]
            for name, c in d['regions'].items():
                out.append(dict(file=fn, name=name, W=W, inner=set(frozenset(e) for e in d['inner']),
                                coord=set((int(x), int(k)) for x, k in d['coord']),
                                eps={int(x): int(v) for x, v in d['eps'].items()},
                                pat={int(k): v for k, v in c['pat'].items()}, leaves=c['leaves'], K1=d['KAPPA1']))
    return out


def parse_mixture(spec):
    assert spec[0] == 'mix'
    out = []
    for t, s in spec[1]:
        ell = {int(x): rat(v) for x, v in s[0].items()}
        out.append((rat(t), ell, rat(s[1])))
    return out


class LocSym:
    def __init__(self, W):
        self.W = sorted(W)
        self.sg = {x: sp.Symbol(f'sg_{x}') for x in self.W}
        self.dl = {x: sp.Symbol(f'dl_{x}') for x in self.W}
        self.Dsym = {frozenset((x, y)): sp.Symbol(f'D_{x}_{y}') for x, y in itertools.combinations(self.W, 2)}
        self.k = sp.Symbol('kap')

    def r(self, x):       # d(x, A0)
        return (self.sg[x] + self.dl[x]) / 2

    def s(self, x):       # d(x, A1)
        return (self.sg[x] - self.dl[x]) / 2

    def D(self, x, y):
        return self.Dsym[frozenset((x, y))]


def local_functional(L, case, ell, M0):
    """rebuild F from the definition (kappa symbolic)"""
    k = L.k
    S = sum(ell.values())
    M1 = S - 1 - M0
    lA0, lA1 = 1 / k - M0, 1 / k - M1
    W = case['W']
    terms = k * lA0 * lA1 * 1
    for x in W:
        terms += k * lA0 * ell.get(x, 0) * L.r(x) + k * lA1 * ell.get(x, 0) * L.s(x)
    for x, y in itertools.combinations(sorted(W), 2):
        terms += k * ell.get(x, 0) * ell.get(y, 0) * L.D(x, y)
    n_int, n_coord = len(case['inner']), len(case['coord'])
    edges = 1                                            # the frame edge, d(A0,A1) = 1
    for e in case['inner']:
        x, y = sorted(e)
        edges += L.D(x, y)
    for x, kk in case['coord']:
        edges += L.r(x) if kk == 0 else L.s(x)
    n_far = (1 / k + 2) - 1 - n_int - n_coord            # N - 1 - n_int - n_coord with N = 1/kappa + 2
    return sp.expand(terms - edges - n_far)


def slack_expr(L, case, name, ):
    kind = name[0]
    if kind in ('U', 'L'):
        x, y, b = int(name[1]), int(name[2]), name[3]
        rx, sx, ry, sy, D = L.r(x), L.s(x), L.r(y), L.s(y), L.D(x, y)
        tab = {'U0': rx + ry - D, 'U1': sx + sy - D, 'UP': rx * sy + sx * ry - D,
               'L0+': D - (rx - ry), 'L0-': D + (rx - ry), 'L1+': D - (sx - sy), 'L1-': D + (sx - sy),
               'LP+': D - (rx * sy - sx * ry), 'LP-': D + (rx * sy - sx * ry)}
        if (kind == 'U') != (b in ('U0', 'U1', 'UP')):
            raise ValueError('bound kind mismatch ' + str(name))
        return tab[b]
    if kind == 'T':
        x, y, z = int(name[1]), int(name[2]), int(name[3])
        assert len({x, y, z}) == 3 and all(q in case['W'] for q in (x, y, z))
        return L.D(x, z) + L.D(z, y) - L.D(x, y)
    if kind == 'ME':
        x, y = int(name[1]), int(name[2])
        if frozenset((x, y)) not in case['inner']:
            raise ValueError('ME on a non-local edge ' + str(name))
        return 1 - L.D(x, y)
    if kind == 'G':
        nm = name[1]
        x = int(nm[3:])
        if nm.startswith('1-s'):
            if (x, 1) not in case['coord']:
                raise ValueError('coordinate inequality without coordinate edge ' + nm)
            return 1 - L.s(x)
        if nm.startswith('1-r'):
            if (x, 0) not in case['coord']:
                raise ValueError('coordinate inequality without coordinate edge ' + nm)
            return 1 - L.r(x)
    raise ValueError('unknown column ' + str(name))


def region_box(case):
    box = []
    for x in sorted(case['W']):
        box.append((Fraction(1), Fraction(2)))
        lo, hi = Fraction(-1), Fraction(1)
        if x in case['pat']:
            sgn = (1 if case['pat'][x] == '+' else -1) * case['eps'][x]
            if sgn == 1:
                lo = Fraction(0)
            else:
                hi = Fraction(0)
        box.append((lo, hi))
    return box


def leaf_box(case, leaf):
    """leaf boxes are stored in window order (sigma, delta per point); reorder to sorted-label order"""
    order = list(case['W'])
    raw = [(Fraction(a), Fraction(b)) for a, b in leaf['box']]
    per = {x: (raw[2 * i], raw[2 * i + 1]) for i, x in enumerate(order)}
    out = []
    for x in sorted(case['W']):
        out += [per[x][0], per[x][1]]
    return out


def poly_to_frac(P, L):
    gens = []
    for x in L.W:
        gens += [L.sg[x], L.dl[x]]
    pol = sp.Poly(P, *gens)
    items = []
    for mon, cf in pol.terms():
        if any(e > 1 for e in mon):
            return None, 'not multilinear'
        items.append(([i for i, e in enumerate(mon) if e == 1], Fraction(int(cf.p), int(cf.q))))
    return items, None


def min_over_vertices(items, box):
    nv = len(box)
    mn = None
    for b in range(1 << nv):
        xv = [box[i][1] if (b >> i) & 1 else box[i][0] for i in range(nv)]
        tot = Fraction(0)
        for idx, cf in items:
            t = cf
            for i in idx:
                t *= xv[i]
            tot += t
        if mn is None or tot < mn:
            mn = tot
    return mn


def check_leaf(args):
    case, li, leaf = args
    msgs = []
    L = LocSym(case['W'])
    K1 = rat(case['K1'])
    mix = parse_mixture(leaf['spec'])
    th = [t for t, _, _ in mix]
    if any(t < 0 for t in th) or sum(th) != 1:
        msgs.append('theta not in simplex')
    Mmax = 1 / K1
    for t, ell, M0 in mix:
        S = sum(ell.values())
        M1 = S - 1 - M0
        if any(v < 0 for v in ell.values()) or M0 < 0 or M1 < 0:
            msgs.append('negative weight/mass')
        if M0 > Mmax or M1 > Mmax:
            msgs.append(f'M0/M1 > 1/KAPPA1: {M0}, {M1}')
        if any(x not in case['W'] for x in ell):
            msgs.append('weight outside window')
    # functional (mixture), symbolic in kappa
    F = sum(t * local_functional(L, case, ell, M0) for t, ell, M0 in mix)
    F = sp.expand(F)
    try:
        Fp = sp.Poly(F, L.k)
        if Fp.degree() > 1:
            msgs.append('F not affine in kappa')
    except sp.PolynomialError:
        msgs.append('F has negative powers of kappa')
    res = {}
    box = leaf_box(case, leaf)
    for kstr, cert in leaf['certs'].items():
        kv = rat(kstr)
        if kv not in (0, K1):
            msgs.append(f'unexpected kappa endpoint {kstr}')
        Fk = sp.expand(F.subs(L.k, kv))
        tot = 0
        nth = 0
        for name, val in cert['cert']['cols']:
            v = rat(val)
            if v < 0:
                msgs.append(f'negative multiplier {name}')
            if name[0] == 'theta':
                nth += v
                continue
            tot += v * slack_expr(L, case, name)
        if nth != 1:
            msgs.append('theta column != 1')
        R = sp.expand(Fk - tot)
        P = R
        for e, Ds in L.Dsym.items():
            c = sp.expand(R).coeff(Ds)
            if c.free_symbols:
                msgs.append(f'nonconstant coefficient of {Ds}: {c}')
                continue
            if c < 0:
                msgs.append(f'negative coefficient of {Ds}: {c}')
            P = P - c * Ds
        P = sp.expand(P)
        if any(s in P.free_symbols for s in L.Dsym.values()):
            msgs.append('P contains distances')
        items, err = poly_to_frac(P, L)
        if err:
            msgs.append(err)
            continue
        mn = min_over_vertices(items, box)
        if mn < 0:
            msgs.append(f'negative vertex value {mn} at kappa {kstr}')
        if str(mn) != cert.get('min', str(mn)):
            msgs.append(f'stored min {cert.get("min")} != recomputed {mn}')
        res[kstr] = mn
    return case['file'], case['name'], li, msgs, {k: str(v) for k, v in res.items()}


def check_tiling(case):
    R = region_box(case)
    vol = Fraction(1)
    for lo, hi in R:
        vol *= hi - lo
    boxes = [leaf_box(case, lf) for lf in case['leaves']]
    tot = Fraction(0)
    for b in boxes:
        v = Fraction(1)
        for (lo, hi), (Lo, Hi) in zip(b, R):
            if lo < Lo or hi > Hi or lo >= hi:
                return 'leaf not inside region'
            v *= hi - lo
        tot += v
    for b1, b2 in itertools.combinations(boxes, 2):
        if all(max(a[0], c[0]) < min(a[1], c[1]) for a, c in zip(b1, b2)):
            return 'overlapping leaves'
    if tot != vol:
        return f'leaves do not tile the region (volume {tot} vs {vol})'
    return None


def partA(pool):
    print('PART A: local certificates', flush=True)
    cases = load_local_cases()
    jobs = []
    for c in cases:
        err = check_tiling(c)
        if err:
            fail(f"{c['file']} {c['name']}: {err}")
        for li, lf in enumerate(c['leaves']):
            jobs.append((c, li, lf))
    t0 = time.time()
    summary = {}
    for fn, name, li, msgs, res in pool.imap(check_leaf, jobs):
        for m in msgs:
            fail(f'{fn} {name} leaf {li}: {m}')
        summary.setdefault((fn, name), []).append(res)
    for (fn, name), lst in summary.items():
        mins = {}
        for res in lst:
            for k, v in res.items():
                mins.setdefault(k, []).append(Fraction(v))
        print(f'   {fn:32s} {name:8s} leaves {len(lst):3d}  min vertex value per kappa: ' +
              ', '.join(f'{k}: {min(v)}' for k, v in sorted(mins.items())), flush=True)
    print(f'PART A: {len(jobs)} leaf certificates checked in {time.time() - t0:.1f}s', flush=True)


# =====================================================================================================================
# PART B: coverage
# =====================================================================================================================
R39_INTERIOR = {  # eta patterns relative to y*: offsets -2..+2
    'A': ('odd', ['+', '+', '+', '-', '-']), 'C': ('odd', ['+', '+', '+', '-', '+']),
    'A2': ('even', ['+', '+', '+', '-', '-']), 'C2': ('even', ['+', '+', '+', '-', '+'])}
LEFT = {'L1a': {2: '-', 3: '-'}, 'L1b': {2: '-', 3: '+'}, 'L2a': {2: '+', 3: '-', 4: '-'},
        'L2b': {2: '+', 3: '-', 4: '+'}, 'L3a': {2: '+', 3: '+', 4: '-', 5: '-'},
        'L3b': {2: '+', 3: '+', 4: '-', 5: '+'}}


def coverage_IIa(m):
    """positions 1..2m+2; inner 2..2m+1; s = signs of eta at inner positions (strict convention: '+' iff eta > 0).
    For every sign vector: either the vector or its reflection (x -> 2m+3-x, eta -> -eta) has first change y* <= m+1;
    the corresponding case window fits and its pattern holds."""
    T = 2 * m + 1
    cnt = {}
    for sg in itertools.product('+-', repeat=2 * m):
        s = {x: sg[x - 2] for x in range(2, T + 1)}
        s[1] = '+'; s[T + 1] = '-'

        def first_change(ss):
            return min(y for y in range(1, T + 1) if ss[y + 1] == '-')
        ys = first_change(s)
        use = s
        if ys >= m + 2:
            r = {x: ('-' if s[T + 2 - x] == '+' else '+') for x in range(2, T + 1)}   # x -> 2m+3-x, eta' = -eta
            r[1] = '+'; r[T + 1] = '-'
            ys = first_change(r)
            use = r
            if ys > m:
                return f'reflection does not help for {sg}'
        if ys <= 3:
            ok = [nm for nm, pat in LEFT.items() if all(use[x] == v for x, v in pat.items())]
            if len(ok) != 1:
                return f'left case ambiguous/missing for {sg}: {ok}'
            nm = ok[0]
            W = [2, 3, 4, 5, 6, T]
            if len(set(W)) != 6 or 7 == T:
                return 'left window degenerate'
        else:
            par = 'odd' if ys % 2 == 1 else 'even'
            ok = [nm for nm, (p, pat) in R39_INTERIOR.items() if p == par and
                  all(use[ys - 2 + i] == pat[i] for i in range(5))]
            if len(ok) != 1:
                return f'interior case missing for {sg}'
            nm = ok[0]
            W = list(range(ys - 2, ys + 4))
            if min(W) < 2 or max(W) > T - 1:      # interior window: inner positions, never containing T
                return f'interior window does not fit: {W} (m={m})'
        cnt[nm] = cnt.get(nm, 0) + 1
    return cnt


def coverage_I(m):
    """Case I (R39 §2.3) re-checked: positions 1..2m+1 (s_1 = +, s_{2m+1} = -), inner 2..2m; every sign vector falls
    into one of R39's 14 cases, whose window (placed as in R39) consists of distinct inner points with the pattern."""
    r39 = json.load(open(os.path.join(HERE, 'r39_certs.json')))
    TM = 2 * r39['MV']
    cnt = {}
    for sg in itertools.product('+-', repeat=2 * m - 1):
        s = {x: sg[x - 2] for x in range(2, 2 * m + 1)}
        s[1] = '+'; s[2 * m + 1] = '-'
        ys = min(y for y in range(1, 2 * m + 1) if s[y + 1] == '-')
        if 4 <= ys <= 2 * m - 3:
            nm = ('A' if s[ys + 2] == '-' else 'C') + ('' if ys % 2 == 1 else '2')
            ystar = 25 if ys % 2 == 1 else 26
            pl = {x: x - ystar + ys for x in r39['cases'][nm]['W']}
        elif ys <= 3:
            nm = f'L{ys}' + ('a' if s[ys + 2] == '-' else 'b')
            pl = {x: (x if x != TM else 2 * m) for x in r39['cases'][nm]['W']}
        else:
            nm = {2 * m: 'R0', 2 * m - 1: 'R1', 2 * m - 2: 'R2'}[ys]
            if nm == 'R2':
                nm += 'a' if s[2 * m] == '-' else 'b'
            pl = {x: (2 if x == 2 else x - TM + 2 * m) for x in r39['cases'][nm]['W']}
        c = r39['cases'][nm]
        if len(set(pl.values())) != 6 or not all(2 <= v <= 2 * m for v in pl.values()):
            return f'window does not fit for {sg} ({nm})'
        for x, v in c['pat'].items():
            if s[pl[int(x)]] != v:
                return f'pattern of {nm} violated for {sg}'
        # parity: eps must agree between canonical label and placed position
        if any((int(x) - pl[int(x)]) % 2 for x in c['W']):
            return f'parity mismatch {nm} for {sg}'
        cnt[nm] = cnt.get(nm, 0) + 1
    return cnt


def coverage_IIi(n):
    """cyclic delta-sign vectors on Z_n: find a window of 6 consecutive points matching R39 A/A2/C/C2 (in delta terms,
    after choosing orientation) or a D1 triple (3 consecutive equal signs; D5 window = 5 consecutive points)."""
    cnt = {'R39int': 0, 'D5': 0}
    for c in itertools.product('+-', repeat=n):
        found = None
        # D1
        for x in range(n):
            if c[(x - 1) % n] == c[x] == c[(x + 1) % n]:
                found = 'D5'; break
        if found is None:
            # bi,bi,mono forward or backward
            for orient in (1, -1):
                for y in range(n):
                    p = [c[(y + orient * i) % n] for i in range(-2, 4)]   # points y-2..y+3
                    e = [p[i] == p[i + 1] for i in range(5)]               # True = mono
                    if (not e[0]) and (not e[1]) and e[2]:
                        # translate to R39's labels: odd y* (labels 23..28) if delta(y-2) >= 0, else even y*
                        # (labels 24..29); eta = eps * delta-sign, eps_x = (-1)^(x+1); the anchor swap is not needed
                        lab0 = 23 if p[0] == '+' else 24
                        eta = []
                        for i in range(5):
                            ep = 1 if (lab0 + i) % 2 == 1 else -1
                            sg = 1 if p[i] == '+' else -1
                            eta.append('+' if ep * sg == 1 else '-')
                        par = 'odd' if lab0 == 23 else 'even'
                        okk = [nm for nm, (pp, pat) in R39_INTERIOR.items() if pp == par and pat == eta]
                        if len(okk) != 1:
                            return f'bi,bi,mono window does not match an R39 interior pattern: {p} -> {eta}'
                        found = 'R39int'
                        break
                if found:
                    break
        if found is None:
            return f'uncovered sign vector {c}'
        cnt[found] += 1
    return cnt


def coverage_firstchange(npos):
    """regions 'first sign change' on inner positions 2..npos (s_1 = +, s_{npos+1} = -): every sign vector lies in
    exactly one region (as generated by r43_small_search)."""
    regs = []
    last = npos
    for ys in range(1, last + 1):
        pat = {y: '+' for y in range(2, ys + 1)}
        if ys + 1 <= last:
            pat[ys + 1] = '-'
        if ys + 2 <= last:
            for s_ in '+-':
                p = dict(pat); p[ys + 2] = s_
                regs.append(p)
        else:
            regs.append(pat)
    for sg in itertools.product('+-', repeat=last - 1):
        s = {x: sg[x - 2] for x in range(2, last + 1)}
        k = sum(1 for p in regs if all(s[x] == v for x, v in p.items()))
        if k != 1:
            return f'sign vector {sg} in {k} regions'
    return len(regs)


def partB():
    print('PART B: coverage', flush=True)
    # the case patterns used by the coverage rules must be those stored with the certificates
    d = json.load(open(os.path.join(HERE, 'r43_caseII_certs_k1_8.json')))
    for nm, pat in LEFT.items():
        c = d['cases'][nm]
        if {int(k): v for k, v in c['pat'].items()} != pat:
            fail(f'IIa {nm}: stored pattern differs')
        W = [int(x) for x in c['W']]
        if W[:5] != [2, 3, 4, 5, 6] or sorted(map(tuple, c['inner'])) != [(2, 3), (3, 4), (4, 5), (5, 6)] or \
                sorted(map(tuple, c['coord'])) != sorted([(2, 1), (W[5], 1)]) or W[5] % 2 != 1 or W[5] <= 8:
            fail(f'IIa {nm}: stored window structure differs from W_L')
    r39 = json.load(open(os.path.join(HERE, 'r39_certs.json')))
    for nm, (par, pat) in R39_INTERIOR.items():
        c = r39['cases'][nm]
        W = [int(x) for x in c['W']]
        ys = 25 if par == 'odd' else 26
        if W != list(range(ys - 2, ys + 4)) or {int(k): v for k, v in c['pat'].items()} != \
                {ys - 2 + i: pat[i] for i in range(5)}:
            fail(f'R39 {nm}: pattern/window differs')
    for fn in ('r43_inner_certs_k1_7.json', 'r43_inner_certs_k1_6.json'):
        c = json.load(open(os.path.join(HERE, fn)))['cases']['D5']
        if [int(x) for x in c['W']] != [1, 2, 3, 4, 5] or {int(k): v for k, v in c['pat'].items()} != \
                {2: '+', 3: '+', 4: '+'} or any(int(v) != 1 for v in c['eps'].values()) or c['coord'] or \
                sorted(map(tuple, c['inner'])) != [(1, 2), (2, 3), (3, 4), (4, 5)]:
            fail(f'{fn} D5: stored structure differs')
    k16 = json.load(open(os.path.join(HERE, 'r43_inner_certs_k1_6.json')))
    for nm, (par, pat) in R39_INTERIOR.items():
        c = k16['cases'][nm]
        ys = 25 if par == 'odd' else 26
        W = [int(x) for x in c['W']]
        if W != list(range(ys - 2, ys + 4)) or {int(k): v for k, v in c['pat'].items()} != \
                {ys - 2 + i: pat[i] for i in range(5)} or c['coord'] or \
                any(int(c['eps'][str(x)]) != (1 if x % 2 == 1 else -1) for x in W):
            fail(f'k1_6 {nm}: pattern/window differs')
    print('   stored case patterns / window structures match the coverage rules', flush=True)
    for m in range(4, 11):
        r = coverage_I(m)
        if isinstance(r, str):
            fail(f'coverage I m={m}: {r}')
        else:
            print(f'   case I (R39) m={m}: all 2^{2 * m - 1} sign vectors covered by {len(r)} cases', flush=True)
    for m in range(4, 11):
        r = coverage_IIa(m)
        if isinstance(r, str):
            fail(f'coverage IIa m={m}: {r}')
        else:
            print(f'   II-anchor m={m}: all 2^{2 * m} sign vectors covered: {r}', flush=True)
    for n in (7, 9, 11, 13, 15, 17, 19):
        r = coverage_IIi(n)
        if isinstance(r, str):
            fail(f'coverage IIi n={n}: {r}')
        else:
            print(f'   II-inner n={n}: all 2^{n} sign vectors covered: {r}', flush=True)
    # small: the region lists stored in the certificate files must equal the first-change regions
    for kind, m in [('I', 1), ('I', 2), ('I', 3), ('IIa', 1), ('IIa', 2), ('IIa', 3)]:
        d = json.load(open(os.path.join(HERE, f'r43_small_{kind}_m{m}_certs.json')))
        npos = 2 * m if kind == 'I' else 2 * m + 1
        r = coverage_firstchange(npos)
        if isinstance(r, str):
            fail(f'small {kind} m={m}: {r}')
        stored = [{int(k): v for k, v in c['pat'].items()} for c in d['regions'].values()]
        regs = []
        for ys in range(1, npos + 1):
            pat = {y: '+' for y in range(2, ys + 1)}
            if ys + 1 <= npos:
                pat[ys + 1] = '-'
            if ys + 2 <= npos:
                for s_ in '+-':
                    p = dict(pat); p[ys + 2] = s_; regs.append(p)
            else:
                regs.append(pat)
        if sorted(map(lambda p: sorted(p.items()), stored)) != sorted(map(lambda p: sorted(p.items()), regs)):
            fail(f'small {kind} m={m}: stored regions differ from first-change regions')
        else:
            print(f'   small {kind} m={m}: {len(regs)} first-change regions, partition of all sign vectors', flush=True)
    for m in (1, 2):
        d = json.load(open(os.path.join(HERE, f'r43_small_IIi_m{m}_certs.json')))
        n = 2 * m + 1
        stored = [tuple(c['pat'][str(x)] for x in range(1, n + 1)) for c in d['regions'].values()]
        for c in itertools.product('+-', repeat=n):
            orbit = set()
            for flip in (False, True):
                c2 = [('-' if q == '+' else '+') if flip else q for q in c]
                for rev in (False, True):
                    c3 = c2[::-1] if rev else c2
                    for r in range(n):
                        orbit.add(tuple(c3[r:] + c3[:r]))
            if not any(s in orbit for s in stored):
                fail(f'IIi m={m}: sign vector {c} not covered')
        print(f'   small IIi m={m}: {len(stored)} classes cover all 2^{n} sign vectors (dihedral + flip)', flush=True)


# =====================================================================================================================
# PART C: end to end on explicit graphs
# =====================================================================================================================
def full_check(args):
    """args: (tag, nV, edges, A0, A1, wmap, case, leaf, K1str).  wmap: local label -> vertex.  Builds the full
    functional for the actual graph, interpolates the multipliers at kappa = 1/(N-2), checks the identity."""
    tag, nV, edges, A0, A1, wmap, case, leaf, K1str = args
    msgs = []
    N = len(edges)
    kap = sp.Rational(1, N - 2)
    K1 = rat(K1str)
    if kap > K1:
        return tag, [f'kappa {kap} > KAPPA1 {K1}'], None
    Lc = sp.Rational((2 * N - 3) ** 2, 4 * (N - 2))
    dsym = {}
    for u, v in itertools.combinations(range(nV), 2):
        dsym[frozenset((u, v))] = sp.Integer(1) if {u, v} == {A0, A1} else sp.Symbol(f'd_{u}_{v}')

    def d(u, v):
        return dsym[frozenset((u, v))]
    Eset = set(frozenset(e) for e in edges)
    if frozenset((A0, A1)) not in Eset:
        msgs.append('frame is not an edge')
    mix = parse_mixture(leaf['spec'])
    Phi = 0
    for t, ell, M0 in mix:
        S = sum(ell.values()); M1 = S - 1 - M0
        lam = [sp.Integer(0)] * nV
        lam[A0] = sp.Rational(N - 2) - M0
        lam[A1] = sp.Rational(N - 2) - M1
        for x, v in ell.items():
            lam[wmap[x]] += v
        lam = [q / (2 * N - 3) for q in lam]
        if any(q < 0 for q in lam) or sum(lam) != 1:
            msgs.append('lambda not in Delta(V)')
        Phi += t * sum(4 * Lc * lam[u] * lam[v] * d(u, v) for u, v in itertools.combinations(range(nV), 2))
    Phi -= sum(d(*tuple(e)) for e in Eset)
    # local / far edges
    inv = {v: x for x, v in wmap.items()}
    local = {frozenset((A0, A1))}
    for e in case['inner']:
        x, y = tuple(e)
        local.add(frozenset((wmap[x], wmap[y])))
    for x, k in case['coord']:
        local.add(frozenset((wmap[x], A0 if k == 0 else A1)))
    for e in local:
        if e not in Eset:
            msgs.append(f'local edge {sorted(e)} is not an edge of G')
    # every edge among window+frame vertices that is an edge of G must be local (else F would be wrong)
    S_v = set(wmap.values()) | {A0, A1}
    for e in Eset:
        if e <= S_v and e not in local:
            # allowed: declared far (bounded by 1) -- that is what Lemma 2.1 permits
            pass
    far = [e for e in Eset if e not in local]
    # interpolated multipliers
    certs = leaf['certs']
    c0 = {json.dumps(nm): rat(v) for nm, v in certs['0']['cert']['cols']}
    c1 = {json.dumps(nm): rat(v) for nm, v in certs[str(K1)]['cert']['cols']}
    tt = kap / K1
    allk = set(c0) | set(c1)
    tot = 0
    for key in allk:
        nm = json.loads(key)
        if nm[0] == 'theta':
            continue
        mu = (1 - tt) * c0.get(key, 0) + tt * c1.get(key, 0)
        # slack in actual distance symbols
        kind = nm[0]
        if kind in ('U', 'L'):
            x, y, b = wmap[int(nm[1])], wmap[int(nm[2])], nm[3]
            rx, sx, ry, sy, D = d(x, A0), d(x, A1), d(y, A0), d(y, A1), d(x, y)
            if b == 'U0': sl = rx + ry - D
            elif b == 'U1': sl = sx + sy - D
            elif b == 'UP': sl = rx * sy + sx * ry - D * d(A0, A1)
            elif b == 'L0+': sl = D - rx + ry
            elif b == 'L0-': sl = D + rx - ry
            elif b == 'L1+': sl = D - sx + sy
            elif b == 'L1-': sl = D + sx - sy
            elif b == 'LP+': sl = D * d(A0, A1) - rx * sy + sx * ry
            elif b == 'LP-': sl = D * d(A0, A1) + rx * sy - sx * ry
            else: raise ValueError(b)
        elif kind == 'T':
            x, y, z = wmap[int(nm[1])], wmap[int(nm[2])], wmap[int(nm[3])]
            sl = d(x, z) + d(z, y) - d(x, y)
        elif kind == 'ME':
            x, y = wmap[int(nm[1])], wmap[int(nm[2])]
            if frozenset((x, y)) not in Eset:
                msgs.append('ME on a non-edge')
            sl = 1 - d(x, y)
        elif kind == 'G':
            x = wmap[int(nm[1][3:])]
            a = A1 if nm[1].startswith('1-s') else A0
            if frozenset((x, a)) not in Eset:
                msgs.append('coordinate inequality on a non-edge')
            sl = 1 - d(x, a)
        else:
            raise ValueError(nm)
        tot += mu * sl
    farsum = sum(1 - d(*tuple(e)) for e in far)
    R = sp.expand(Phi - tot - farsum)
    # R must be sum c_xy d_xy (window pairs) + P(window coordinates)
    win = sorted(set(wmap.values()))
    P = R
    for x, y in itertools.combinations(win, 2):
        Ds = d(x, y)
        c = R.coeff(Ds)
        if c.free_symbols:
            msgs.append(f'nonconstant coefficient of {Ds}')
            continue
        if c < 0:
            msgs.append(f'negative coefficient {c} of {Ds}')
        P = P - c * Ds
    P = sp.expand(P)
    allowed = set()
    for x in win:
        allowed |= {d(x, A0), d(x, A1)}
    extra = P.free_symbols - allowed
    if extra:
        msgs.append(f'P contains other symbols: {sorted(map(str, extra))[:6]}')
        return tag, msgs, None
    # to (sigma, delta) of the window points, in local-label order of the leaf box
    sgs = {x: sp.Symbol(f'S{x}') for x in win}
    dls = {x: sp.Symbol(f'T{x}') for x in win}
    sub = {}
    for x in win:
        sub[d(x, A0)] = (sgs[x] + dls[x]) / 2
        sub[d(x, A1)] = (sgs[x] - dls[x]) / 2
    P2 = sp.expand(P.subs(sub, simultaneous=True))
    order = list(case['W'])
    raw = [(Fraction(a), Fraction(b)) for a, b in leaf['box']]
    gens, box = [], []
    for i, xl in enumerate(order):
        v = wmap[xl]
        gens += [sgs[v], dls[v]]
        box += [raw[2 * i], raw[2 * i + 1]]
    pol = sp.Poly(P2, *gens)
    items = []
    for mon, cf in pol.terms():
        if any(e > 1 for e in mon):
            msgs.append('P not multilinear'); return tag, msgs, None
        items.append(([i for i, e in enumerate(mon) if e == 1], Fraction(int(cf.p), int(cf.q))))
    mn = min_over_vertices(items, box)
    if mn < 0:
        msgs.append(f'negative vertex value {mn}')
    return tag, msgs, str(mn)


def cycle_graph(n):
    return [(i, (i + 1) % n) for i in range(n)]


def jobs_partC():
    """explicit graphs and window placements"""
    jobs = []
    r39 = json.load(open(os.path.join(HERE, 'r39_certs.json')))
    c2 = json.load(open(os.path.join(HERE, 'r43_caseII_certs_k1_8.json')))
    d5 = json.load(open(os.path.join(HERE, 'r43_inner_certs_k1_7.json')))
    cases = {c['name'] + '@' + c['file']: c for c in load_local_cases()}

    def lc(name, fn):
        return cases[name + '@' + fn]
    # ---------- Case I with R39 certificates: C_{2m+1} + trees, frame 01 (A0 = 0, A1 = 1)
    MV = r39['MV']; TM = 2 * MV
    for m in (4, 5, 7, 11):
        n = 2 * m + 1
        for trees in ('pend@a', 'pend@0', 'pend@1', 'P2@a', '2pend@a', 'pend@a,b', 'P3@a'):
            for name in r39['cases']:
                c = lc(name, 'r39_certs.json')
                W = c['W']
                # placement: canonical label -> actual vertex
                if name in ('A', 'C', 'A2', 'C2'):
                    ystar = 25 if name in ('A', 'C') else 26
                    placements = []
                    for ynew in range(4, 2 * m - 2):
                        if (ynew - ystar) % 2 == 0:
                            placements.append({x: x - ystar + ynew for x in W})
                    placements = [placements[0], placements[-1]]
                elif name.startswith('L'):
                    placements = [{x: (x if x != TM else 2 * m) for x in W}]
                else:
                    placements = [{x: (2 if x == 2 else x - TM + 2 * m) for x in W}]
                for pl in placements:
                    wv = sorted(pl.values())
                    edges = cycle_graph(n)
                    nV = n
                    a = wv[len(wv) // 2]        # attach in the middle of the window
                    if trees == 'pend@a':
                        edges = edges + [(a, nV)]; nV += 1
                    elif trees == 'pend@0':
                        edges = edges + [(0, nV)]; nV += 1
                    elif trees == 'pend@1':
                        edges = edges + [(1, nV)]; nV += 1
                    elif trees == 'P2@a':
                        edges = edges + [(a, nV), (nV, nV + 1)]; nV += 2
                    elif trees == '2pend@a':
                        edges = edges + [(a, nV), (a, nV + 1)]; nV += 2
                    elif trees == 'pend@a,b':
                        b = (max(wv) + 2) % n
                        edges = edges + [(a, nV), (b, nV + 1)]; nV += 2
                    elif trees == 'P3@a':
                        edges = edges + [(a, nV), (nV, nV + 1), (nV + 1, nV + 2)]; nV += 3
                    # the canonical local structure must match the placement in the actual cycle
                    jobs.append((f'I m={m} {trees} {name} W={wv}', nV, edges, 0, 1, pl, c, c['leaves'][0],
                                 r39['KAPPA1']))
    # ---------- Case II-anchor: cycle a=0 (A1), tree vertex v (A0) attached at 0; positions x -> vertex x-1
    for m in (4, 5, 6, 9):
        n = 2 * m + 1
        T = 2 * m + 1
        for trees in ('pend', 'P2', 'pend+pend@far', '2pend'):
            base = cycle_graph(n)
            nV = n
            v = nV; nV += 1
            edges = base + [(0, v)]
            if trees == 'P2':
                edges = edges + [(v, nV)]; nV += 1
            elif trees == 'pend+pend@far':
                edges = edges + [(m, nV)]; nV += 1
            elif trees == '2pend':
                edges = edges + [(0, nV)]; nV += 1
            # position x (1..2m+2) -> vertex (x-1) mod n
            pos = lambda x: (x - 1) % n
            for name in LEFT:
                c = lc(name, 'r43_caseII_certs_k1_8.json')
                pl = {x: pos(x if x != c['W'][-1] else T) for x in c['W']}
                jobs.append((f'IIa m={m} {trees} {name}', nV, edges, v, 0, pl, c, c['leaves'][0], c2['KAPPA1']))
                # reflected placement: position x -> vertex (2m+3-x)-1
                plr = {x: (2 * m + 3 - (x if x != c['W'][-1] else T) - 1) % n for x in c['W']}
                jobs.append((f'IIa m={m} {trees} {name} reflected', nV, edges, v, 0, plr, c, c['leaves'][0],
                             c2['KAPPA1']))
            for name in ('A', 'C', 'A2', 'C2'):
                c = lc(name, 'r39_certs.json')
                ystar = 25 if name in ('A', 'C') else 26
                for ynew in range(4, m + 2):
                    if (ynew - ystar) % 2:
                        continue
                    pl = {x: pos(x - ystar + ynew) for x in c['W']}
                    jobs.append((f'IIa m={m} {trees} {name} y*={ynew}', nV, edges, v, 0, pl, c, c['leaves'][0],
                                 r39['KAPPA1']))
    # ---------- Case II-inner: tree a=0 - t - u - v (frame u, v), or a - u - v; window anywhere on the cycle
    for m in (3, 4, 5):
        n = 2 * m + 1
        for depth in (2, 3):
            edges = cycle_graph(n)
            chain = [0] + list(range(n, n + depth))
            edges = edges + [(chain[i], chain[i + 1]) for i in range(depth)]
            nV = n + depth
            u, vv = chain[-2], chain[-1]
            for (A0, A1) in ((u, vv), (vv, u)):
                for name in ('A', 'C', 'A2', 'C2'):
                    c = lc(name, 'r39_certs.json')
                    for shift in (0, 3):
                        pl = {x: (x - c['W'][0] + shift) % n for x in c['W']}          # 6 consecutive points
                        jobs.append((f'IIi m={m} depth={depth} frame={A0},{A1} {name} shift={shift}', nV, edges,
                                     A0, A1, pl, c, c['leaves'][0], r39['KAPPA1']))
                c = lc('D5', 'r43_inner_certs_k1_7.json')
                for shift in (0, n - 2):
                    pl = {x: (x - 1 + shift) % n for x in c['W']}
                    jobs.append((f'IIi m={m} depth={depth} frame={A0},{A1} D5 shift={shift}', nV, edges, A0, A1, pl,
                                 c, c['leaves'][0], d5['KAPPA1']))
    # ---------- small cycles with trees: case I and IIa full windows, IIi closed windows
    for kind, m, K in (('I', 3, '1/6'), ('IIa', 3, '1/6'), ('I', 2, '1/4'), ('IIa', 2, '1/4'), ('IIi', 2, '1/5'),
                       ('I', 1, '1/2'), ('IIa', 1, '1/2'), ('IIi', 1, '1/3')):
        fn = f'r43_small_{kind}_m{m}_certs.json'
        dd = json.load(open(os.path.join(HERE, fn)))
        n = 2 * m + 1
        for trees in ('pend', 'P2', '2pend', 'pend+pend'):
            for rname, rc in dd['regions'].items():
                c = lc(rname, fn)
                for li, leaf in enumerate(rc['leaves']):
                    edges = cycle_graph(n)
                    nV = n
                    if kind == 'I':          # frame 01, trees attached at 3 (or at 0) ; window label x -> vertex x
                        att = 2 if n == 3 else 3
                        edges = edges + [(att, nV)]; nV += 1
                        if trees == 'P2': edges += [(nV - 1, nV)]; nV += 1
                        if trees == '2pend': edges += [(att, nV)]; nV += 1
                        if trees == 'pend+pend': edges += [(0, nV)]; nV += 1
                        pl = {x: x % n for x in c['W']}
                        A0, A1 = 0, 1
                    elif kind == 'IIa':      # a = 0 = A1, v = A0 pendant at 0; position x -> vertex x-1
                        v = nV; edges = edges + [(0, v)]; nV += 1
                        if trees == 'P2': edges += [(v, nV)]; nV += 1
                        if trees == '2pend': edges += [(0, nV)]; nV += 1
                        if trees == 'pend+pend': edges += [(1, nV)]; nV += 1
                        pl = {x: (x - 1) % n for x in c['W']}
                        A0, A1 = v, 0
                    else:                     # IIi: chain 0 - t - u - v with frame (u, v) (depth >= 2)
                        t_ = nV; u_ = nV + 1; v_ = nV + 2
                        edges = edges + [(0, t_), (t_, u_), (u_, v_)]; nV += 3
                        if trees == 'P2':
                            edges = [e for e in edges if e != (0, t_)] + [(0, u_)]     # a - u - v
                            edges = [e for e in edges if e != (t_, u_)] + [(1, t_)]    # pendant t at 1
                        if trees == '2pend': edges += [(0, nV)]; nV += 1
                        if trees == 'pend+pend': edges += [(2 % n, nV)]; nV += 1
                        pl = {x: (x - 1) % n for x in c['W']}
                        A0, A1 = u_, v_
                    jobs.append((f'small {kind} m={m} {trees} {rname} leaf{li}', nV, edges, A0, A1, pl, c, leaf, K))
    # ---------- disconnected C5 + K2 (N = 6, kappa = 1/4) and C7 + K2 (N = 8, kappa = 1/6), frame = the K2
    dd = json.load(open(os.path.join(HERE, 'r43_small_IIi_m2_disc_certs.json')))
    for rname, rc in dd['regions'].items():
        c = lc(rname, 'r43_small_IIi_m2_disc_certs.json')
        for li, leaf in enumerate(rc['leaves']):
            jobs.append((f'disc C5+K2 {rname} leaf{li}', 7, cycle_graph(5) + [(5, 6)], 5, 6,
                         {x: x - 1 for x in c['W']}, c, leaf, dd['KAPPA1']))
    d6 = json.load(open(os.path.join(HERE, 'r43_inner_certs_k1_6.json')))
    for name in ('D5', 'A', 'C', 'A2', 'C2'):
        c = lc(name, 'r43_inner_certs_k1_6.json')
        for li, leaf in enumerate(c['leaves']):
            for shift in (0, 4):
                pl = {x: (x - c['W'][0] + shift) % 7 for x in c['W']}
                for fr_ in ((7, 8), (8, 7)):
                    jobs.append((f'disc C7+K2 {name} leaf{li} shift{shift} frame{fr_}', 9, cycle_graph(7) + [(7, 8)],
                                 fr_[0], fr_[1], pl, c, leaf, d6['KAPPA1']))
    # ---------- general (non-unicyclic) graphs, R43 §6: extra edges (chords of other cycles, bipartite blocks) are far
    # C9 + bridge 0-9 + C4 on 9..12: II-anchor with frame (A0, A1) = (9, 0), II-inner with frames (9,10) / (10,11)
    n = 9
    edges = cycle_graph(9) + [(0, 9), (9, 10), (10, 11), (11, 12), (12, 9)]
    nV = 13
    T = 9
    for name in LEFT:
        c = lc(name, 'r43_caseII_certs_k1_8.json')
        pl = {x: (((x if x != c['W'][-1] else T) - 1) % n) for x in c['W']}
        jobs.append((f'general C9+bridge+C4 IIa {name}', nV, edges, 9, 0, pl, c, c['leaves'][0], c2['KAPPA1']))
    for name in ('A', 'C', 'A2', 'C2'):
        c = lc(name, 'r39_certs.json'); ystar = 25 if name in ('A', 'C') else 26
        for ynew in (4, 5):
            if (ynew - ystar) % 2:
                continue
            pl = {x: (x - ystar + ynew - 1) % n for x in c['W']}
            jobs.append((f'general C9+bridge+C4 IIa-int {name}', nV, edges, 9, 0, pl, c, c['leaves'][0], r39['KAPPA1']))
        for fr_ in ((9, 10), (10, 11), (11, 10)):
            pl = {x: (x - c['W'][0] + 2) % n for x in c['W']}
            jobs.append((f'general C9+bridge+C4 IIi-int {name} frame {fr_}', nV, edges, fr_[0], fr_[1], pl, c,
                         c['leaves'][0], r39['KAPPA1']))
    c = lc('D5', 'r43_inner_certs_k1_7.json')
    for fr_ in ((9, 10), (10, 11)):
        pl = {x: (x + 4) % n for x in c['W']}
        jobs.append((f'general C9+bridge+C4 IIi D5 frame {fr_}', nV, edges, fr_[0], fr_[1], pl, c, c['leaves'][0],
                     d5['KAPPA1']))
    # C5 + 4-cycle glued at the edge 01 (path 0-5-6-1): case I on the 7-cycle 0,5,6,1,2,3,4 (01 is a chord of it)
    edges = cycle_graph(5) + [(0, 5), (5, 6), (6, 1)]
    order7 = [0, 5, 6, 1, 2, 3, 4]
    dd = json.load(open(os.path.join(HERE, 'r43_small_I_m3_certs.json')))
    for rname, rc in dd['regions'].items():
        c = lc(rname, 'r43_small_I_m3_certs.json')
        for rot in (0, 2):
            o = order7[rot:] + order7[:rot]          # A0 = o[0], A1 = o[1], label x -> o[x]
            pl = {x: o[x] for x in c['W']}
            jobs.append((f'general C5+C4 I(7-cycle) {rname} rot{rot}', 7, edges, o[0], o[1], pl, c, rc['leaves'][0],
                         dd['KAPPA1']))
    # K4: case I on the triangle 0,1,2 (vertex 3 adjacent to all three: far edges)
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    dd = json.load(open(os.path.join(HERE, 'r43_small_I_m1_certs.json')))
    for rname, rc in dd['regions'].items():
        c = lc(rname, 'r43_small_I_m1_certs.json')
        jobs.append((f'general K4 I(triangle) {rname}', 4, edges, 0, 1, {2: 2}, c, rc['leaves'][0], dd['KAPPA1']))
    # Petersen: case I on the outer 5-cycle
    edges = cycle_graph(5) + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    dd = json.load(open(os.path.join(HERE, 'r43_small_I_m2_certs.json')))
    for rname, rc in dd['regions'].items():
        c = lc(rname, 'r43_small_I_m2_certs.json')
        for li, leaf in enumerate(rc['leaves']):
            jobs.append((f'general Petersen I(C5) {rname} leaf{li}', 10, edges, 0, 1, {x: x for x in c['W']}, c, leaf,
                         dd['KAPPA1']))
    return jobs


def partC(pool):
    print('PART C: end to end on explicit graphs (full functional, exact)', flush=True)
    jobs = jobs_partC()
    t0 = time.time()
    worst = None
    nfail = 0
    for tag, msgs, mn in pool.imap_unordered(full_check, jobs, chunksize=2):
        for m_ in msgs:
            fail(f'{tag}: {m_}'); nfail += 1
        if mn is not None:
            v = Fraction(mn)
            if worst is None or v < worst[0]:
                worst = (v, tag)
    print(f'PART C: {len(jobs)} placements checked in {time.time() - t0:.1f}s; minimum vertex value '
          f'{worst[0] if worst else None} ({worst[1] if worst else ""})', flush=True)



# =====================================================================================================================
# PART M: mutation tests (the verifier must REJECT perturbed certificates)
# =====================================================================================================================
def partM(pool):
    import copy
    print('PART M: mutation tests', flush=True)
    cases = load_local_cases()
    pick = [('r39_certs.json', 'A'), ('r39_certs.json', 'L2b'), ('r43_caseII_certs_k1_8.json', 'L3a'),
            ('r43_caseII_certs_k1_8.json', 'L1b'), ('r43_inner_certs_k1_7.json', 'D5'),
            ('r43_small_I_m3_certs.json', 'y4a'), ('r43_small_IIa_m3_certs.json', 'y6'),
            ('r43_small_IIi_m2_certs.json', 's++-+-'), ('r43_small_IIa_m1_certs.json', 'y2')]
    jobs, labels = [], []
    for fn, nm in pick:
        c = [x for x in cases if x['file'] == fn and x['name'] == nm][0]
        lf = c['leaves'][0]
        kk = [k for k in lf['certs'] if k != '0'][0]
        cols = lf['certs'][kk]['cert']['cols']
        # (a) scale the largest non-theta multiplier by 1 + 1/1000
        j = max((i for i, (n_, v) in enumerate(cols) if n_[0] != 'theta'), key=lambda i: rat(cols[i][1]))
        m1 = copy.deepcopy(lf); m1['certs'][kk]['cert']['cols'][j][1] = str(rat(cols[j][1]) * sp.Rational(1001, 1000))
        jobs.append((c, 0, m1)); labels.append(f'{fn} {nm}: multiplier x 1.001')
        # (b) perturb theta of the first mixture component (renormalized)
        m2 = copy.deepcopy(lf)
        mixl = m2['spec'][1]
        if len(mixl) >= 2:
            t0_, t1_ = rat(mixl[0][0]), rat(mixl[1][0])
            dlt = min(t0_, t1_) / 100
            mixl[0][0] = str(t0_ + dlt); mixl[1][0] = str(t1_ - dlt)
            jobs.append((c, 0, m2)); labels.append(f'{fn} {nm}: theta shifted')
        # (c) raise one window weight by 1/2 in the first component
        m3 = copy.deepcopy(lf)
        ell = m3['spec'][1][0][1][0]
        x0 = sorted(ell.keys())[0]
        ell[x0] = str(rat(ell[x0]) + sp.Rational(1, 2))
        jobs.append((c, 0, m3)); labels.append(f'{fn} {nm}: weight +1/2')
        # (d) drop the last hypothesis column
        m4 = copy.deepcopy(lf)
        cc = m4['certs'][kk]['cert']['cols']
        jj = [i for i, (n_, v) in enumerate(cc) if n_[0] != 'theta'][-1]
        del cc[jj]
        jobs.append((c, 0, m4)); labels.append(f'{fn} {nm}: one multiplier dropped')
    rejected = 0
    for lab, (fn, name, li, msgs, res) in zip(labels, pool.imap(check_leaf, jobs)):
        ok = len(msgs) > 0
        rejected += ok
        print(f"   {'rejected' if ok else 'NOT REJECTED'}: {lab}" + (f"  ({msgs[0][:70]})" if ok else ''), flush=True)
        if not ok:
            fail('mutation not detected: ' + lab)
    # PART C mutation: swap the frame of an II-anchor placement (coordinate edges then point to the wrong anchor)
    js = [j for j in jobs_partC() if j[0].startswith('IIa m=4 pend L2a') and 'reflected' not in j[0]][:1]
    for j in js:
        tag, nV, edges, A0, A1, wmap, case, leaf, K1 = j
        r = full_check((tag + ' [anchors swapped]', nV, edges, A1, A0, wmap, case, leaf, K1))
        print(f"   {'rejected' if r[1] else 'NOT REJECTED'}: {r[0]}" + (f"  ({r[1][0][:70]})" if r[1] else ''), flush=True)
        if not r[1]:
            fail('mutation not detected: anchor swap')
    print(f'PART M: {rejected}/{len(jobs)} leaf mutations rejected', flush=True)

if __name__ == '__main__':
    parts = sys.argv[1:] or ['A', 'B', 'C']
    with Pool(int(os.environ.get('R43_WORKERS', '6'))) as pool:
        if 'A' in parts:
            partA(pool)
        if 'B' in parts:
            partB()
        if 'C' in parts:
            partC(pool)
        if 'M' in parts:
            partM(pool)
    print('=' * 80)
    print('ALL CHECKS PASSED' if not FAILS else f'{len(FAILS)} FAILURES')
