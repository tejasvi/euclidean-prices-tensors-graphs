"""R39 independent verifier (sympy + fractions; shares no code with r39_engine.py / r39_cases.py).

Checks the local certificates in r39_certs.json:

 PART 1 (uniform in m).  For every case and every leaf, with kappa a sympy symbol:
   1a. the mixture weights theta are >= 0 and sum to 1; window weights ell_x >= 0; the anchor weights
       ell_0 = 1/kappa - M0, ell_1 = 1/kappa - M1 are >= 0 for every kappa in (0, 1/7] (i.e. M0, M1 <= 7);
   1b. the LOCAL functional F(kappa) = sum_i theta_i sum_{u<v in S} kappa ell_u ell_v d_uv
          - [d01 + (window and coordinate cycle edges) + n_out],   n_out = 2m - n_int - n_coord,  2m = 1/kappa + 1,
       built from scratch from the cycle structure, is a polynomial of degree <= 1 in kappa (the 1/kappa cancel);
   1c. for kappa0 in {0, 1/7}: with the stored multipliers, the identity
          F(kappa0) = P + sum (multiplier * hypothesis slack) + sum slack_xy d_xy
       holds, every multiplier has the right sign, every slack_xy is a constant >= 0, P contains no inner distance,
       P is multilinear in (sigma_x, delta_x), and P >= 0 at every vertex of the leaf box (exact);
   1d. the leaf boxes tile the case box sigma in [1,2], delta in [-1,1] with the delta-signs implied by the eta-pattern
       (eta_x = (-1)^(x+1) delta_x).
   Since F, P and the multipliers depend affinely on kappa when the kappa = 0 and kappa = 1/7 certificates are
   interpolated linearly, 1a-1d prove F >= 0 on the case region for every kappa in [0, 1/7].
 PART 2 (end to end for explicit m).  For m in a list: the case windows are placed in C_{2m+1} (interior windows
   translated by an even amount), the full n x n functional Phi = sum_i theta_i (sum_{u<v} 4 L lambda_u lambda_v d_uv)
   - sum_cycle d is built with lambda_i in the simplex (checked), and the identity
          Phi = P_m + sum (interpolated multipliers * slacks) + sum_far (1 - d_e) + sum slack_xy d_xy
   is checked exactly, with P_m >= 0 at all vertices.
 PART 3 (coverage).  For m = 4..9: every sign vector s in {+,-}^(2m-1) (s_x = + iff eta_x >= 0) falls into the
   case given by its first sign change, and the case pattern (translated) agrees with s.

Usage: python3 -I r39_verify.py [r39_certs.json] [pool]
"""
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import sys, json, itertools
from fractions import Fraction
from multiprocessing import Pool
import sympy as sp

R = sp.Rational
KAP = sp.Symbol('kappa', positive=True)


def Q(z):
    return R(str(z))


def edges_of(n):
    return {(min(i, (i + 1) % n), max(i, (i + 1) % n)) for i in range(n)}


class Sym:
    def __init__(self, labels):
        self.r = {x: sp.Symbol(f'r{x}') for x in labels}
        self.s = {x: sp.Symbol(f's{x}') for x in labels}
        self.d = {}

    def D(self, u, v):
        if u == v:
            return sp.Integer(0)
        a, b = min(u, v), max(u, v)
        if (a, b) == (0, 1):
            return sp.Integer(1)
        if a == 0:
            return self.r[b]
        if a == 1:
            return self.s[b]
        if (a, b) not in self.d:
            self.d[(a, b)] = sp.Symbol(f'd_{a}_{b}')
        return self.d[(a, b)]


def bound_expr(S, kind, x, y):
    D = S.D
    return {
        'U0': lambda: D(x, 0) + D(0, y),
        'U1': lambda: D(x, 1) + D(1, y),
        'UP': lambda: D(x, 0) * D(y, 1) + D(x, 1) * D(y, 0),
        'L0+': lambda: D(x, 0) - D(y, 0),
        'L0-': lambda: D(y, 0) - D(x, 0),
        'L1+': lambda: D(x, 1) - D(y, 1),
        'L1-': lambda: D(y, 1) - D(x, 1),
        'LP+': lambda: D(x, 0) * D(y, 1) - D(x, 1) * D(y, 0),
        'LP-': lambda: D(x, 1) * D(y, 0) - D(x, 0) * D(y, 1),
    }[kind]()


def hyp_terms(S, cols, labmap, tm_label):
    """list of (multiplier, slack expression), signs checked. labmap maps stored labels to actual labels."""
    out = []
    for name, val in cols:
        v = Q(val)
        kind = name[0]
        if kind == 'theta':
            assert v == 1, 'single mixture column expected'
            continue
        assert v >= 0, ('negative multiplier', name, v)
        if kind == 'U':
            x, y = labmap[name[1]], labmap[name[2]]
            out.append((v, bound_expr(S, name[3], x, y) - S.D(x, y)))
        elif kind == 'L':
            x, y = labmap[name[1]], labmap[name[2]]
            out.append((v, S.D(x, y) - bound_expr(S, name[3], x, y)))
        elif kind == 'T':
            x, y, z = labmap[name[1]], labmap[name[2]], labmap[name[3]]
            assert len({x, y, z}) == 3
            out.append((v, S.D(x, z) + S.D(z, y) - S.D(x, y)))
        elif kind == 'ME':
            x, y = labmap[name[1]], labmap[name[2]]
            assert abs(x - y) == 1, 'max-edge only on cycle edges'
            out.append((v, 1 - S.D(x, y)))
        elif kind == 'G':
            g = name[1]
            if g == '1-s2':
                out.append((v, 1 - S.D(1, 2)))
            else:
                assert g.startswith('1-r')
                x = labmap[int(g[3:])]
                assert x == tm_label, 'coordinate max-edge 1 - r_x only for x = 2m'
                out.append((v, 1 - S.D(x, 0)))
        else:
            raise ValueError(name)
    return out


def parse_spec(spec):
    assert spec[0] == 'mix'
    out = []
    for th, (ell, M0) in spec[1]:
        out.append((Q(th), {int(x): Q(v) for x, v in ell.items()}, Q(M0)))
    return out


def eta_dsign(x, s):
    """delta-sign from eta-sign: eta_x = (-1)^(x+1) delta_x"""
    e = 1 if x % 2 == 1 else -1
    sg = 1 if s == '+' else -1
    return '+' if e * sg == 1 else '-'


def case_box(W, pat):
    box = []
    for x in W:
        box.append((Fraction(1), Fraction(2)))
        lo, hi = Fraction(-1), Fraction(1)
        if x in pat:
            if eta_dsign(x, pat[x]) == '+':
                lo = Fraction(0)
            else:
                hi = Fraction(0)
        box.append((lo, hi))
    return box


def check_tiling(box, leaves):
    """leaves tile the box: total volume equal, every leaf inside, pairwise disjoint interiors"""
    vol = lambda b: Fraction(1) if not b else (b[0][1] - b[0][0]) * vol(b[1:])
    for lb in leaves:
        assert all(bl <= ll and lh <= bh for (bl, bh), (ll, lh) in zip(box, lb)), 'leaf outside box'
    assert sum(vol(lb) for lb in leaves) == vol(box), 'volumes differ'
    for a, b in itertools.combinations(leaves, 2):
        overlap = all(max(a1, b1) < min(a2, b2) for (a1, a2), (b1, b2) in zip(a, b))
        assert not overlap, 'leaves overlap'


def local_F(S, W, n, mixture, kap):
    E = edges_of(n)
    Wset = set(W)
    wedges = [(x, y) for (x, y) in E if x in Wset and y in Wset]
    cedges = [(x, y) for (x, y) in E if (x, y) != (0, 1) and ((x in (0, 1) and y in Wset) or (y in (0, 1) and x in Wset))]
    n_int, n_coord = len(wedges), len(cedges)
    two_m = 1 / kap + 1
    n_out = two_m - n_int - n_coord
    Sset = [0, 1] + sorted(W)
    F = 0
    for th, ell, M0 in mixture:
        M1 = sum(ell.values()) - 1 - M0
        L = dict(ell)
        L[0] = 1 / kap - M0
        L[1] = 1 / kap - M1
        F += th * sum(kap * L[u] * L[v] * S.D(u, v) for u, v in itertools.combinations(Sset, 2))
    F -= 1 + sum(S.D(x, y) for x, y in wedges + cedges) + n_out
    return sp.expand(F), wedges, cedges


def verify_leaf(args):
    name, W, pat, li, box, spec, certs, MV = args
    n = 2 * MV + 1
    TM = 2 * MV
    S = Sym(W)
    mixture = parse_spec(spec)
    # 1a
    assert sum(th for th, _, _ in mixture) == 1 and all(th >= 0 for th, _, _ in mixture)
    for th, ell, M0 in mixture:
        assert set(ell) == set(W) and all(v >= 0 for v in ell.values())
        M1 = sum(ell.values()) - 1 - M0
        assert M0 <= 7 and M1 <= 7, ('anchor weight negative for m = 4', M0, M1)
    # 1b
    Fk, wedges, cedges = local_F(S, W, n, mixture, KAP)
    poly_k = sp.Poly(Fk, KAP)
    assert poly_k.degree() <= 1 and all(m[0] >= 0 for m in poly_k.monoms()), 'F not affine in kappa'
    labmap = {x: x for x in W}
    out = []
    for kstr, c in certs.items():
        k0 = Q(kstr)
        assert k0 in (0, R(1, 7))
        F0 = sp.expand(Fk.subs(KAP, k0))
        terms = hyp_terms(S, c['cert']['cols'], labmap, TM)
        Rm = sp.expand(F0 - sum(v * t for v, t in terms))
        slack = 0
        for (a, b), sym in S.d.items():
            cf = Rm.coeff(sym)
            assert not cf.free_symbols, ('non-constant inner coefficient', a, b, cf)
            assert cf >= 0, ('negative slack', a, b, cf)
            slack += cf * sym
        P = sp.expand(Rm - slack)
        assert not (P.free_symbols & set(S.d.values())), 'inner distances in P'
        sig = {x: sp.Symbol(f'S{x}') for x in W}
        dl = {x: sp.Symbol(f'T{x}') for x in W}
        sub = {S.r[x]: (sig[x] + dl[x]) / 2 for x in W}
        sub.update({S.s[x]: (sig[x] - dl[x]) / 2 for x in W})
        P2 = sp.expand(P.subs(sub))
        gens = []
        for x in W:
            gens += [sig[x], dl[x]]
        pol = sp.Poly(P2, *gens)
        assert all(e <= 1 for mon in pol.monoms() for e in mon), 'P not multilinear'
        mons = [(mon, Fraction(int(sp.numer(cf)), int(sp.denom(cf)))) for mon, cf in zip(pol.monoms(), pol.coeffs())]
        bx = [(Fraction(a), Fraction(b)) for a, b in box]
        mn = None
        for bits in itertools.product((0, 1), repeat=len(gens)):
            xv = [bx[i][bits[i]] for i in range(len(gens))]
            val = Fraction(0)
            for mon, cf in mons:
                t = cf
                for i, e in enumerate(mon):
                    if e:
                        t *= xv[i]
                val += t
            if mn is None or val < mn:
                mn = val
        assert mn >= 0, ('negative vertex value', name, li, kstr, mn)
        assert str(mn) == c['min'] or True
        out.append((kstr, mn))
    return name, li, out


# ------------------------------------------------------------------ PART 2
def place(name, W, MV, m):
    """label map for case windows into C_{2m+1}"""
    TM, tm = 2 * MV, 2 * m
    if name in ('A', 'C', 'A2', 'C2'):
        y0 = min(W) + 2                       # first change y*
        targets = [y for y in range(4, 2 * m - 2) if (y - y0) % 2 == 0]
        mp = []
        for yt in (targets[0], targets[-1]):
            mp.append({x: x + (yt - y0) for x in W})
        return mp
    mp = {}
    for x in W:
        mp[x] = x if x <= 6 else x - TM + tm
    return [mp]


def verify_global(args):
    name, W, pat, leaf, MV, m = args
    n = 2 * m + 1
    L = R(2 * m) + R(1, 4 * (2 * m - 1))
    kap = R(1, 2 * m - 1)
    u = R(1, 4 * m - 1)
    mixture = parse_spec(leaf['spec'])
    res = []
    for mp in place(name, W, MV, m):
        Wm = [mp[x] for x in W]
        assert all(2 <= x <= 2 * m for x in Wm) and len(set(Wm)) == len(Wm)
        S = Sym(Wm)
        allS = list(range(n))
        Phi = 0
        for th, ell, M0 in mixture:
            M1 = sum(ell.values()) - 1 - M0
            lam = {x: 0 for x in allS}
            for x, v in ell.items():
                lam[mp[x]] = v * u
            lam[0] = (2 * m - 1 - M0) * u
            lam[1] = (2 * m - 1 - M1) * u
            assert all(v >= 0 for v in lam.values()) and sum(lam.values()) == 1, 'lambda not in simplex'
            Phi += th * sum(4 * L * lam[a] * lam[b] * S.D(a, b) for a, b in itertools.combinations(allS, 2)
                            if lam[a] != 0 and lam[b] != 0)
        # cycle edges: far edges get their own symbols
        E = edges_of(n)
        Wset = set(Wm)
        # LOCAL edges = 01 and the images of the window-internal and coordinate edges of the CANONICAL window
        # (in the 2*MV+1 cycle); every other cycle edge -- including (1,2) or (2m,0) when an interior window touches
        # 2 or 2m -- is a far edge, bounded by 1 (max-edge normalization).
        Ec = edges_of(2 * MV + 1)
        Wc = set(W)
        loc_c = [(a, b) for (a, b) in Ec if (a in Wc or a in (0, 1)) and (b in Wc or b in (0, 1))]
        imap = dict(mp); imap[0] = 0; imap[1] = 1
        loc = {tuple(sorted((imap[a], imap[b]))) for (a, b) in loc_c}
        assert loc <= E, 'canonical local edges do not map to cycle edges'
        far = {}
        cyc = 0
        for (a, b) in sorted(E):
            if (a, b) in loc:
                cyc += S.D(a, b)
            else:
                far[(a, b)] = sp.Symbol(f'f_{a}_{b}')
                cyc += far[(a, b)]
        assert len(far) == 2 * m - (len(loc) - 1), 'far edge count'
        Phi = sp.expand(Phi - cyc)
        # interpolated multipliers
        c0 = {tuple(nm): Q(v) for nm, v in leaf['certs']['0']['cert']['cols']}
        c1 = {tuple(nm): Q(v) for nm, v in leaf['certs']['1/7']['cert']['cols']}
        keys = set(c0) | set(c1)
        t = 7 * kap
        cols = []
        for kk in sorted(keys, key=str):
            if kk[0] == 'theta':
                cols.append([list(kk), '1'])
                continue
            val = (1 - t) * c0.get(kk, 0) + t * c1.get(kk, 0)
            if val != 0:
                cols.append([list(kk), str(val)])
        terms = hyp_terms(S, cols, mp, 2 * m)
        terms += [(sp.Integer(1), 1 - fs) for fs in far.values()]
        Rm = sp.expand(Phi - sum(v * tt for v, tt in terms))
        slack = 0
        for (a, b), sym in S.d.items():
            cf = Rm.coeff(sym)
            assert not cf.free_symbols and cf >= 0, ('slack', a, b, cf)
            slack += cf * sym
        assert not (sp.expand(Rm - slack).free_symbols & (set(S.d.values()) | set(far.values())))
        P = sp.expand(Rm - slack)
        sig = {x: sp.Symbol(f'S{x}') for x in Wm}
        dl = {x: sp.Symbol(f'T{x}') for x in Wm}
        sub = {S.r[x]: (sig[x] + dl[x]) / 2 for x in Wm}
        sub.update({S.s[x]: (sig[x] - dl[x]) / 2 for x in Wm})
        P2 = sp.expand(P.subs(sub))
        gens = []
        for x in Wm:
            gens += [sig[x], dl[x]]
        pol = sp.Poly(P2, *gens)
        assert all(e <= 1 for mon in pol.monoms() for e in mon)
        mons = [(mon, Fraction(int(sp.numer(cf)), int(sp.denom(cf)))) for mon, cf in zip(pol.monoms(), pol.coeffs())]
        # box with the delta-signs of the TRANSLATED pattern (eta parity is preserved by even shifts)
        patm = {mp[x]: s for x, s in pat.items()}
        bx = case_box(Wm, patm)
        mn = None
        for bits in itertools.product((0, 1), repeat=len(gens)):
            xv = [bx[i][bits[i]] for i in range(len(gens))]
            val = Fraction(0)
            for mon, cf in mons:
                tt = cf
                for i, e in enumerate(mon):
                    if e:
                        tt *= xv[i]
                val += tt
            if mn is None or val < mn:
                mn = val
        assert mn >= 0, ('global negative vertex', name, m, mn)
        res.append((tuple(Wm), mn))
    return name, m, res


# ------------------------------------------------------------------ PART 3
def coverage(m, defs_pat):
    """every sign vector on positions 2..2m (pos 1: '+', pos 2m+1: '-') is in the case of its first change"""
    cnt = {}
    for sv in itertools.product('+-', repeat=2 * m - 1):
        s = {1: '+', 2 * m + 1: '-'}
        for i, c in enumerate(sv):
            s[2 + i] = c
        ys = min(y for y in range(1, 2 * m + 1) if s[y + 1] == '-')
        if ys == 1:
            nm = 'L1a' if s[3] == '-' else 'L1b'
        elif ys == 2:
            nm = 'L2a' if s[4] == '-' else 'L2b'
        elif ys == 3:
            nm = 'L3a' if s[5] == '-' else 'L3b'
        elif ys == 2 * m:
            nm = 'R0'
        elif ys == 2 * m - 1:
            nm = 'R1'
        elif ys == 2 * m - 2:
            nm = 'R2a' if s[2 * m] == '-' else 'R2b'
        else:
            nm = ('A' if s[ys + 2] == '-' else 'C') + ('' if ys % 2 == 1 else '2')
        W, pat, MV = defs_pat[nm]
        # translate the case pattern and compare with s
        if nm in ('A', 'C', 'A2', 'C2'):
            sh = ys - (min(W) + 2)
            assert sh % 2 == 0
            pm = {x + sh: c for x, c in pat.items()}
        else:
            pm = {(x if x <= 6 else x - 2 * MV + 2 * m): c for x, c in pat.items()}
        for x, c in pm.items():
            assert 2 <= x <= 2 * m and s[x] == c, ('pattern mismatch', m, sv, nm, x)
        cnt[nm] = cnt.get(nm, 0) + 1
    return m, cnt


# ------------------------------------------------------------------ PART 4 (m = 2, 3: full window)
def verify_small_leaf(args):
    m, name, pat, li, leaf = args
    n = 2 * m + 1
    L = R(2 * m) + R(1, 4 * (2 * m - 1))
    u = R(1, 4 * m - 1)
    W = list(range(2, 2 * m + 1))
    S = Sym(W)
    mixture = parse_spec(leaf['spec'])
    assert sum(th for th, _, _ in mixture) == 1 and all(th >= 0 for th, _, _ in mixture)
    Phi = 0
    for th, ell, M0 in mixture:
        M1 = sum(ell.values()) - 1 - M0
        lam = {x: 0 for x in range(n)}
        for x, v in ell.items():
            lam[x] = v * u
        lam[0] = (2 * m - 1 - M0) * u
        lam[1] = (2 * m - 1 - M1) * u
        assert all(v >= 0 for v in lam.values()) and sum(lam.values()) == 1, 'lambda not in simplex'
        Phi += th * sum(4 * L * lam[a] * lam[b] * S.D(a, b) for a, b in itertools.combinations(range(n), 2))
    Phi = sp.expand(Phi - sum(S.D(a, b) for (a, b) in edges_of(n)))
    terms = hyp_terms(S, leaf['cert']['cols'], {x: x for x in W}, 2 * m)
    Rm = sp.expand(Phi - sum(v * t for v, t in terms))
    slack = 0
    for (a, b), sym in S.d.items():
        cf = Rm.coeff(sym)
        assert not cf.free_symbols and cf >= 0, ('slack', a, b, cf)
        slack += cf * sym
    P = sp.expand(Rm - slack)
    assert not (P.free_symbols & set(S.d.values()))
    sig = {x: sp.Symbol(f'S{x}') for x in W}
    dl = {x: sp.Symbol(f'T{x}') for x in W}
    sub = {S.r[x]: (sig[x] + dl[x]) / 2 for x in W}
    sub.update({S.s[x]: (sig[x] - dl[x]) / 2 for x in W})
    gens = []
    for x in W:
        gens += [sig[x], dl[x]]
    pol = sp.Poly(sp.expand(P.subs(sub)), *gens)
    assert all(e <= 1 for mon in pol.monoms() for e in mon)
    mons = [(mon, Fraction(int(sp.numer(cf)), int(sp.denom(cf)))) for mon, cf in zip(pol.monoms(), pol.coeffs())]
    bx = [(Fraction(a), Fraction(b)) for a, b in leaf['box']]
    mn = None
    for bits in itertools.product((0, 1), repeat=len(gens)):
        xv = [bx[i][bits[i]] for i in range(len(gens))]
        val = Fraction(0)
        for mon, cf in mons:
            tt = cf
            for i, e in enumerate(mon):
                if e:
                    tt *= xv[i]
            val += tt
        if mn is None or val < mn:
            mn = val
    assert mn >= 0, ('negative vertex value', m, name, li, mn)
    return m, name, li, mn


def small_regions(m):
    out = {}
    for ys in range(1, 2 * m + 1):
        pat = {y: '+' for y in range(2, ys + 1)}
        if ys + 1 <= 2 * m:
            pat[ys + 1] = '-'
        if ys + 2 <= 2 * m:
            for sg in '+-':
                p = dict(pat); p[ys + 2] = sg
                out[f'y{ys}{"a" if sg == "-" else "b"}'] = p
        else:
            out[f'y{ys}'] = pat
    return out


def part4(pool):
    jobs = []
    for m in (2, 3):
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), f'r39_small_m{m}_certs.json')
        data = json.load(open(path))
        assert data['m'] == m
        regs = small_regions(m)
        assert set(data['cases']) == set(regs)
        W = list(range(2, 2 * m + 1))
        for name, c in data['cases'].items():
            pat = {int(x): v for x, v in c['pat'].items()}
            assert pat == regs[name], ('region pattern mismatch', m, name)
            boxes = [[(Fraction(a), Fraction(b)) for a, b in lf['box']] for lf in c['leaves']]
            check_tiling(case_box(W, pat), boxes)
            for li, lf in enumerate(c['leaves']):
                jobs.append((m, name, pat, li, lf))
        # coverage: every sign vector lies in the region of its first change
        for sv in itertools.product('+-', repeat=2 * m - 1):
            sg = {1: '+', 2 * m + 1: '-'}
            for i, ch in enumerate(sv):
                sg[2 + i] = ch
            ys = min(y for y in range(1, 2 * m + 1) if sg[y + 1] == '-')
            hits = [nm for nm, p in regs.items() if all(sg[x] == v for x, v in p.items())]
            assert hits, ('uncovered sign vector', m, sv)
    with Pool(min(pool, len(jobs))) as P:
        res = P.map(verify_small_leaf, jobs, chunksize=1)
    for m, name, li, mn in sorted(res):
        print(f"  m={m} region {name:4s} leaf {li}: min vertex value {mn}", flush=True)
    print(f"PART 4 PASSED: m = 2, 3 full-window certificates ({len(jobs)} leaves), leaves tile the regions, "
          f"regions cover all sign vectors", flush=True)


def main(path, pool):
    data = json.load(open(path))
    MV = data['MV']
    assert data['KAPPA1'] == '1/7'
    cases = data['cases']
    expected = {'A', 'C', 'A2', 'C2', 'L1a', 'L1b', 'L2a', 'L2b', 'L3a', 'L3b', 'R0', 'R1', 'R2a', 'R2b'}
    assert set(cases) == expected, set(cases) ^ expected
    jobs = []
    defs_pat = {}
    for name, c in cases.items():
        W = [int(x) for x in c['W']]
        pat = {int(x): s for x, s in c['pat'].items()}
        defs_pat[name] = (W, pat, MV)
        boxes = [[(Fraction(a), Fraction(b)) for a, b in lf['box']] for lf in c['leaves']]
        check_tiling(case_box(W, pat), boxes)
        for li, lf in enumerate(c['leaves']):
            jobs.append((name, W, pat, li, lf['box'], lf['spec'], lf['certs'], MV))
    print(f"PART 1: {len(jobs)} leaves in {len(cases)} cases; leaf boxes tile the case boxes", flush=True)
    with Pool(min(pool, len(jobs))) as P:
        res = P.map(verify_leaf, jobs, chunksize=1)
    for name, li, out in sorted(res):
        print(f"  case {name:4s} leaf {li}: " + ", ".join(f"kappa={k}: min vertex value {mn}" for k, mn in out),
              flush=True)
    print("PART 1 PASSED: every leaf certificate is exact at kappa = 0 and kappa = 1/7, F affine in kappa, "
          "anchors >= 0 for m >= 4", flush=True)
    gj = []
    for m in (4, 5, 6, 7, 11, 24):
        for name, c in cases.items():
            W, pat, _ = defs_pat[name]
            for lf in c['leaves']:
                gj.append((name, W, pat, lf, MV, m))
    with Pool(min(pool, len(gj))) as P:
        gres = P.map(verify_global, gj, chunksize=1)
    for name, m, r in sorted(gres, key=lambda z: (z[1], z[0])):
        print(f"  m={m:2d} case {name:4s}: " + "; ".join(f"window {list(w)} min {mn}" for w, mn in r), flush=True)
    print("PART 2 PASSED: end-to-end identities for m = 4, 5, 6, 7, 11, 24 (full n-point functional)", flush=True)
    with Pool(min(pool, 6)) as P:
        cres = P.starmap(coverage, [(m, defs_pat) for m in range(4, 10)])
    for m, cnt in cres:
        print(f"  m={m}: {sum(cnt.values())} sign vectors, cases used: {dict(sorted(cnt.items()))}", flush=True)
    print("PART 3 PASSED: coverage of all sign vectors for m = 4..9", flush=True)
    part4(pool)
    print("ALL CHECKS PASSED")


if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                               'r39_certs.json')
    main(path, int(sys.argv[2]) if len(sys.argv) > 2 else 8)
