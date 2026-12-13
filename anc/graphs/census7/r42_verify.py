"""R42 independent verifier: re-checks every entry of r42_certificates.json.

Written separately from r42_census7_certs.py / r42_lib.py / r13_lib.py and imports none of them (only the standard
library and sympy).  Different algorithms are used wherever possible.

  (a) census: the 853 graph6 strings decode (own decoder, bit-string based) to the json edge lists; the edge sets
      are connected, pairwise non-isomorphic (canonical form = lexicographically least relabelled edge list over
      all 7! permutations), 853 of them = the number of connected graphs on 7 vertices (OEIS A001349), hence the
      census is complete; bipartiteness by 2-colouring search.
  (b) L(G) recomputed with sympy by the defining-equation criterion: for each 3-colouring with cut weights (x,y,z),
      omega = max(flattenings, r), where r = (xy+yz+zx)^2/(4xyz) is admitted only if sum_k sqrt(1 - c_k/r) = 1
      (c = pair sums) holds exactly; colourings with vertex 0 in class 0 suffice (omega is symmetric).
  (c) maxcut by brute force over 2^7 bipartitions; lower-bound route: L = maxcut -> flattening, else (T).
  (d) every certificate identity  L dV - sum_E d - sum beta (dV - 4 sum lam_j lam_k d_jk) - sum mu (d_xz + d_zy -
      d_xy) - sum rho_jk d_jk == 0  as a sympy polynomial identity; beta, mu, rho > 0; every lam a probability
      vector; every triangle (x,y,z) with x < y, z not in {x,y}.  For bipartite entries also: the cuts are exactly the
      pair cuts of the edges.
  (e) independent exact LP: sympy.solvers.simplex.lpmax for  max sum_E d  s.t. the certificate's cuts, ALL triangle
      inequalities and d >= 0 must give exactly L (non-bipartite certified entries).
  (f) U_met >= L: an explicit feasible point with sum_E d = L, built here: the cut metric of a maximum cut if
      L = maxcut, else the collapsed contact tripod of a tripod-type optimal colouring (classes collapsed, class
      distances solving the stationarity equations at lam*).  Feasibility for ALL n-point cuts is checked by an
      exact computation of C(d) = max_{lam in simplex} 4 sum_{j<k} lam_j lam_k d_jk (function C_upper below:
      zero-distance points merged first, then KKT systems on every support solved by sympy; a singular system is
      kept iff its solution set meets x >= 0, decided by an exact sympy LP).  So U_met = L exactly for every
      certified graph.
  (g) gap entries: the witness d is a semimetric (all triangle inequalities exact), C(d) <= 1 by C_upper, and
      sum_E d = value > L.  So U_met > L, and no certificate of the R13 form exists (evaluate the identity at d).
  (h) completeness of the classification: every graph is bipartite, certified or gap.
Run: OMP_NUM_THREADS=1 python3 -I r42_verify.py [--procs 2] > r42_verify_output.txt
"""
import argparse
import itertools
import json
import multiprocessing as mp
import os
import sys
import time

import sympy as sp
from sympy.solvers.simplex import lpmax, lpmin
from sympy.solvers.simplex import InfeasibleLPError

HERE = os.path.dirname(os.path.abspath(__file__))
Q = sp.Rational
N7 = 7
PAIRS = [(j, k) for j in range(N7) for k in range(j + 1, N7)]


# ------------------------------------------------------------------------------------------------ census
def decode_graph6(s):
    """Own graph6 decoder: header byte = n (n < 63), then 6-bit groups of the upper triangle, column by column."""
    n = ord(s[0]) - 63
    bitstr = "".join(format(ord(c) - 63, "06b") for c in s[1:])
    edges = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bitstr[pos] == "1":
                edges.append((i, j))
            pos += 1
    return n, sorted(edges)


def connected(n, E):
    comp = {0}
    changed = True
    while changed:
        changed = False
        for u, v in E:
            if (u in comp) != (v in comp):
                comp |= {u, v}
                changed = True
    return len(comp) == n


PERMS = list(itertools.permutations(range(N7)))


def canonical(E):
    return min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in E)) for p in PERMS)


def bipartite(n, E):
    return any(all(((m >> u) & 1) != ((m >> v) & 1) for u, v in E) for m in range(2 ** n))


# ------------------------------------------------------------------------------------------------ L, maxcut
_OMEGA = {}


def omega(x, y, z):
    key = tuple(sorted((x, y, z)))
    if key in _OMEGA:
        return _OMEGA[key]
    best = Q(max(x + y, y + z, z + x))
    if min(x, y, z) > 0:
        r = Q((x * y + y * z + z * x) ** 2, 4 * x * y * z)
        roots = [sp.sqrt(1 - Q(c) / r) for c in (x + y, y + z, z + x)]
        assert all(rt.is_Rational and rt >= 0 for rt in roots)
        if sum(roots) == 1:
            best = max(best, r)
    _OMEGA[key] = best
    return best


def L_and_colourings(E):
    best, arg = Q(-1), []
    for rest in itertools.product(range(3), repeat=N7 - 1):
        col = (0,) + rest
        w = [0, 0, 0]                               # cut weights between classes (0,1), (0,2), (1,2)
        for u, v in E:
            a, b = col[u], col[v]
            if a != b:
                w[a + b - 1] += 1
        val = omega(w[1], w[0], w[2])
        if val > best:
            best, arg = val, [(col, tuple(w))]
        elif val == best:
            arg.append((col, tuple(w)))
    return best, arg


def maxcut(E):
    best, arg = -1, None
    for m in range(2 ** N7):
        c = sum(1 for u, v in E if ((m >> u) & 1) != ((m >> v) & 1))
        if c > best:
            best, arg = c, m
    return best, arg


# ------------------------------------------------------------------------------------------------ C(d)
def C_upper(d):
    """Exact C(d) = max over the probability simplex of 4 sum_{j<k} lam_j lam_k d_jk for a rational semimetric d
    (dict pair -> Rational).  Points at distance 0 are merged first (their rows coincide by the triangle inequality,
    so the form depends only on the merged weights).  Then for every support S of the merged points, the KKT system
    D_S x = mu 1, 1^T x = 1 is solved by sympy; on its solution set the form 2 x^T D x / ... equals mu (constant);
    mu counts if the solution set meets x >= 0 (unique solution: checked directly; otherwise an exact sympy LP).
    The maximum over the simplex is attained at a point solving the system of its own support, so the returned
    value is exactly C(d) = 2 max mu."""
    rep = list(range(N7))
    for j, k in PAIRS:
        if d[(j, k)] == 0:
            a, b = rep[j], rep[k]
            if a != b:
                rep = [a if x == b else x for x in rep]
    cls = sorted(set(rep))
    for j, k in PAIRS:                                  # rows of merged points coincide
        if rep[j] == rep[k]:
            for w in range(N7):
                if w not in (j, k):
                    assert d[tuple(sorted((j, w)))] == d[tuple(sorted((k, w)))]
    m = len(cls)
    Dm = sp.zeros(m, m)
    for a in range(m):
        for b in range(m):
            if a != b:
                Dm[a, b] = d[tuple(sorted((cls[a], cls[b])))]
    best = Q(0)
    for r in range(2, m + 1):
        for S in itertools.combinations(range(m), r):
            A = sp.zeros(r + 1, r + 1)
            rhs = sp.zeros(r + 1, 1)
            for i, a in enumerate(S):
                for j, b in enumerate(S):
                    A[i, j] = Dm[a, b]
                A[i, r] = -1
                A[r, i] = 1
            rhs[r] = 1
            try:
                sol, params = A.gauss_jordan_solve(rhs)
            except ValueError:
                continue                                  # inconsistent
            if params.shape[0] == 0:
                x = [sol[i] for i in range(r)]
                mu = sol[r]
                if min(x) < 0:
                    continue
            else:
                # singular: mu is constant on the solution set; keep it iff the set meets x >= 0
                ts = list(params)
                xs = [sol[i] for i in range(r)]
                try:
                    lpmin(0, [xi >= 0 for xi in xs])
                except InfeasibleLPError:
                    continue
                mu0 = sol[r].subs({t: 0 for t in ts})
                # sanity: mu does not depend on the parameters
                assert all(sp.simplify(sp.diff(sol[r], t)) == 0 for t in ts)
                mu = mu0
            if mu > best:
                best = mu
    return 2 * best


def is_semimetric(d):
    if any(v < 0 for v in d.values()):
        return False
    g = lambda a, b: d[(min(a, b), max(a, b))]
    return all(g(x, y) <= g(x, z) + g(z, y) for x, y, z in itertools.permutations(range(N7), 3))


# ------------------------------------------------------------------------------------------------ extremal point
def extremal_point(E, L, cols, mc, mcmask):
    """An explicit semimetric with sum_E d = L, built here; returns (description, d)."""
    if L == mc:
        S = {v for v in range(N7) if (mcmask >> v) & 1}
        d = {p: Q(int((p[0] in S) != (p[1] in S))) for p in PAIRS}
        return "cut metric of a maximum cut %s" % "".join(map(str, sorted(S))), d
    for col, w in cols:
        x01, x02, x12 = w
        if min(w) == 0:
            continue
        # tripod type: r admitted and above all flattenings
        if omega(x02, x01, x12) <= max(x01 + x02, x01 + x12, x02 + x12):
            continue
        S = x01 * x02 + x01 * x12 + x02 * x12
        p, q, r = Q(x01 * x02, S), Q(x01 * x12, S), Q(x02 * x12, S)      # lam* of classes 0, 1, 2
        D01, D02, D12 = sp.symbols("D01 D02 D12")
        sol = sp.solve([q * D01 + r * D02 - Q(1, 2), p * D01 + r * D12 - Q(1, 2), p * D02 + q * D12 - Q(1, 2)],
                       [D01, D02, D12], dict=True)
        assert len(sol) == 1
        Dc = {(0, 1): sol[0][D01], (0, 2): sol[0][D02], (1, 2): sol[0][D12]}
        d = {}
        for j, k in PAIRS:
            a, b = sorted((col[j], col[k]))
            d[(j, k)] = Q(0) if a == b else Dc[(a, b)]
        return "collapsed contact tripod of the colouring %s (class distances %s, %s, %s)" % (
            "".join(map(str, col)), Dc[(0, 1)], Dc[(0, 2)], Dc[(1, 2)]), d
    raise AssertionError("no tripod-type optimal colouring although L > maxcut")


# ------------------------------------------------------------------------------------------------ per entry
def check_entry(g):
    t0 = time.time()
    E = [tuple(e) for e in g["E"]]
    out = dict(gid=g["gid"], status=g["status"])
    L = Q(g["L"])
    Lr, cols = L_and_colourings(E)
    assert Lr == L, (g["gid"], Lr, L)
    mc, mcmask = maxcut(E)
    assert mc == g["maxcut"], g["gid"]
    route = "flattening (unconditional)" if L == mc else "rectangular matrix multiplication (H:rect)"
    assert g["lower"] == route, g["gid"]
    out["route"] = "flat" if L == mc else "T"
    dsym = {p: sp.Symbol("d%d%d" % p) for p in PAIRS}
    dd = lambda a, b: dsym[(min(a, b), max(a, b))]
    if g["status"] in ("certified", "bipartite"):
        dV = sp.Symbol("dV")
        cuts = [(Q(b), [Q(x) for x in lam]) for b, lam in g["cuts"]]
        expr = L * dV - sum(dd(*e) for e in E)
        for b, lam in cuts:
            assert b > 0 and len(lam) == N7 and sum(lam) == 1 and min(lam) >= 0, g["gid"]
            expr -= b * (dV - 4 * sum(lam[j] * lam[k] * dsym[(j, k)] for j, k in PAIRS))
        for m, (x, y, z) in g["tris"]:
            m = Q(m)
            assert m > 0 and 0 <= x < y < N7 and 0 <= z < N7 and z not in (x, y), g["gid"]
            expr -= m * (dd(x, z) + dd(z, y) - dd(x, y))
        for key, v in g["rho"].items():
            v = Q(v)
            assert v > 0 and int(key[0]) < int(key[1]), g["gid"]
            expr -= v * dsym[(int(key[0]), int(key[1]))]
        assert sp.expand(expr) == 0, (g["gid"], sp.expand(expr))
        assert sum(b for b, _ in cuts) == L
        out["ncuts"] = len(cuts)
        out["ntris"] = len(g["tris"])
        if g["status"] == "bipartite":
            assert bipartite(N7, E) and L == len(E) and not g["tris"] and not g["rho"]
            for (b, lam), (u, v) in zip(cuts, E):
                assert b == 1 and lam == [Q(1, 2) if i in (u, v) else 0 for i in range(N7)]
        else:
            assert not bipartite(N7, E)
            cons = [sum(4 * lam[j] * lam[k] * dsym[(j, k)] for j, k in PAIRS) <= 1 for _, lam in cuts]
            for x, y, z in itertools.permutations(range(N7), 3):
                if x < y:
                    cons.append(dd(x, y) <= dd(x, z) + dd(z, y))
            cons += [v >= 0 for v in dsym.values()]
            opt, _ = lpmax(sum(dd(*e) for e in E), cons)
            assert opt == L, (g["gid"], opt, L)
            desc, dstar = extremal_point(E, L, cols, mc, mcmask)
            assert is_semimetric(dstar), g["gid"]
            assert sum(dstar[tuple(sorted(e))] for e in E) == L, g["gid"]
            C = C_upper(dstar)
            assert C <= 1, (g["gid"], C)
            out["extremal"] = desc
            out["C_extremal"] = C
    elif g["status"] == "gap":
        assert not bipartite(N7, E)
        w = g["gap_witness"]
        d = {(int(k[0]), int(k[1])): Q(v) for k, v in w["d"].items()}
        assert set(d) == set(PAIRS)
        assert is_semimetric(d), g["gid"]
        val = sum(d[tuple(sorted(e))] for e in E)
        assert val == Q(w["value"]) and val > L, g["gid"]
        C = C_upper(d)
        assert C <= 1, (g["gid"], C)
        out["value"] = val
        out["C"] = C
    else:
        raise AssertionError("unexpected status %s for G%s" % (g["status"], g["gid"]))
    out["time"] = time.time() - t0
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=2)
    ap.add_argument("--json", default=os.path.join(HERE, "r42_certificates.json"))
    a = ap.parse_args()
    t0 = time.time()
    data = json.load(open(a.json))
    print("R42 independent verification of %s (sympy / own code; no code shared with the search)\n" %
          os.path.basename(a.json))
    # (a) census
    assert len(data) == 853, len(data)
    canon = set()
    for g in data:
        n, E = decode_graph6(g["g6"])
        assert n == N7 == g["n"] and [list(e) for e in E] == g["E"], g["gid"]
        assert connected(n, E)
        canon.add(canonical(E))
    assert len(canon) == 853
    nb = sum(1 for g in data if bipartite(N7, [tuple(e) for e in g["E"]]))
    print("(a) census: 853 graph6 strings decode to the json edge lists; 853 connected, pairwise non-isomorphic")
    print("    graphs on 7 vertices = OEIS A001349(7), so the census is complete; %d bipartite.  OK" % nb)
    with mp.Pool(a.procs) as pool:
        res = pool.map(check_entry, data, chunksize=4)
    st = {}
    for g, r in zip(data, res):
        st[r["status"]] = st.get(r["status"], 0) + 1
        if r["status"] == "bipartite":
            line = "bipartite: identity OK (%d pair cuts)" % r["ncuts"]
        elif r["status"] == "certified":
            line = ("identity OK (%d cut%s, %d triangle ineq.); sympy lpmax = L; U_met >= L via %s, C = %s" % (
                r["ncuts"], "" if r["ncuts"] == 1 else "s", r["ntris"], r["extremal"], r["C_extremal"]))
        else:
            line = "GAP witness OK: semimetric, C(d) = %s <= 1, sum_E d = %.9f > L" % (
                r["C"] if len(str(r["C"])) < 40 else "%.12f" % float(r["C"]), float(r["value"]))
        print("G%-6s L = %-9s maxcut = %-2d [%s] %s" % (g["gid"], g["L"], g["maxcut"], r["route"], line))
    nonbip = [r for r in res if r["status"] != "bipartite"]
    print("\nSUMMARY")
    print("  status counts: %s (total %d)" % (st, len(res)))
    print("  (h) every graph is bipartite, certified or gap: %s" % (sum(st.values()) == 853))
    cert = [r for r in res if r["status"] == "certified"]
    print("  certified non-bipartite: %d; by number of cuts: %s" % (len(cert), {
        k: sum(1 for r in cert if r["ncuts"] == k) for k in sorted({r["ncuts"] for r in cert})}))
    print("  lower bound among bipartite + certified: flattening %d, (T) %d" % (
        sum(1 for r in res if r["status"] != "gap" and r["route"] == "flat"),
        sum(1 for r in res if r["status"] != "gap" and r["route"] == "T")))
    print("  gap graphs with verified witness U_met > L: %d" % st.get("gap", 0))
    print("  time %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
