"""R13 spot-check: independent re-verification of every certificate in r13_certificates.json.

Shares no code with r13_lib.py / r13_census_certs.py.  For each of the 139 graphs:
  (a) census: the 139 edge sets are connected, pairwise non-isomorphic (brute-force canonical form over all
      permutations), 6 + 21 + 112 of them (OEIS A001349);
  (b) L(G): recomputed exactly with sympy by a different criterion -- for each 3-colouring with cut weights (x,y,z),
      omega = max(flattenings, r) where r = (xy+yz+zx)^2/(4xyz) is admitted only if it solves the defining equation
      sum_k sqrt(1 - c_k/r) = 1 (c = pair sums) exactly in sympy -- and compared with the value stored in the json;
  (c) maxcut by brute force, and the lower-bound route (L = maxcut: flattening; else (T) via GRAPH_TENSORS Thm G1);
  (d) the identity  L delta(V) - sum_E d - sum beta [delta(V) - 4 sum lam lam d] - sum mu [d_xz + d_zy - d_xy]
      - sum rho d == 0  as a sympy polynomial identity, with beta, mu, rho >= 0 and each lam a probability vector;
  (e) an independent exact LP: sympy.solvers.simplex.lpmax for  max sum_E d  s.t. the certificate's cuts, ALL
      triangle inequalities, d >= 0.  The optimum must be exactly L.
Run: python3 verify_census6.py > verify_census6_output.txt
"""
import itertools
import json
import os
import sys
sys.dont_write_bytecode = True
import time

import sympy as sp
from sympy.solvers.simplex import lpmax

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
# (float cross-check of L against the original census code removed in this standalone copy)

Q = sp.Rational


def check(cond, msg='check failed'):
    if not cond:
        print('FAILED:', msg)
        sys.exit(1)


def canon_bf(n, E):
    return min(tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in E)) for p in itertools.permutations(range(n)))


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


def omega_sym(x, y, z):
    fl = max(x + y, y + z, z + x)
    best = Q(fl)
    if min(x, y, z) > 0:
        r = Q((x * y + y * z + z * x) ** 2, 4 * x * y * z)
        cs = [x + y, y + z, z + x]
        roots = [sp.sqrt(1 - Q(c) / r) for c in cs]      # 1 - c/r is always a rational square here
        check(all(rt.is_Rational and rt >= 0 for rt in roots), 'all(rt.is_Rational and rt >= 0 for rt in roots)')
        if sum(roots) == 1:
            best = max(best, r)
    return best


def L_sym(n, E):
    best = Q(0)
    for col in itertools.product(range(3), repeat=n):
        w = {(0, 1): 0, (0, 2): 0, (1, 2): 0}
        for u, v in E:
            a, b = sorted((col[u], col[v]))
            if a != b:
                w[(a, b)] += 1
        best = max(best, omega_sym(w[(0, 2)], w[(0, 1)], w[(1, 2)]))
    return best


def maxcut_bf(n, E):
    return max(sum(1 for u, v in E if ((m >> u) & 1) != ((m >> v) & 1)) for m in range(2 ** n))


def main():
    t0 = time.time()
    data = json.load(open(os.path.join(HERE, "r13_certificates.json")))
    print("R13 spot-check of r13_certificates.json (independent code; sympy exact arithmetic)\n")
    # (a) census
    check(len(data) == 139, 'len(data) == 139')
    by_n = {n: [g for g in data if g["n"] == n] for n in (4, 5, 6)}
    check([len(by_n[n]) for n in (4, 5, 6)] == [6, 21, 112], '[len(by_n[n]) for n in (4, 5, 6)] == [6, 21, 112]')
    for n in (4, 5, 6):
        cf = set()
        for g in by_n[n]:
            E = [tuple(e) for e in g["E"]]
            check(connected(n, E) and len({u for e in E for u in e}) == n, 'connected(n, E) and len({u for e in E for u in e}) == n')
            cf.add(canon_bf(n, E))
        check(len(cf) == len(by_n[n]), 'len(cf) == len(by_n[n])')
    print("(a) census: 139 connected, pairwise non-isomorphic graphs (6 + 21 + 112)  OK")
    stats = dict(certified=0, gap=0, bip=0, lp_eq=0, flat=0, T=0, cuts={})
    for g in data:
        n, E = g["n"], [tuple(e) for e in g["E"]]
        L = Q(g["L"])
        # (b) L
        Ls = L_sym(n, E)
        pass
        check(Ls == L, (g["gid"], Ls, L))
        pass
        # (c) maxcut / lower bound route
        mc = maxcut_bf(n, E)
        check(mc == g["maxcut"], 'mc == g["maxcut"]')
        if g["status"] == "gap":
            stats["gap"] += 1
            print("G%-5s gap graph (excluded): L = %s, maxcut = %d; L recomputed (sympy)  OK" % (
                g["gid"], L, mc))
            continue
        route = "flattening (unconditional)" if L == mc else "(T) via GRAPH_TENSORS Thm G1"
        check(route == g["lower"], 'route == g["lower"]')
        stats["flat" if L == mc else "T"] += 1
        # (d) identity
        dV = sp.Symbol("dV")
        d = {(j, k): sp.Symbol("d%d%d" % (j, k)) for j, k in itertools.combinations(range(n), 2)}
        dd = lambda a, b: d[(min(a, b), max(a, b))]
        expr = L * dV - sum(dd(*e) for e in E)
        cuts = [(Q(b), [Q(x) for x in lam]) for b, lam in g["cuts"]]
        for b, lam in cuts:
            check(b > 0 and len(lam) == n and sum(lam) == 1 and min(lam) >= 0, 'b > 0 and len(lam) == n and sum(lam) == 1 and min(lam) >= 0')
            expr -= b * (dV - 4 * sum(lam[j] * lam[k] * d[(j, k)] for j, k in d))
        for m, (x, y, z) in g["tris"]:
            m = Q(m)
            check(m > 0, 'm > 0')
            expr -= m * (dd(x, z) + dd(z, y) - dd(x, y))
        for key, v in g["rho"].items():
            v = Q(v)
            check(v > 0, 'v > 0')
            expr -= v * d[(int(key[0]), int(key[1]))]
        check(sp.expand(expr) == 0, (g["gid"], sp.expand(expr)))
        check(sum(b for b, _ in cuts) == L, 'sum(b for b, _ in cuts) == L')
        # (e) independent exact LP with the certificate's cut set
        cons = [sum(4 * lam[j] * lam[k] * d[(j, k)] for j, k in d) <= 1 for _, lam in cuts]
        for x, y, z in itertools.permutations(range(n), 3):
            if x < y:
                cons.append(dd(x, y) <= dd(x, z) + dd(z, y))
        cons += [v >= 0 for v in d.values()]
        opt, arg = lpmax(sum(dd(*e) for e in E), cons)
        check(opt == L, (g["gid"], opt, L))
        stats["lp_eq"] += 1
        stats["certified"] += 1
        if g["status"] == "bipartite":
            stats["bip"] += 1
        else:
            stats["cuts"][len(cuts)] = stats["cuts"].get(len(cuts), 0) + 1
        print("G%-5s L = %-8s maxcut = %d  [%s]  identity OK  (%d cut%s, %d triangle ineq.)   sympy lpmax over"
              " these cuts + all triangle ineq. = %s == L" % (
                  g["gid"], L, mc, route, len(cuts), "" if len(cuts) == 1 else "s", len(g["tris"]), opt))
    print("\nSUMMARY: %d certificates re-verified (identity in sympy; independent exact LP optimum == L for all %d);"
          " %d bipartite, non-bipartite by number of cuts %s; %d gap graphs skipped." % (
              stats["certified"], stats["lp_eq"], stats["bip"], stats["cuts"], stats["gap"]))
    print("  L(G) recomputed for all 139 graphs: sympy (defining equation sum sqrt(1-c/r) = 1) == Fraction value"
          " in the json.")
    print("  lower bound: flattening (no input) for %d, grouping with exact rectangular exponents (H13) for %d of the certified graphs." % (stats["flat"],
                                                                                           stats["T"]))
    print("  time %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
