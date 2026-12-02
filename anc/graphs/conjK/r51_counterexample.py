"""R51: counterexamples to Conjecture K in CAT(0) spaces (products of two star trees).  [computer-assisted, rigorous]

Conjecture K: for every finite configuration in a CAT(0) space and every w >= 0,  sum w_uv d_uv <= L(w) C(d),
C(d) = 2 max_{lam in simplex} lam^T D lam.

Configurations (l2-product T_p x T_q of two metric stars; products of CAT(0) spaces are CAT(0), metric trees are CAT(0),
Bridson-Haefliger II.1.16 / II.1.15):
  * G = K1 v (K4 + K2) (R42 id G7.753, graph6 FQinw; edges: K4 on A = {0,2,4,5}, edge 13, apex 6 joined to all), in T4 x T3:
      A-points at the four leaves of T4 at radius rho (and at the centre of T3);
      B = {1,3} at the centre of T4 and on legs 1, 2 of T3 at radius h;
      apex 6 at the centre of T4 and on leg 3 of T3 at radius r.
  * G = K2bar v (K3 + K2) (G7.763, FQj~o) and K2 v (K3 + K2) (G7.764, FQj~w), in T3 x T3: A = {0,2,4} at the leaves of
    the first T3 (radius rho), B = {1,3} on legs 1, 2 of the second T3 (radius h), the two apices 5, 6 both at leg 3 of
    the second T3 at radius r (coincident twins; a pseudometric -- separating them by eps along an extra leg keeps the
    violation for small eps, also checked).
Distances: d(A_i,A_j) = 2 rho, d(A,B) = sqrt(rho^2 + h^2), d(A,apex) = sqrt(rho^2 + r^2), d(1,3) = 2h, d(B,apex) = h + r.

Certificate: rational rho, h, r; every distance is enclosed in rational bounds d- <= d <= d+ (integer square roots);
C is monotone in every entry of D (lam >= 0), so C(d) <= C(d+), computed EXACTLY (r51_exact.Cexact: enumeration of all
supports, Fractions); sum_E d >= sum_E d-; L(G) exactly by enumerating all 3-labelings (r51_exact.Lexact).  The edge
sets are decoded from the graph6 strings of R42 independently.  PASS means  sum_E d- > L(G) * C(d+), hence
sum_E d > L(G) C(d) for the true configuration.
Run (inside conjK/): python3 r51_counterexample.py
"""
import os, sys, itertools
from fractions import Fraction as Fr
from math import isqrt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r51_exact import Cexact, Lexact, kkt_check


def g6_decode(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits += [(v >> (5 - k)) & 1 for k in range(6)]
    E, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                E.append((i, j))
            k += 1
    return n, sorted(E)


def sqrt_bounds(q, digits=40):
    """rational a <= sqrt(q) <= b, q a nonnegative Fraction."""
    S = 10 ** digits
    num = q.numerator * q.denominator * S * S
    r = isqrt(num)
    lo = Fr(r, q.denominator * S)
    hi = Fr(r + 1, q.denominator * S)
    if r * r == num:
        hi = lo
    return lo, hi


def star_product_config(n, A, B, apex, rho, h, r, eps=Fr(0)):
    """returns (Dlo, Dhi, coords) for the configuration described in the module docstring; apex is a list (twins at
    the same point if eps = 0; with eps > 0 the second twin sits on a 4th leg of the second star at radius eps)."""
    # coordinates: (leg1, rad1) in the first star, (leg2, rad2) in the second star; leg None = centre
    P = {}
    for k, a in enumerate(A):
        P[a] = ((k, rho), (None, Fr(0)))
    for k, b in enumerate(B):
        P[b] = ((None, Fr(0)), (k, h))
    for k, p in enumerate(apex):
        P[p] = ((None, Fr(0)), (len(B), r)) if k == 0 or eps == 0 else ((None, Fr(0)), (len(B) + 1, eps))
    if len(apex) > 1 and eps > 0:
        # second twin: at radius r on the apex leg, but displaced onto a new leg branching... keep it simple:
        P[apex[1]] = ((None, Fr(0)), (len(B), r + eps))

    def dtree(x, y):
        (lx, rx), (ly, ry) = x, y
        if rx == 0 or ry == 0 or lx == ly:
            return abs(rx - ry)
        return rx + ry

    Dlo = [[Fr(0)] * n for _ in range(n)]
    Dhi = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            t1 = dtree(P[i][0], P[j][0])
            t2 = dtree(P[i][1], P[j][1])
            if t1 == 0 or t2 == 0:
                lo = hi = t1 + t2
            else:
                lo, hi = sqrt_bounds(t1 * t1 + t2 * t2)
            Dlo[i][j] = Dlo[j][i] = lo
            Dhi[i][j] = Dhi[j][i] = hi
    return Dlo, Dhi, P


def certify(name, g6, Lstr, A, B, apex, rho, h, r, eps=Fr(0)):
    n, E = g6_decode(g6)
    Lq, lab = Lexact(n, {e: Fr(1) for e in E})
    if Lq != Fr(Lstr):
        print('FAILED: L mismatch', Lq, Lstr); sys.exit(1)
    Dlo, Dhi, P = star_product_config(n, A, B, apex, rho, h, r, eps)
    Chi, lam = Cexact(Dhi)
    Slo = sum(Dlo[u][v] for u, v in E)
    ratio_lb = Slo / Chi
    ok = Slo > Lq * Chi
    kk = kkt_check(Dhi, lam)[0]
    print(f"{name}: n={n}, |E|={len(E)}, edges {E}")
    print(f"   L(G) = {Lq} (exact, optimal labeling {lab});  parameters rho = {rho}, h = {h}, r = {r}"
          + (f", eps = {eps}" if eps else ""))
    print(f"   coordinates (leg, radius) in the two stars: " +
          "; ".join(f"{i}: ({P[i][0][0]},{P[i][0][1]}) x ({P[i][1][0]},{P[i][1][1]})" for i in range(n)))
    print(f"   sum_E d >= {float(Slo):.12f};  C(d) <= C(d+) = {float(Chi):.12f} (exact rational);  "
          f"ratio >= {float(ratio_lb):.10f}  vs  L = {float(Lq):.10f}  ->  {'PASS (K violated)' if ok else 'FAIL'}")
    print(f"   excess (lower bound) = {float(ratio_lb - Lq):.6e}; lam* of d+ = {[round(float(x), 6) for x in lam]}; "
          f"KKT residual {float(kk):.1e}")
    return ok


def certify_w(name, n, W, A, B, apex, rho, h, r):
    """weighted version: W = {(i,j): Fraction}; L(W) computed exactly."""
    Lq, lab = Lexact(n, W)
    Dlo, Dhi, P = star_product_config(n, A, B, apex, rho, h, r)
    Chi, lam = Cexact(Dhi)
    Slo = sum(wt * Dlo[u][v] for (u, v), wt in W.items())
    ok = Slo > Lq * Chi
    print(f"{name}: n={n}, weighted edges {sorted((e, str(wt)) for e, wt in W.items())}")
    print(f"   L = {Lq} = {float(Lq):.10f} (exact, labeling {lab}); rho = {rho}, h = {h}, r = {r}")
    print(f"   sum w d >= {float(Slo):.12f}; C(d) <= {float(Chi):.12f} (exact); ratio >= {float(Slo / Chi):.10f}  ->  "
          f"{'PASS (K violated)' if ok else 'FAIL'}  (excess >= {float(Slo / Chi - Lq):.4e})")
    return ok


def H(r_, s_, t):
    """weighted graph H(r,s,t): r-clique A = 0..r-1, s-clique B = r..r+s-1, apex r+s joined with weight t."""
    n = r_ + s_ + 1
    W = {}
    for i, j in itertools.combinations(range(r_), 2):
        W[(i, j)] = Fr(1)
    for i, j in itertools.combinations(range(r_, r_ + s_), 2):
        W[(i, j)] = Fr(1)
    for v in range(r_ + s_):
        W[(v, n - 1)] = Fr(t)
    return n, W, list(range(r_)), list(range(r_, r_ + s_)), [n - 1]


def integer_instance():
    """G7.753 in T4 x T3 with rho = 360, h = 325, r = 627: all 21 distances are integers
    (360^2 + 325^2 = 485^2, 360^2 + 627^2 = 723^2), so the check needs no square-root bounds."""
    n, E = g6_decode("FQinw")
    Lq, _ = Lexact(n, {e: Fr(1) for e in E})
    A, B, ap = [0, 2, 4, 5], [1, 3], 6
    D = [[Fr(0)] * n for _ in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        if i in A and j in A:
            v = 720
        elif i in B and j in B:
            v = 650
        elif (i in A and j in B) or (i in B and j in A):
            v = 485
        elif ap in (i, j) and (i in A or j in A):
            v = 723
        else:
            v = 952
        D[i][j] = D[j][i] = Fr(v)
    # consistency with the product-of-stars coordinates
    Dlo, Dhi, P = star_product_config(n, A, B, [ap], Fr(360), Fr(325), Fr(627))
    if not all(Dlo[i][j] == D[i][j] == Dhi[i][j] for i in range(n) for j in range(n)):
        print('FAILED: integer distances not exact'); sys.exit(1)
    C, lam = Cexact(D)
    S = sum(D[u][v] for u, v in E)
    print("G7.753 = K1 v (K4+K2), INTEGER instance in T4 x T3 (rho, h, r) = (360, 325, 627):")
    print("   distances: A-A 720, B-B 650, A-B 485, A-apex 723, B-apex 952 (all exact; coordinates as above)")
    print(f"   sum_E d = {S};  C(d) = {C} = {float(C):.10f} (exact);  lam* = {[str(l) for l in lam]}")
    print(f"   sum_E d / C(d) = {S / C} = {float(S / C):.10f}  >  L = {Lq} = {float(Lq)}:  "
          f"{'PASS (K violated)' if S / C > Lq else 'FAIL'}")
    return S / C > Lq


def main():
    allok = True
    allok &= integer_instance()
    # G7.753 = K1 v (K4 + K2) in T4 x T3; parameters ~ optimizer (rho : h : r = 0.60478 : 0.56018 : 1)
    allok &= certify("G7.753 = K1 v (K4+K2) in T4 x T3", "FQinw", "169/20", A=[0, 2, 4, 5], B=[1, 3], apex=[6],
                     rho=Fr(60478, 100000), h=Fr(56018, 100000), r=Fr(1))
    # a 'nice' rational point
    allok &= certify("G7.753 = K1 v (K4+K2) in T4 x T3 (round parameters)", "FQinw", "169/20", A=[0, 2, 4, 5],
                     B=[1, 3], apex=[6], rho=Fr(3, 5), h=Fr(14, 25), r=Fr(1))
    # G7.763 / G7.764 in T3 x T3: rho = a/2, h, r from the Q4 witness (rho : h : r = 0.17755 : 0.09534 : 0.90466)
    allok &= certify("G7.763 = K2bar v (K3+K2) in T3 x T3", "FQj~o", "81/8", A=[0, 2, 4], B=[1, 3], apex=[5, 6],
                     rho=Fr(17755, 100000), h=Fr(9534, 100000), r=Fr(90466, 100000))
    allok &= certify("G7.764 = K2 v (K3+K2) in T3 x T3", "FQj~w", "81/8", A=[0, 2, 4], B=[1, 3], apex=[5, 6],
                     rho=Fr(17755, 100000), h=Fr(9534, 100000), r=Fr(90466, 100000))
    # genuine metric (twins separated by eps along the apex leg)
    allok &= certify("G7.763 with twins separated (metric, not pseudometric)", "FQj~o", "81/8", A=[0, 2, 4], B=[1, 3],
                     apex=[5, 6], rho=Fr(17755, 100000), h=Fr(9534, 100000), r=Fr(90466, 100000), eps=Fr(1, 10000))
    # weighted 6-point counterexample: K1 v (K3+K2) with apex weight 3/2 (H(3,2,3/2)), in T3 x T3
    n, W, A, B, ap = H(3, 2, Fr(3, 2))
    allok &= certify_w("H(3,2,3/2) = K1 v (K3+K2), apex weight 3/2, 6 points in T3 x T3", n, W, A, B, ap,
                       rho=Fr(3804, 10000), h=Fr(2479, 10000), r=Fr(1))
    # unweighted 8- and 9-vertex members: K1 v (K4+K3) in T4 x T4, K1 v (K6+K2) in T6 x T3
    n, W, A, B, ap = H(4, 3, 1)
    allok &= certify_w("H(4,3,1) = K1 v (K4+K3), 8 points in T4 x T4", n, W, A, B, ap,
                       rho=Fr(6643, 10000), h=Fr(5608, 10000), r=Fr(1))
    n, W, A, B, ap = H(6, 2, 1)
    allok &= certify_w("H(6,2,1) = K1 v (K6+K2), 9 points in T6 x T3", n, W, A, B, ap,
                       rho=Fr(5843, 10000), h=Fr(6170, 10000), r=Fr(1))
    print("ALL PASS" if allok else "SOME FAILED")
    return allok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
