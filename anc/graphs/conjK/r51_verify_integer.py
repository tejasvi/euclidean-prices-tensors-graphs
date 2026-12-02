"""R51: independent verification (sympy, separate code path) of the integer counterexample to Conjecture K.

G = K1 v (K4 + K2): vertices A = {a0,a1,a2,a3} (a K4), B = {b0,b1} (an edge), apex p joined to all; 13 edges.
Configuration in T4 x T3 (l2-product of metric stars with 4 and 3 legs):
  a_i = (leaf i of T4 at radius 360, centre of T3);  b_j = (centre of T4, leg j of T3 at radius 325);
  p = (centre of T4, leg 3 of T3 at radius 627).
Checks:
 1. distances from the coordinates (sympy sqrt): A-A 720, B-B 650, A-B 485, A-p 723, B-p 952 (integers);
 2. lam* (rational, full support) satisfies D lam* = v 1 (KKT with equality everywhere);
 3. D is conditionally negative semidefinite (x^T D x <= 0 for sum x = 0; exact: the 6x6 matrix -P^T D P is positive
    semidefinite via exact LDL^T / leading principal minors), so lam^T D lam is concave on the simplex and lam* is the
    global maximizer: C(d) = 2 v;
 4. L(G) = 169/20 by enumerating all 3^7 labelings with exact omega;
 5. sum_E d / C(d) > L(G).
Run (inside conjK/): python3 r51_verify_integer.py
"""
import itertools
import sys
import sympy as sp


def check(cond, msg):
    if not cond:
        print('FAILED:', msg)
        sys.exit(1)

R4, H, RP = sp.Integer(360), sp.Integer(325), sp.Integer(627)
pts = [("A", 0), ("A", 1), ("A", 2), ("A", 3), ("B", 0), ("B", 1), ("P", 2)]
names = ["a0", "a1", "a2", "a3", "b0", "b1", "p"]


def coords(pt):
    kind, leg = pt
    if kind == "A":
        return (leg, R4), (None, 0)
    if kind == "B":
        return (None, 0), (leg, H)
    return (None, 0), (leg, RP)


def dstar(x, y):
    (lx, rx), (ly, ry) = x, y
    if rx == 0 or ry == 0 or lx == ly:
        return sp.Abs(sp.Integer(rx) - sp.Integer(ry))
    return sp.Integer(rx) + sp.Integer(ry)


n = 7
D = sp.zeros(n, n)
for i in range(n):
    for j in range(n):
        if i != j:
            (x1, y1), (x2, y2) = coords(pts[i]), coords(pts[j])
            D[i, j] = sp.sqrt(dstar(x1, x2) ** 2 + dstar(y1, y2) ** 2)
print("1. distance matrix from coordinates:")
sp.pprint(D)
check(all(D[i, j].is_Integer for i in range(n) for j in range(n)), 'all(D[i, j].is_Integer for i in range(n) for j in range(n))')

E = [(i, j) for i, j in itertools.combinations(range(4), 2)] + [(4, 5)] + [(v, 6) for v in range(6)]
S = sum(D[i, j] for i, j in E)

lam = sp.Matrix([sp.Rational(8737, 57896)] * 4 + [sp.Rational(1071, 14474)] * 2 + [sp.Rational(3595, 14474)])
check(sum(lam) == 1 and all(l > 0 for l in lam), 'sum(lam) == 1 and all(l > 0 for l in lam)')
g = D * lam
v = (lam.T * D * lam)[0]
print("2. D lam* =", list(g), " (all equal to v =", v, "):", all(gi == g[0] for gi in g))
check(all(gi == g[0] for gi in g), 'all(gi == g[0] for gi in g)')

# 3. conditional negative semidefiniteness: basis of {sum x = 0}: e_k - e_6
P = sp.zeros(n, n - 1)
for k in range(n - 1):
    P[k, k] = 1
    P[n - 1, k] = -1
M = -(P.T * D * P)
minors = [M[:k, :k].det() for k in range(1, n)]
print("3. leading principal minors of -P^T D P:", [str(m) for m in minors])
ok_psd = all(m > 0 for m in minors)  # positive definite (strict) suffices
print("   -P^T D P positive definite:", ok_psd)
check(ok_psd, 'ok_psd')

C = 2 * v
# 4. L(G)
def omega(x, y, z):
    p_, q_, r_ = x * y, x * z, y * z
    s_ = p_ + q_ + r_
    flat = max(x + y, x + z, y + z)
    if x * y * z > 0 and 2 * max(p_, q_, r_) <= s_:
        return s_ ** 2 / (4 * x * y * z)
    return flat

Lbest = sp.Integer(0)
for lab in itertools.product(range(3), repeat=n):
    c = {(0, 1): 0, (0, 2): 0, (1, 2): 0}
    for i, j in E:
        a, b = sorted((lab[i], lab[j]))
        if a != b:
            c[(a, b)] += 1
    Lbest = max(Lbest, omega(sp.Integer(c[(0, 1)]), sp.Integer(c[(0, 2)]), sp.Integer(c[(1, 2)])))
print("4. L(G) =", Lbest)
check(Lbest == sp.Rational(169, 20), 'Lbest == sp.Rational(169, 20)')
ratio = S / C
print(f"5. sum_E d = {S}, C(d) = {C} = {float(C):.10f}, ratio = {ratio} = {float(ratio):.10f} > 169/20: {ratio > Lbest}")
check(ratio > Lbest, 'ratio > Lbest')
print("VERIFIED: Conjecture K fails for this 7-point configuration in the CAT(0) space T4 x T3.")
