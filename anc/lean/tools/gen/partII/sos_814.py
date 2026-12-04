"""Exact data for Theorem 8.15 (Lean `Theorem_8_14`): distance table, lambda*, and an LDL^T (sum
of squares) certificate for M = v* J - D (PSD of rank 6), so that
v* - w^T D w = sum_k c_k (l_k . w)^2 when sum w = 1."""
from fractions import Fraction as F
# vertices: a1..a4 = 0..3, b1,b2 = 4,5, c = 6
D = [[F(0)]*7 for _ in range(7)]
def setd(u, v, x): D[u][v] = D[v][u] = F(x)
for i in range(4):
    for j in range(4):
        if i != j: setd(i, j, 720)
    for j in (4, 5): setd(i, j, 485)
    setd(i, 6, 723)
setd(4, 5, 650); setd(4, 6, 952); setd(5, 6, 952)
lam = [F(8737, 57896)]*4 + [F(1071, 14474)]*2 + [F(3595, 14474)]
assert sum(lam) == 1
Dl = [sum(D[u][v]*lam[v] for v in range(7)) for u in range(7)]
vstar = F(8356035, 14474)
assert all(x == vstar for x in Dl), Dl
M = [[vstar - D[u][v] for v in range(7)] for u in range(7)]
# LDL^T with exact arithmetic
n = 7; A = [row[:] for row in M]; terms = []
for k in range(n):
    p = A[k][k]
    if p == 0:
        assert all(A[k][j] == 0 for j in range(n)), 'zero pivot with nonzero row'
        continue
    assert p > 0, ('negative pivot', k, p)
    l = [A[k][j] / p for j in range(n)]   # l[k] = 1
    terms.append((p, l))
    for i in range(n):
        for j in range(n):
            A[i][j] -= p * l[i] * l[j]
assert all(A[i][j] == 0 for i in range(n) for j in range(n))
# verify identity numerically on random w
import random
for _ in range(5):
    w = [F(random.randint(0, 100), 97) for _ in range(7)]
    lhs = sum(M[u][v]*w[u]*w[v] for u in range(7) for v in range(7))
    rhs = sum(p * sum(l[j]*w[j] for j in range(7))**2 for p, l in terms)
    assert lhs == rhs
print('vstar', vstar, '2vstar', 2*vstar, 'terms', len(terms))
def q(x): return f"({x.numerator}/{x.denominator}:ℝ)" if x.denominator != 1 else f"({x.numerator}:ℝ)"
for p, l in terms:
    print(q(p), '* (' + ' + '.join(f"{q(c)} * w{j}" for j, c in enumerate(l) if c != 0) + ')^2')
