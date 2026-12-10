# Two exact checks for the Johnson graph J(7,3) (3-subsets of a 7-set, adjacent when they share two elements).
# (1) No map V -> {1,2,3} gives all 21 pair cliques (the five 3-subsets containing a fixed pair) the profile
#     (2,2,1).  Such a map makes class 3 meet every pair clique once, so class 3 is a Steiner triple system on
#     7 points, i.e. a Fano plane; all Fano planes are equivalent under S_7, so one is fixed, and an exhaustive
#     backtracking search splits the other 28 triples into classes 1 and 2 with two of each in every pair clique.
# (2) kappa_m(J(7,3)) = 525/4: d = 5/8 on pairs of triples meeting in 2 or 0 points and 5/12 on pairs meeting
#     in 1 point is a metric with J - 2D positive semidefinite (a multiple of a projection), so its quadratic
#     mass is at most 1, and its edge sum is 210 * 5/8 = 525/4 (the cover by the 21 pair cliques gives the
#     matching upper bound 21 * 25/4).  Standard library, exact arithmetic.  Exits 1 if a check fails.
import itertools, sys
from fractions import Fraction as Fr

T = [frozenset(t) for t in itertools.combinations(range(7), 3)]
pairs = list(itertools.combinations(range(7), 2))
clique = {p: [i for i, t in enumerate(T) if set(p) <= t] for p in pairs}
fano = [frozenset(t) for t in [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]]
assert all(sum(set(p) <= f for f in fano) == 1 for p in pairs)
cls3 = {T.index(f) for f in fano}
rest = [i for i in range(35) if i not in cls3]
need = {p: [i for i in clique[p] if i not in cls3] for p in pairs}       # 4 triples each, two per class
assert all(len(v) == 4 for v in need.values())

assign = {}
def consistent():
    for p, idx in need.items():
        ones = sum(1 for i in idx if assign.get(i) == 1)
        twos = sum(1 for i in idx if assign.get(i) == 2)
        if ones > 2 or twos > 2:
            return False
    return True
solutions = 0
def search(k):
    global solutions
    if k == len(rest):
        solutions += 1
        return
    i = rest[k]
    for c in (1, 2):
        assign[i] = c
        if consistent():
            search(k + 1)
        del assign[i]
search(0)
print("maps giving every pair clique of J(7,3) the profile (2,2,1), class 3 = a fixed Fano plane:", solutions)
ok1 = solutions == 0

n = 35
D = [[Fr(0) if i == j else (Fr(5, 12) if len(T[i] & T[j]) == 1 else Fr(5, 8)) for j in range(n)] for i in range(n)]
metric = all(D[i][j] <= D[i][k] + D[k][j] for i in range(n) for j in range(n) for k in range(n))
M = [[1 - 2 * D[i][j] for j in range(n)] for i in range(n)]
M2 = [[sum(M[i][k] * M[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
tr = sum(M[i][i] for i in range(n))
c = M2[0][0] / M[0][0]
proj = all(M2[i][j] == c * M[i][j] for i in range(n) for j in range(n)) and c > 0
edges = [(i, j) for i, j in itertools.combinations(range(n), 2) if len(T[i] & T[j]) == 2]
esum = sum(D[i][j] for i, j in edges)
print("d is a metric:", metric, "; (J-2D)^2 = c(J-2D) with c =", c, "(so J-2D is PSD, rank", tr / c, ")")
print("number of edges:", len(edges), "; edge sum of d =", esum)
ok2 = metric and proj and len(edges) == 210 and esum == Fr(525, 4)
print("kappa_m(J(7,3)) = 525/4 certified:", ok2)
sys.exit(0 if (ok1 and ok2) else 1)
