# L(Lambda(X)) for the second cubic graph of class two on ten vertices: two copies of K4 with one edge
# subdivided, joined by an edge between the two subdivision vertices.  Exhaustive over all 3^15 maps
# V(Lambda(X)) -> {1,2,3}; omega evaluated exactly (Fraction) on the distinct weight triples.
# Expected: L = 64/3, attained only at the permutations of (12,8,8); next value 169/8.  numpy for the enumeration.
import itertools, sys
import numpy as np
from fractions import Fraction as Fr

def k4_subdivided(off):
    # K4 on off+0..off+3 with the edge (off+0, off+1) subdivided by the vertex off+4
    E = [(off + a, off + b) for a, b in itertools.combinations(range(4), 2) if (a, b) != (0, 1)]
    return E + [(off + 0, off + 4), (off + 4, off + 1)]

XE = k4_subdivided(0) + k4_subdivided(5) + [(4, 9)]
deg = [sum(v in e for e in XE) for v in range(10)]
assert len(XE) == 15 and all(d == 3 for d in deg), (len(XE), deg)
# line graph
LE = [(i, j) for i, j in itertools.combinations(range(15), 2) if set(XE[i]) & set(XE[j])]
assert len(LE) == 30

def omega(x, y, z):
    a, b, c = sorted((x, y, z), reverse=True)
    if c > 0 and (a + b) * c > a * b:
        return Fr((x * y + y * z + z * x) ** 2, 4 * x * y * z)
    return Fr(a + b)

n = 15
codes = np.arange(3 ** n, dtype=np.int64)
digits = np.empty((n, codes.size), dtype=np.int8)
c = codes.copy()
for i in range(n):
    digits[i] = c % 3
    c //= 3
w = np.zeros((3, codes.size), dtype=np.int16)          # w12, w13, w23
pair_index = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 2, (2, 1): 2}
for (i, j) in LE:
    di, dj = digits[i], digits[j]
    for (a, b), k in pair_index.items():
        if a < b:
            w[k] += ((di == a) & (dj == b)) | ((di == b) & (dj == a))
triples = np.unique(w.T, axis=0)
vals = sorted(((omega(int(t[0]), int(t[1]), int(t[2])), tuple(int(v) for v in t)) for t in triples), reverse=True)
L = vals[0][0]
top = [t for v, t in vals if v == L]
nxt = next(v for v, t in vals if v < L)
print("cubic class-two graph (two subdivided K4 joined by an edge): degrees all 3:", all(d == 3 for d in deg))
print("distinct weight triples:", len(triples))
print("L(Lambda(X)) =", L, "; attained at", top, "; next value", nxt)
ok = (L == Fr(64, 3)) and sorted(top) == sorted({(12, 8, 8), (8, 12, 8), (8, 8, 12)}) and nxt == Fr(169, 8)
print("expected values (64/3 at the permutations of (12,8,8), next 169/8):", ok)
sys.exit(0 if ok else 1)
