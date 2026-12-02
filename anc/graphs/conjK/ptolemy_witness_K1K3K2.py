"""Exact check of a Ptolemaic (not CAT(0)) witness for K1v(K3+K2): sum_E d > (49/8) C(d).

Vertices: apex 0, K2 = {1,5}, K3 = {2,3,4}.  The 6x6 rational distance matrix below was obtained by
rationalising a numerical maximiser of the Ptolemy relaxation.  This script checks in exact arithmetic:
  - every triangle inequality and every Ptolemy inequality d_ac d_bd <= d_ab d_cd + d_ad d_bc;
  - C(d) = 2 max_lambda lambda^T D lambda exactly (r51_exact.Cexact: all supports, exact KKT);
  - sum_E d > (49/8) C(d).
It also reports the smallest Berg-Nikolaev quadrilateral value (r51_exact.checks), which is negative:
the witness satisfies Ptolemy but is not a CAT(0) configuration.  So Ptolemy rows alone cannot prove
sum_E d <= L C(d) for this graph; the box certificate in cbar/certs uses additional CAT(0) rows.
Run: python3 ptolemy_witness_K1K3K2.py
"""
import os, sys, itertools
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r51_exact import Cexact, checks

ROWS = [
    "0 1 682336179/850321501 748356847/932595889 786402339/980007860 694727921/694727930",
    "1 0 168926319/336148831 280846759/558860869 216429719/430676508 72225033/115328669",
    "682336179/850321501 168926319/336148831 0 677423334/839941817 345348595/428200083 463716005/922754938",
    "748356847/932595889 280846759/558860869 677423334/839941817 0 660357177/818781374 191096220/380265029",
    "786402339/980007860 216429719/430676508 345348595/428200083 660357177/818781374 0 109412233/217720927",
    "694727921/694727930 72225033/115328669 463716005/922754938 191096220/380265029 109412233/217720927 0",
]
D = [[Fr(x) for x in r.split()] for r in ROWS]
n = 6
if not all(D[i][j] == D[j][i] for i in range(n) for j in range(n)):
    print('FAILED: matrix not symmetric'); sys.exit(1)
E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)]
L = Fr(49, 8)
tri = min(D[i][k] + D[k][j] - D[i][j] for i, j, k in itertools.permutations(range(n), 3))
ptol = min(D[a][b] * D[c][d] + D[a][d] * D[b][c] - D[a][c] * D[b][d]
           for a, b, c, d in itertools.permutations(range(n), 4))
C, lam = Cexact(D)
s = sum(D[u][v] for u, v in E)
ch = checks(D)
print("triangle inequalities: min slack", float(tri), ">= 0:", tri >= 0)
print("Ptolemy inequalities (all quadruples, all labellings): min slack %.3e" % float(ptol), ">= 0:", ptol >= 0)
print("sum_E d =", float(s), "; C(d) exact =", float(C), "; ratio =", float(s / C))
print("ratio > L = 49/8:", s / C > L)
print("smallest Berg-Nikolaev value: %.4f (negative => not CAT(0))" % float(ch["bn"]))
ok = tri >= 0 and ptol >= 0 and s / C > L
print("VERIFIED" if ok else "FAILED")
sys.exit(0 if ok else 1)
