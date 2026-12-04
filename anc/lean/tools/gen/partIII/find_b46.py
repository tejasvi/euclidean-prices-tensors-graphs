"""Find mu : {0,1}^6 -> {1..4}^6 with Zhu's conditions (i), (ii) for n = 4, k = 6 (B(4^6) good), by SAT (pysat/CaDiCaL).
usage: find_b46.py [OUTDIR]  (default: current directory)
Writes OUTDIR/b46_mu.txt: 64 lines, line c (class c = sum c_i 2^i) = mu_{c,0} .. mu_{c,5}; verifies the skeleton."""
import itertools, sys, os
OUTDIR = sys.argv[1] if len(sys.argv) > 1 else '.'
from pysat.solvers import Solver
n, k = 4, 6
K = 1 << k
top = [0]
def new():
    top[0] += 1; return top[0]
M = [[[new() for v in range(n + 1)] for i in range(k)] for c in range(K)]
cl = []
for c in range(K):
    for i in range(k):
        cl.append([M[c][i][v] for v in range(1, n + 1)])
        cl += [[-M[c][i][a], -M[c][i][b]] for a, b in itertools.combinations(range(1, n + 1), 2)]
        cl.append([-M[c][i][0]])
    cl.append([M[c][i][n] for i in range(k)])
for c, d in itertools.combinations(range(K), 2):
    es = []
    for i in range(k):
        if not ((c ^ d) >> i) & 1: continue
        e = new(); es.append(e)
        for a in range(1, n + 1):
            cl.append([-e, -M[c][i][a]] + [M[d][i][b] for b in range(1, n + 1) if a + b in (n, n + 1)])
    cl.append(es)
s = Solver(name='cadical195', bootstrap_with=cl)
assert s.solve(), "UNSAT?"
m = set(l for l in s.get_model() if l > 0)
mu = [[next(v for v in range(1, n + 1) if M[c][i][v] in m) for i in range(k)] for c in range(K)]
# verify (i), (ii) and the skeleton
assert all(n in mu[c] for c in range(K))
for c, d in itertools.combinations(range(K), 2):
    assert any(((c ^ d) >> i) & 1 and mu[c][i] + mu[d][i] in (n, n + 1) for i in range(k))
S = [tuple(2 * mu[c][i] if not (c >> i) & 1 else 2 * n + 1 - 2 * mu[c][i] for i in range(k)) for c in range(K)]
assert len(set(S)) == K
assert all(any(x in (1, 2 * n) for x in p) and all(1 <= x <= 2 * n for x in p) for p in S)
assert all(any(abs(a - b) == 1 for a, b in zip(p, r)) for p, r in itertools.combinations(S, 2))
open(os.path.join(OUTDIR, 'b46_mu.txt'), 'w').write('\n'.join(' '.join(map(str, r)) for r in mu) + '\n')
open(os.path.join(OUTDIR, 'b46_skeleton.txt'), 'w').write('\n'.join(' '.join(map(str, p)) for p in S) + '\n')
print("found and verified; skeleton of B(4^6) with", len(S), "points")
