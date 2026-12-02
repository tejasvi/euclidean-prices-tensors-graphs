"""3D analogue of the 4D profile cube: 9 cubes of side 3 in Z_7^3, layer counts fixed to (2,1,1,2,1,1,1) in all 3
directions (the only profile class).  UNSAT <=> alpha(coC7^{x3}) <= 8."""
import itertools, sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
D = 3; prof = [2, 1, 1, 2, 1, 1, 1]
V = list(itertools.product(range(7), repeat=D)); id_ = {v: i + 1 for i, v in enumerate(V)}
offs = [d for d in itertools.product((0, 1, 2, 5, 6), repeat=D) if any(d)]
cl = []
for v in V:
    for d in offs:
        w = tuple((x + y) % 7 for x, y in zip(v, d))
        if id_[v] < id_[w]: cl.append([-id_[v], -id_[w]])
top = len(V)
for i in range(D):
    for j in range(7):
        enc = CardEnc.equals(lits=[id_[v] for v in V if v[i] == j], bound=prof[j], top_id=top, encoding=EncType.totalizer)
        cl += enc.clauses; top = max([top] + [abs(l) for c in enc.clauses for l in c])
t0 = time.time()
with Solver(name='cadical195', bootstrap_with=cl) as s:
    r = s.solve()
print("3D profile case:", "SAT" if r else "UNSAT", "%.1fs" % (time.time() - t0), flush=True)
