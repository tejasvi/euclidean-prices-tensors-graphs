"""Per-count-matrix subproblem for an 18-packing in Z_7^4, vertex encoding.  Given the (x1,x2) count matrix M (row sums =
class profile a, column sums = class profile b), every vertex has fixed (x1,x2); unknown one-hot x3, x4.
Constraints: near pairs of M (cells within cyclic distance <= 2 in both coords, same cell included) must be far in x3 or
x4 (difference 3 or 4 mod 7); x3- and x4-profiles must be class profiles (every value >= 2, every 3-window <= 8);
implied window bounds: (x_i window, x_j window) <= 4 for (1,3),(1,4),(2,3),(2,4),(3,4); ((x1,x2) 3x3 window, x3 or x4
window) <= 2; strict lex order on (x3,x4) inside a cell.  usage: prof18_mv.py matfile start stride [maxcount]"""
import itertools, sys, time, os
Q = int(os.environ.get("Q", 7)); NN = (Q - 1) // 2
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import os
SYM = os.environ.get('NOSYM') != '1'; LB = int(os.environ.get('LB', 2)); CAP = int(os.environ.get('CAP', 4)); WCAP = int(os.environ.get('WCAP', 8))
matfile = sys.argv[1]; start = int(sys.argv[2]); stride = int(sys.argv[3]); maxc = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
def d7(x, y): d = (x - y) % Q; return min(d, Q - d)
WIN = [tuple((j + t) % Q for t in range(NN)) for j in range(Q)]
def solve_matrix(M):
    cells = [(j, k) for j in range(Q) for k in range(Q) for _ in range(M[Q * j + k])]
    N = len(cells); top = [0]; cl = []
    def new(): top[0] += 1; return top[0]
    X = [[[new() for t in range(Q)] for i in range(2)] for v in range(N)]   # X[v][0]=x3, X[v][1]=x4
    def card_atmost(lits, b):
        if len(lits) <= b: return
        enc = CardEnc.atmost(lits=lits, bound=b, top_id=top[0], encoding=EncType.seqcounter)
        cl.extend(enc.clauses); top[0] = max([top[0]] + [abs(l) for c in enc.clauses for l in c])
    def card_atleast(lits, b):
        enc = CardEnc.atleast(lits=lits, bound=b, top_id=top[0], encoding=EncType.seqcounter)
        cl.extend(enc.clauses); top[0] = max([top[0]] + [abs(l) for c in enc.clauses for l in c])
    for v in range(N):
        for i in range(2):
            cl.append(X[v][i][:]); cl.extend([-X[v][i][s], -X[v][i][t]] for s, t in itertools.combinations(range(Q), 2))
    for u, v in itertools.combinations(range(N), 2):
        (j1, k1), (j2, k2) = cells[u], cells[v]
        if d7(j1, j2) <= NN - 1 and d7(k1, k2) <= NN - 1:
            cs = []
            for i in range(2):
                c = new(); cs.append(c)
                for t in range(Q): cl.append([-c, -X[u][i][t], X[v][i][(t + NN) % Q], X[v][i][(t + NN + 1) % Q]])
            cl.append(cs)
    for i in range(2):
        for t in range(Q):
            if LB > 0: card_atleast([X[v][i][t] for v in range(N)], LB)
            card_atmost([X[v][i][t] for v in range(N)], CAP)
        for W in WIN: card_atmost([X[v][i][t] for v in range(N) for t in W], WCAP)
    # (x1 or x2 window) x (x3 or x4 window) <= 4
    for c in range(2):
        for W in WIN:
            vs = [v for v in range(N) if cells[v][c] in W]
            for i in range(2):
                for W2 in WIN: card_atmost([X[v][i][t] for v in vs for t in W2], 4)
    # ((x1,x2) 3x3 window) x (x3 or x4 window) <= 2
    for W in WIN:
        for Wb in WIN:
            vs = [v for v in range(N) if cells[v][0] in W and cells[v][1] in Wb]
            if len(vs) <= 2: continue
            for i in range(2):
                for W2 in WIN: card_atmost([X[v][i][t] for v in vs for t in W2], 2)
    # (x3 window, x4 window) <= 4
    for W3 in WIN:
        for W4 in WIN:
            zs = []
            for v in range(N):
                z = new(); zs.append(z)
                for t3 in W3:
                    for t4 in W4: cl.append([-X[v][0][t3], -X[v][1][t4], z])
            card_atmost(zs, 4)
    # strict lex (x3, x4) inside a cell
    for v in range(N - 1):
        w = v + 1
        if cells[v] != cells[w]: continue
        for t in range(Q): cl.append([-X[w][0][t]] + [X[v][0][s] for s in range(t + 1)])
        e = new()
        for t in range(Q): cl.append([-X[v][0][t], -X[w][0][t], e])
        for t in range(Q): cl.append([-e, -X[w][1][t]] + [X[v][1][s] for s in range(t)])
    # symmetry of (x3,x4) (translations, x3->-x3, x4->-x4, swap) preserves every constraint above:
    # vertex 0 (lex-first of its cell) := (0,0); then a singleton-cell vertex u near vertex 0 is far from (0,0),
    # and the stabiliser of (0,0) (order 8) lets us take its value in {(3,0),(3,1),(3,2),(3,3)}.
    if SYM:
        cl.append([X[0][0][0]]); cl.append([X[0][1][0]])
        from collections import Counter
        cc = Counter(cells)
        for u in range(1, N):
            (j1, k1), (j2, k2) = cells[0], cells[u]
            if cc[cells[u]] == 1 and cells[u] != cells[0] and d7(j1, j2) <= NN - 1 and d7(k1, k2) <= NN - 1:
                cl.append([X[u][0][NN]]); cl.append([X[u][1][t] for t in range(NN + 1)])
                break
    with Solver(name='cadical195', bootstrap_with=cl) as s:
        if not s.solve(): return None
        m = set(l for l in s.get_model() if l > 0)
        return [(cells[v][0], cells[v][1]) + tuple(next(t for t in range(Q) if X[v][i][t] in m) for i in range(2)) for v in range(N)]
lines = open(matfile).read().split('\n')
t0 = time.time(); done = 0; nsat = 0; tbuild = 0
for idx in range(start, len(lines), stride):
    if not lines[idx].strip() or done >= maxc: continue
    vals = list(map(int, lines[idx].split())); M = vals[1:]
    P = solve_matrix(M); done += 1
    if P is not None:
        ok = len(set(P)) == len(P) and all(any((a - b) % Q in (NN, NN + 1) for a, b in zip(p, r)) for p, r in itertools.combinations(P, 2))
        print("FOUND", len(P), "verified" if ok else "VERIFY-FAILED", "line", idx, P, flush=True); nsat += 1
    if done % 500 == 0: print(f"progress {done} done, last line {idx}, {time.time() - t0:.0f}s", flush=True)
print(f"END {matfile} start={start} stride={stride} done={done} found={nsat} time={time.time() - t0:.1f}s", flush=True)
