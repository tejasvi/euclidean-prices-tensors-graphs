"""B(n^k) goodness in mu-form with stronger symmetry breaking (case split on the sorted mu of class 0, which is chosen
lex-minimal among all classes' sorted mu-vectors: valid since XOR-translations move any class to 0 and coordinate
permutations sort it).  B(n^k) good <=> exists mu: {0,1}^k -> [n]^k, (i) every mu_c contains n, (ii) every c != d has i
with c_i != d_i and mu_{c,i} + mu_{d,i} in {n, n+1}.   Packing view: corners 0 and x_c = ((-1)^{c_i} mu_{c,i}) in Z_{2n+1}^k.
usage: goodbox_mu2.py n k "s_1 .. s_k" [timeout_s]    (s sorted ascending, contains n)"""
import itertools, sys, time, threading
from pysat.solvers import Solver
from pysat.card import ITotalizer
n, k = int(sys.argv[1]), int(sys.argv[2]); s = list(map(int, sys.argv[3].split())); TL = float(sys.argv[4]) if len(sys.argv) > 4 else 3600
assert len(s) == k and s == sorted(s) and n in s
K = 1 << k; top = [0]
def new(): top[0] += 1; return top[0]
M = [[[new() for v in range(n + 1)] for i in range(k)] for c in range(K)]     # M[c][i][v], v = 1..n used
cl = []
for c in range(K):
    for i in range(k):
        cl.append([M[c][i][v] for v in range(1, n + 1)]); cl += [[-M[c][i][a], -M[c][i][b]] for a, b in itertools.combinations(range(1, n + 1), 2)]
        cl.append([-M[c][i][0]])
    cl.append([M[c][i][n] for i in range(k)])                               # (i)
for c, d in itertools.combinations(range(K), 2):                             # (ii)
    es = []
    for i in range(k):
        if not ((c ^ d) >> i) & 1: continue
        e = new(); es.append(e)
        for a in range(1, n + 1):
            cl.append([-e, -M[c][i][a]] + [M[d][i][b] for b in range(1, n + 1) if a + b in (n, n + 1)])
    cl.append(es)
for i in range(k): cl.append([M[0][i][s[i]]])                                # class 0 fixed to s
import os
for spec in [t for t in os.environ.get('FIX', '').split(';') if t]:          # sub-cube: class:coord:value units
    c_, i_, v_ = map(int, spec.split(':')); cl.append([M[c_][i_][v_]])
cnt_s = [s.count(v) for v in range(n + 1)]
for c in range(1, K):                                                        # sorted(mu_c) >=lex s
    rhs = {}
    for v in range(1, n):
        t = ITotalizer(lits=[M[c][i][v] for i in range(k)], ubound=k, top_id=top[0]); cl += t.cnf.clauses; top[0] = max(top[0], t.top_id); rhs[v] = t.rhs
    # lex on counts: (N_1, N_2, ..., N_{n-1}) <=lex (cnt_s[1], ...); prefix-equal flags via 'N_v >= cnt' upward literals
    prefix = []   # literals meaning N_u >= cnt_s[u] for earlier u (with N_u <= cnt_s[u] enforced under the prefix)
    for v in range(1, n):
        cv = cnt_s[v]
        # under prefix: N_v <= cv   i.e. not (N_v >= cv+1)
        if cv + 1 <= k: cl.append([-p for p in prefix] + [-rhs[v][cv]])
        if cv == 0: continue                                   # N_v >= 0 always true: prefix unchanged
        prefix = prefix + [rhs[v][cv - 1]]
if os.environ.get('DUMP'):                                                    # write DIMACS and exit
    with open(os.environ['DUMP'], 'w') as fh:
        fh.write(f"p cnf {top[0]} {len(cl)}\n")
        for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
    raise SystemExit
s_ = Solver(name='cadical195', bootstrap_with=cl)
timer = threading.Timer(TL, lambda: s_.interrupt()); timer.start()
t0 = time.time(); r = s_.solve_limited(expect_interrupt=True); timer.cancel(); dt = time.time() - t0
if r:
    m = set(l for l in s_.get_model() if l > 0)
    mu = [[next(v for v in range(1, n + 1) if M[c][i][v] in m) for i in range(k)] for c in range(K)]
    P = [(0,) * k] + [tuple((mu[c][i] if not (c >> i) & 1 else -mu[c][i]) % (2 * n + 1) for i in range(k)) for c in range(K)]
    q = 2 * n + 1
    ok = len(set(P)) == len(P) and all(any((a - b) % q in (n, n + 1) for a, b in zip(p, w)) for p, w in itertools.combinations(P, 2))
    print(f"B({n}^{k}) case {s} FIX={os.environ.get('FIX','')}: GOOD ({dt:.1f}s) packing verified={ok}:", " ".join("(" + ",".join(map(str, p)) + ")" for p in P), flush=True)
else:
    print(f"B({n}^{k}) case {s} FIX={os.environ.get('FIX','')}: {'NOT GOOD' if r is False else 'UNKNOWN'} ({dt:.1f}s, vars={top[0]}, clauses={len(cl)})", flush=True)
