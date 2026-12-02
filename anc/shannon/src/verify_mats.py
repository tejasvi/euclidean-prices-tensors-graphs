"""Independent check of c/cntcanonE output for one profile pair (a,b):
(1) enumerate ALL 7x7 count matrices (row sums a, column sums b, every cyclic 3x3 window <= 4) by a row-wise DFS;
(2) count orbits under the symmetry group (row/col profile-stabilising reflections, transpose if a == b) by Burnside
    and by explicit lex-min canonical forms;  (3) recompute E and compare with the kept list (E <= 76)."""
import itertools, sys
a = list(map(int, sys.argv[1].split())); b = list(map(int, sys.argv[2].split())); kept_file = sys.argv[3]
def comps(s):
    return [c for c in itertools.product(range(5), repeat=7) if sum(c) == s]
R = {s: comps(s) for s in set(a)}
def win_ok_rows(r0, r1, r2):
    for k in range(7):
        if sum(r[(k + d) % 7] for r in (r0, r1, r2) for d in range(3)) > 4: return False
    return True
mats = []
def dfs(j, rows, colsum):
    if j == 7:
        if colsum == b and win_ok_rows(rows[5], rows[6], rows[0]) and win_ok_rows(rows[6], rows[0], rows[1]):
            mats.append(tuple(x for r in rows for x in r))
        return
    for r in R[a[j]]:
        cs = [colsum[k] + r[k] for k in range(7)]
        if any(cs[k] > b[k] for k in range(7)): continue
        if j >= 2 and not win_ok_rows(rows[j - 2], rows[j - 1], r): continue
        if j == 1:
            # quick 2-row window prune: two rows inside a 3x3 window already <= 4
            if any(sum(rr[(k + d) % 7] for rr in (rows[0], r) for d in range(3)) > 4 for k in range(7)): continue
        dfs(j + 1, rows + [r], cs)
dfs(0, [], [0] * 7)
print("all matrices:", len(mats))
def stab(p):
    out = []
    for f in (0, 1):
        for r in range(7):
            m = [((r - j) % 7) if f else ((j + r) % 7) for j in range(7)]
            if all(p[m[j]] == p[j] for j in range(7)): out.append(m)
    return out
rs, cs_ = stab(a), stab(b); same = a == b
G = []
for t in ([0, 1] if same else [0]):
    for rm in rs:
        for cm in cs_:
            G.append((t, rm, cm))
def act(g, M):
    t, rm, cm = g; out = [0] * 49
    for j in range(7):
        for k in range(7):
            jj, kk = rm[j], cm[k]
            if t: out[7 * kk + jj] = M[7 * j + k]
            else: out[7 * jj + kk] = M[7 * j + k]
    return tuple(out)
S = set(mats)
fix = sum(sum(1 for M in mats if act(g, M) == M) for g in G)
print("group order", len(G), "Burnside orbits:", fix / len(G))
canon = set(min(act(g, M) for g in G) for M in mats)
print("canonical forms:", len(canon))
def E(M):
    d7 = lambda x, y: min((x - y) % 7, (y - x) % 7)
    e = 0
    cells = [(c // 7, c % 7) for c in range(49)]
    for c1 in range(49):
        if not M[c1]: continue
        e += M[c1] * (M[c1] - 1) // 2
        for c2 in range(c1 + 1, 49):
            if M[c2] and d7(cells[c1][0], cells[c2][0]) <= 2 and d7(cells[c1][1], cells[c2][1]) <= 2: e += M[c1] * M[c2]
    return e
want = set(M for M in canon if E(M) <= 76)
got = set(tuple(map(int, l.split()))[1:] for l in open(kept_file) if l.strip())
gotE = [tuple(map(int, l.split())) for l in open(kept_file) if l.strip()]
print("independent kept:", len(want), " file kept:", len(got), " identical sets:", want == got,
      " E values agree:", all(E(t[1:]) == t[0] for t in gotE[:5000]))
