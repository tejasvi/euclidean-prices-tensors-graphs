"""Independent row-wise re-enumeration for general q (= 2n+1): all q x q count matrices with row sums a, column sums b,
every cyclic n x n window <= 4, E <= Emax (E counted row by row, wrap-around rows added at the end); orbits under the
profile-stabilising reflections (+ transpose if a == b) by explicit lex-min canonical forms; compare with a file
produced by c/cntcanonq.   usage: verify_matsq.py q Emax "a" "b" file"""
import itertools, sys
q = int(sys.argv[1]); n = (q - 1) // 2; Emax = int(sys.argv[2])
a = list(map(int, sys.argv[3].split())); b = list(map(int, sys.argv[4].split())); fn = sys.argv[5]
dq = lambda x, y: min((x - y) % q, (y - x) % q)
comps = {s: [c for c in itertools.product(range(min(4, s) + 1), repeat=q) if sum(c) == s] for s in set(a)}
def rowpairs(r1, r2, same):
    e = 0
    for k1 in range(q):
        if not r1[k1]: continue
        if same: e += r1[k1] * (r1[k1] - 1) // 2
        for k2 in range(q):
            if r2[k2] and (k2 > k1 if same else True) and dq(k1, k2) <= n - 1: e += r1[k1] * r2[k2]
    return e
def win_ok(rows_):   # rows_: list of n consecutive rows
    return all(sum(r[(k + t) % q] for r in rows_ for t in range(n)) <= 4 for k in range(q))
res = []
def dfs(j, rows, cs, E):
    if j == q:
        if cs != b: return
        for s in range(q - n + 1, q):           # windows wrapping around rows
            if not win_ok([rows[(s + t) % q] for t in range(n)]): return
        Ew = E
        for r1 in range(q):
            for r2 in range(r1 + 1, q):
                if r2 - r1 > n - 1 and dq(r1, r2) <= n - 1: Ew += rowpairs(rows[r1], rows[r2], False)
        if Ew <= Emax: res.append((Ew, tuple(x for r in rows for x in r)))
        return
    for r in comps[a[j]]:
        c2 = [cs[k] + r[k] for k in range(q)]
        if any(c2[k] > b[k] for k in range(q)): continue
        E2 = E + rowpairs(r, r, True) + sum(rowpairs(rows[i], r, False) for i in range(max(0, j - (n - 1)), j))
        if E2 > Emax: continue
        if j >= n - 1 and not win_ok(rows[j - (n - 1):] + [r]): continue
        # partial windows inside the first rows
        if j < n - 1 and not all(sum(rr[(k + t) % q] for rr in rows + [r] for t in range(n)) <= 4 for k in range(q)): continue
        dfs(j + 1, rows + [r], c2, E2)
dfs(0, [], [0] * q, 0)
def stab(p): return [m for m in ([((rr - j) % q) if f else ((j + rr) % q) for j in range(q)] for f in (0, 1) for rr in range(q)) if all(p[m[t]] == p[t] for t in range(q))]
G = [(t, r1, r2) for t in ([0, 1] if a == b else [0]) for r1 in stab(a) for r2 in stab(b)]
def act(g, M):
    t, r1, r2 = g; o = [0] * (q * q)
    for x in range(q):
        for y in range(q):
            if t: o[q * r2[y] + r1[x]] = M[q * x + y]
            else: o[q * r1[x] + r2[y]] = M[q * x + y]
    return tuple(o)
canon = set(min(act(g, M) for g in G) for _, M in res)
Eof = {M: E for E, M in res}
got = [tuple(map(int, l.split())) for l in open(fn) if l.strip()]
gotset = set(t[1:] for t in got)
print(f"all E<={Emax}: {len(res)}; canonical: {len(canon)}; file: {len(gotset)}; identical: {canon == gotset}; "
      f"E agree: {all(Eof[t[1:]] == t[0] for t in got if t[1:] in Eof)}")
