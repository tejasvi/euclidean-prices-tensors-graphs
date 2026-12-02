"""Layer profiles used in the paper (run: python3 -I profiles.py).
A profile of an independent set P of coC_q^{x d} (q = 2n+1) in one coordinate is (a_j), a_j = #{x in P : x_i = j};
by the window bound every n cyclically consecutive entries sum to at most alpha_{d-1}.  Prints the number of profiles
and dihedral classes, the class representatives (small cases), and the maximum of F = sum_j a_j a_{j+n}."""
def profiles(q, n, N, cap):
    out = []
    def rec(pre):
        if len(pre) == q:
            if sum(pre) == N and all(sum(pre[(j + t) % q] for t in range(n)) <= cap for j in range(q)): out.append(tuple(pre))
            return
        s = sum(pre)
        if s > N or (len(pre) >= n and sum(pre[-n:]) > cap): return
        for v in range(0, min(cap, N - s) + 1): rec(pre + [v])
    rec([]); return out
def canon(a, q):
    return min(tuple(a[(r - j) % q] if f else a[(r + j) % q] for j in range(q)) for r in range(q) for f in (0, 1))
for (q, N, cap, label) in [(7, 18, 8, '4D, coC7, 18 points'), (9, 17, 8, '4D, coC9, 17 points'), (11, 17, 8, '4D, coC11, 17 points'),
                           (9, 33, 16, '5D, coC9, 33 points'), (9, 36, 16, '5D, coC9, 36 points')]:
    n = (q - 1) // 2; P = profiles(q, n, N, cap); C = sorted(set(canon(a, q) for a in P))
    F = max(sum(a[j] * a[(j + n) % q] for j in range(q)) for a in P)
    print(f"{label}: {len(P)} profiles, {len(C)} classes, max F = {F}")
    if len(C) <= 4: print("   classes:", C)
print("n>=5 counting bound 33-2n+(8-n)^2:", {n: 33 - 2 * n + (8 - n) ** 2 for n in range(4, 9)}, "(must be < 34 for n = 5..8)")
