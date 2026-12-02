"""R51: exact rational certification tools.  [computer-assisted, rigorous] when all checks pass.

  Cexact(D)      C(d) = 2 max_{lam in simplex} lam^T D lam for a rational symmetric D: enumerate every support S,
                 solve the KKT system [D_S -1; 1^T 0][lam; v] = [0; 1] exactly; the global max over the simplex is
                 attained at a stationary point of the relative interior of some face whose KKT matrix is nonsingular
                 (if singular, the quadratic is constant along a line in the face and a boundary point of smaller
                 support has the same value), so max over nonsingular supports with lam >= 0 is exact.
  Lexact(w)      L(w) exactly: omega in the triangle regime is rational: (xy+yz+zx)^2/(4xyz); else max flattening.
  checks         triangle, Ptolemy, Berg-Nikolaev on all quadruples, exactly.
"""
import itertools
from fractions import Fraction as Fr


def rat(v, den=10 ** 12):
    return Fr(v).limit_denominator(den)


def solve_exact(A, b):
    """Gaussian elimination over Fractions; returns None if singular."""
    m = len(A)
    M = [list(A[i]) + [b[i]] for i in range(m)]
    for c in range(m):
        p = next((r for r in range(c, m) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(m):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[r][m] for r in range(m)]


def Cexact(D):
    n = len(D)
    best, bl = Fr(0), None
    for r in range(2, n + 1):
        for S in itertools.combinations(range(n), r):
            A = [[D[i][j] for j in S] + [Fr(-1)] for i in S] + [[Fr(1)] * r + [Fr(0)]]
            b = [Fr(0)] * r + [Fr(1)]
            sol = solve_exact(A, b)
            if sol is None:
                continue
            lam = sol[:r]
            if any(l < 0 for l in lam):
                continue
            v = sum(lam[a] * lam[c] * D[S[a]][S[c]] for a in range(r) for c in range(r))
            if v > best:
                full = [Fr(0)] * n
                for a, i in enumerate(S):
                    full[i] = lam[a]
                best, bl = v, full
    return 2 * best, bl


def kkt_check(D, lam):
    """returns (max_u (D lam)_u - v, v) : <= 0 means lam is a KKT point (necessary for a max)."""
    n = len(D)
    g = [sum(D[u][j] * lam[j] for j in range(n)) for u in range(n)]
    v = sum(lam[u] * g[u] for u in range(n))
    return max(gu - v for gu in g), v


def omega_exact(x, y, z):
    p, q, r = x * y, x * z, y * z
    s = p + q + r
    flat = max(x + y, x + z, y + z)
    if x * y * z > 0 and 2 * max(p, q, r) <= s:
        return s * s / (4 * x * y * z)
    return flat


def Lexact(n, w):
    """w: dict {(i,j): Fraction}.  Enumerates all <=3-block labelings."""
    best, arg = Fr(0), None
    for lab in itertools.product(range(3), repeat=n - 1):
        lab = (0,) + lab
        c = {(0, 1): Fr(0), (0, 2): Fr(0), (1, 2): Fr(0)}
        for (i, j), wt in w.items():
            a, b = sorted((lab[i], lab[j]))
            if a != b:
                c[(a, b)] += wt
        om = omega_exact(c[(0, 1)], c[(0, 2)], c[(1, 2)])
        if om > best:
            best, arg = om, lab
    return best, arg


def checks(D):
    n = len(D)
    out = dict(tri=None, ptol=None, bn=None)
    mt = None
    for i, j, k in itertools.permutations(range(n), 3):
        v = D[i][k] + D[k][j] - D[i][j]
        mt = v if mt is None or v < mt else mt
    mp, mb = None, None
    for a, b, c, d in itertools.combinations(range(n), 4):
        P = [D[a][b] * D[c][d], D[a][c] * D[b][d], D[a][d] * D[b][c]]
        S = [D[a][b] ** 2 + D[c][d] ** 2, D[a][c] ** 2 + D[b][d] ** 2, D[a][d] ** 2 + D[b][c] ** 2]
        for k in range(3):
            vp = sum(P) - 2 * P[k]
            vb = sum(S) - 2 * S[k]
            mp = vp if mp is None or vp < mp else mp
            mb = vb if mb is None or vb < mb else mb
    out.update(tri=mt, ptol=mp, bn=mb)
    return out
