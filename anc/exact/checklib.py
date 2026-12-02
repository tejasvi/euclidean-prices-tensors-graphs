"""Shared definitions for the certificate generator and the independent checker.

A certificate for one weight pair (a, b) and one radial chart ('B' or 'F') is a forest over the initial grid of
boxes (see `initial_boxes`).  It is stored as one byte per tree node in depth-first order:
    code 100 + k  : the box is bisected at the midpoint of coordinate k (k = 0..4); the lower half is visited first
    code 1        : the box is discarded by the first-variation feasibility test (`cert.infeasible`)
    code 2        : the box is certified by the D*/distance bound (`cert.Dstar_mv` >= 0)
    code 3 + 12*sidx + j : the box is certified by the side certificate on side `sidx` at link position S_LIST[j]
Box coordinates: (th12, th23, th13, sigma, nu), each an interval; see the paper, Section 6.
"""
import numpy as np
import cert   # the certificate library (interval arithmetic + certificates), file cert.py

PI = np.pi
S_LIST = [0.12, 0.2, 0.3, 0.38, 0.44, 0.5, 0.56, 0.62, 0.67, 0.72, 0.82, 0.9]
SIDE_MAXDEPTH = 7


def initial_boxes(a, b, n12=6, n23=8, n13=6, ns=4, nn=2, top=PI):
    """Initial grid.  The angle lower bounds are valid consequences of first variation at u1, u2, u3 (paper, Lemma 4.3),
    rounded outward."""
    import ia
    t12 = np.arccos(np.clip((b - 1)/a, -1, 1)); t13 = np.arccos(np.clip((a - 1)/b, -1, 1))
    t23 = np.arccos(np.clip(min((1 - a)/b, (1 - b)/a, 1.0), -1, 1))
    t12, t13, t23 = [ia._dn(np.array(x), 1e-12, 1e-12) for x in (t12, t13, t23)]
    g = lambda lo, k: np.linspace(lo, top, k + 1)
    G12, G23, G13, GS, GN = g(t12, n12), g(t23, n23), g(t13, n13), np.linspace(0, 1, ns + 1), np.linspace(0, 1, nn + 1)
    L = []
    for i in range(n12):
        for j in range(n23):
            for k in range(n13):
                for p in range(ns):
                    for q in range(nn):
                        L.append([G12[i], G12[i+1], G23[j], G23[j+1], G13[k], G13[k+1], GS[p], GS[p+1], GN[q], GN[q+1]])
    return np.array(L)


def bisect(box, k):
    lo = box.copy(); hi = box.copy()
    mid = 0.5*(box[2*k] + box[2*k+1])
    lo[2*k+1] = mid; hi[2*k] = mid
    return lo, hi


def verify(B, code, chart, w):
    """Vectorized verification of boxes B (n x 10) that all carry the same leaf code.  Returns a boolean array."""
    if code == 1:
        return cert.infeasible(B, w)
    if code == 2:
        return cert.Dstar_mv(B, chart, w) >= 0
    sidx, j = divmod(code - 3, 12)
    return cert.side_certify(B, chart, sidx, S_LIST[j], w, maxdepth=SIDE_MAXDEPTH)
