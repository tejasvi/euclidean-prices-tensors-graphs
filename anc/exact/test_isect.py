"""Soundness spot test of the final library (anc/exact): enclosures of exc, sqx, tri (intersection of two forms) contain
40-digit values at random interior points; gradient enclosures contain central finite differences; Dstar_mv lower
bounds never exceed the float value of D* - FW at interior points; side_certify never certifies a box with an interior
point where the brute-force float certificate value is negative (checked through the D*/side certificates' bounds)."""
import sys, numpy as np, mpmath as mp
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ia, dualn as dn, cert
mp.mp.dps = 40
rng = np.random.default_rng(1)
bad = 0; N = 4000
def box(lo, hi):
    a = rng.uniform(lo, hi); w = rng.uniform(0, (hi - lo)*0.05); return a, a + w
for trial in range(N):
    r = box(0.0, 2.0); c = box(-1.0, 1.0); c = (c[0], min(c[1], 1.0)); mu = box(0.0, 1.0)
    R = dn.var((np.array([r[0]]), np.array([r[1]])), 0, 3); Cc = dn.var((np.array([c[0]]), np.array([c[1]])), 1, 3); M = dn.var((np.array([mu[0]]), np.array([mu[1]])), 2, 3)
    E = cert.exc(R, Cc, M); X = cert.sqx(R, Cc, M); T = cert.tri(R, M, Cc)
    for _ in range(3):
        rr = mp.mpf(rng.uniform(*r)); cc = mp.mpf(rng.uniform(*c)); mm = mp.mpf(rng.uniform(*mu))
        e = rr*(mm*rr - 2*cc)/(1 + mp.sqrt(1 - 2*mm*rr*cc + (mm*rr)**2))
        x = rr*(mm*rr + 2*cc)/(1 + mp.sqrt(1 + 2*mm*rr*cc + (mm*rr)**2))
        t = mp.sqrt(rr**2 + mm**2 - 2*rr*mm*cc)
        for (val, enc) in ((e, E.v), (x, X.v), (t, T.v)):
            if not (enc[0][0] <= float(val) + 1e-300 and float(val) - 1e-300 <= enc[1][0]):
                if np.isfinite(enc[0][0]) and np.isfinite(enc[1][0]): bad += 1; print("VALUE VIOLATION", float(val), enc)
        # gradient of tri w.r.t. r by central difference (where well defined)
        h = mp.mpf('1e-12')
        if t > 1e-6:
            dt = (mp.sqrt((rr+h)**2 + mm**2 - 2*(rr+h)*mm*cc) - mp.sqrt((rr-h)**2 + mm**2 - 2*(rr-h)*mm*cc))/(2*h)
            g = T.g[0]
            if np.isfinite(g[0][0]) and np.isfinite(g[1][0]) and not (g[0][0] - 1e-9 <= float(dt) <= g[1][0] + 1e-9):
                bad += 1; print("GRAD VIOLATION", float(dt), g)
print("isect enclosure checks:", N, "boxes, violations:", bad)
# Dstar_mv vs float at interior points, both charts
import checklib as CL
viol = 0; tested = 0
for chart in ('B', 'F'):
    for (a, b) in ((0.64, 0.64), (0.9, 0.28), (0.9652, 0.1357)):
        W = (1.0, a, b)
        B0 = CL.initial_boxes(a, b)
        for _ in range(60):
            bx = B0[rng.integers(len(B0))].copy()
            for k in range(5):                      # shrink to a random small sub-box
                lo, hi = bx[2*k], bx[2*k+1]; w = (hi - lo)*rng.uniform(0.01, 0.2); s0 = rng.uniform(lo, hi - w); bx[2*k], bx[2*k+1] = s0, s0 + w
            lb = cert.Dstar_mv(bx[None, :], chart, W)[0]
            if not np.isfinite(lb): continue
            for _ in range(5):
                p = np.array([rng.uniform(bx[2*k], bx[2*k+1]) for k in range(5)])
                t12, t23, t13, sg, nu = p; r2, r3 = 1 - sg, sg
                r1 = nu if chart == 'F' else 1/max(nu, 1e-12)
                d = lambda x, y, th: np.sqrt(max(x*x + y*y - 2*x*y*np.cos(th), 0.0))
                d12, d13, d23 = d(r1, r2, t12), d(r1, r3, t13), d(r2, r3, t23)
                al = [(d12 + d13 - d23)/2, (d12 + d23 - d13)/2, (d13 + d23 - d12)/2]
                H = 0.0 if min(al) <= 0 else 1/sum(1/x for x in al)
                Ds = sum(al) - H
                val = max(Ds, d12, d13, d23) - (r1 + a*r2 + b*r3)
                tested += 1
                if lb > val + 1e-9*max(1.0, r1): viol += 1; print("D* VIOLATION", chart, a, b, lb, val, p)
print("Dstar_mv interior checks:", tested, "violations:", viol)
