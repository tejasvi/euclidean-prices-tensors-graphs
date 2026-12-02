"""Float pre-screen (NOT part of the proof): side-certificate values G = SIDE - FW at box centers, vectorized over
boxes, for one (side, s).  Same formulas as wcert.py (chart B in the cancellation-free form), with a grid adversary
(zeta x psi_j grid, psi_i at the two endpoints).  Used only to choose which rigorous certificate to attempt."""
import numpy as np
PI = np.pi


def _exc(r, c, mu):
    return r*(mu*r - 2*c)/(1 + np.sqrt(np.maximum(1 - 2*mu*r*c + (mu*r)**2, 0)))


def _sqx(r, c, nu):
    return r*(nu*r + 2*c)/(1 + np.sqrt(np.maximum(1 + 2*nu*r*c + (nu*r)**2, 0)))


def _tri(a, b, c):
    return np.sqrt(np.maximum(a*a + b*b - 2*a*b*c, 0))


def _sph_angle(a, b, c):
    sa, sb = np.sin(a), np.sin(b)
    den = np.where(np.abs(sa*sb) < 1e-12, 1e-12, sa*sb)
    return np.arccos(np.clip((np.cos(c) - np.cos(a)*np.cos(b))/den, -1, 1))


def side_values(C, chart, sidx, s, w, nz=9, npsi=9):
    """C: (n,5) centers [th12, th23, th13, sigma, nu].  Returns (n,) float G values (-inf if unusable/infeasible)."""
    a, b = w[1], w[2]
    t12, t23, t13, sg, nu = [C[:, k][:, None, None] for k in range(5)]
    r2, r3 = 1 - sg, sg
    if sidx == 0:
        th, tik, tjk, wi, wj, wk = t23, t12, t13, a, b, 1.0
        ri, rj = r2, r3
    elif sidx == 1:
        th, tik, tjk, wi, wj, wk = t12, t23, t13, a, 1.0, b
        ri, rk = r2, r3
    else:
        th, tik, tjk, wi, wj, wk = t13, t23, t12, b, 1.0, a
        ri, rk = r3, r2
    phi = s*th; rest = th - phi
    usable = (th < PI - 1e-9)
    with np.errstate(all='ignore'):
        if chart == 'F' or sidx == 0:
            if sidx == 0:
                rk = nu   # chart F far point r1 = lam (chart B: handled below)
            else:
                rj = nu
            den = ri*np.sin(phi) + rj*np.sin(rest)
            rho = ri*rj*np.sin(th)/np.where(den > 1e-12, den, 1.0)
            L = _tri(ri, rj, np.cos(th))
            Ls = np.where(L > 1e-12, L, 1.0)
            caj = (rj*np.cos(rest) - ri*np.cos(phi))/Ls; saj = (rj*np.sin(rest) + ri*np.sin(phi))/Ls
            Ri = _tri(rho, ri, np.cos(phi)); Rj = _tri(rho, rj, np.cos(rest))
            usable = usable & (den > 1e-12) & (L > 1e-12)
        else:
            mu = nu
            den = mu*ri*np.sin(phi) + np.sin(rest)
            rho = ri*np.sin(th)/np.where(den > 1e-12, den, 1.0)
            Ri = _tri(rho, ri, np.cos(phi))
            ej = _exc(rho, np.cos(rest), mu); nuj = mu/(1 + mu*ej)
            muL = 1 + mu*_exc(ri, np.cos(th), mu)
            caj = (np.cos(rest) - mu*ri*np.cos(phi))/muL; saj = (np.sin(rest) + mu*ri*np.sin(phi))/muL
            usable = usable & (den > 1e-12)
        usable = usable & (rho > 1e-7)
        # adversary range
        A = -(wi*np.cos(phi) + wj*np.cos(rest))/wk
        zlo = np.maximum(np.maximum(np.abs(tik - phi), np.abs(tjk - rest)), np.arccos(np.clip(A, -1, 1)))
        zhi = np.minimum(np.minimum(phi + tik, rest + tjk), PI)
        feas_box = (A >= -1) & (zlo <= zhi)
        u = np.linspace(0, 1, nz)[None, :, None]
        z = zlo + (np.maximum(zhi, zlo) - zlo)*u
        gj = np.where((tjk < PI - 1e-9) & (rest + z + tjk < 2*PI) & (z < PI - 1e-9), _sph_angle(rest, z, tjk), PI)
        gi = np.where((tik < PI - 1e-9) & (phi + z + tik < 2*PI) & (z < PI - 1e-9), _sph_angle(phi, z, tik), PI)
        ok = (PI - gi) <= gj + 1e-12
        v = np.linspace(0, 1, npsi)[None, None, :]
        lo = np.maximum(0, PI - gi); psj = lo + (gj - lo)*v
        cz, sz = np.cos(z), np.sin(z)
        if chart == 'F' or sidx != 0:
            h = np.sqrt(np.maximum(rho*rho + rk*rk - 2*rho*rk*cz, 1e-300))
            ca3 = (rk*cz - rho)/h; sa3 = rk*sz/h
        else:
            mu = nu
            eh = _exc(rho, cz, mu); muh = 1 + mu*eh
            ca3 = (cz - mu*rho)/muh; sa3 = sz/muh; nuh = mu/muh
        cj = caj*ca3 + saj*sa3*np.cos(psj)
        base = -caj*ca3; ss = saj*sa3
        ci1 = base + ss*np.cos(np.maximum(0, PI - psj)); ci2 = base + ss*np.cos(gi)
        if chart == 'F':
            FW = nu + a*r2 + b*r3
            def W(Ra, Rb, hh, c): return 0.5*(Ra + Rb + _tri(Ra, hh, -c) + _tri(Rb, hh, c))
            Wj = W(Ri, Rj, h, cj); Wi = np.minimum(W(Rj, Ri, h, ci1), W(Rj, Ri, h, ci2))
        elif sidx == 0:
            FW = a*r2 + b*r3
            def WB(Ra, Rb, c): return 0.5*(Ra + Rb + _sqx(Ra, c, nuh) + _sqx(Rb, -c, nuh)) + eh
            Wj = WB(Ri, Rj, cj); Wi = np.minimum(WB(Rj, Ri, ci1), WB(Rj, Ri, ci2))
        else:
            FW = a*r2 + b*r3
            def WjB(c): return 0.5*(Ri + _tri(Ri, h, -c) + _sqx(h, -c, nuj)) + ej
            def WiB(c): return 0.5*(Ri + _sqx(h, c, nuj) + _tri(Ri, h, c)) + ej
            Wj = WjB(cj); Wi = np.minimum(WiB(ci1), WiB(ci2))
        V = np.where(ok, np.maximum(Wi, Wj), np.inf) - FW
        val = V.reshape(len(C), -1).min(axis=1)
    usable = usable.reshape(len(C)); feas_box = feas_box.reshape(len(C))
    val = np.where(usable & np.isfinite(val), val, -np.inf)
    val = np.where(usable & ~feas_box, np.inf, val)     # no admissible link data at the center: very likely vacuous
    return val


