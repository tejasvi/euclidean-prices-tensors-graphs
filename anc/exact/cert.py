"""Rigorous (interval) certificates for the EXACT-RANK REGION problem: weights w = (1, a, b), show

        delta_T(p1,p2,p3) >= r1 + a r2 + b r3

at every cone configuration whose apex is the weighted Fermat point (interior case of the weighted reduction).

Configuration: tangent cone over the CAT(1) space of directions, p_i = r_i u_i, th_ij = min(d(u_i,u_j), pi).
Box columns: 0,1 th12 | 2,3 th23 | 4,5 th13 | 6,7 sigma | 8,9 nu,   with r2 = 1 - sigma, r3 = sigma.
  chart 'B' (Busemann): nu = mu = 1/r1 in [0,1].  Every quantity involving p1 is written as an excess over r1 in
            rationalized (cancellation-free) form, so mu = 0 (p1 at infinity: first-order problem) is included.
  chart 'F' (finite):   nu = lam = r1 in [0,1].  Plain formulas.
Certificates (valid lower bounds for delta in every spectral cone):
  D*   [N, Prop 8.1], with a mean-value form in all 5 coordinates.
  SIDE two-step blow-up at the point y of side [p_i,p_j] with link position phi = s*th_ij; the link data at y
       (zeta = capped link distance to u_k, angles psi_i, psi_j) is chosen by an adversary within necessary
       conditions: triangle inequalities, WEIGHTED first variation at the apex (w_i cos phi + w_j cos(th-phi) +
       w_k cos zeta <= 0), psi_i + psi_j >= pi, CAT(1) angle comparison where applicable.  Radial mean-value form.
G := certificate - (r1 + a r2 + b r3)   (chart B: both sides minus r1).  A box is certified when G >= 0 on it.
"""
import numpy as np, sys
import ia
import dualn as dn
PI = np.pi
PI_UP = ia.PI_UP


def angles(B):
    return (B[:, 0], B[:, 1]), (B[:, 2], B[:, 3]), (B[:, 4], B[:, 5])


def ones(n): return ia.I(np.ones(n))


# ------------------------------------------------------------------ feasibility: weighted first variation at apex
def infeasible(B, w, nphi=13):
    """True where every configuration of the box violates a necessary weighted first-variation condition."""
    T12, T23, T13 = angles(B)
    w1, w2, w3 = w
    n = len(B)
    C = ia.cos_0pi
    bad = np.zeros(n, bool)
    for (wk, wi, tki, wj, tkj) in [(w1, w2, T12, w3, T13), (w2, w1, T12, w3, T23), (w3, w1, T13, w2, T23)]:
        e = ia.add(ia.scal(wk, ones(n)), ia.add(ia.scal(wi, C(tki)), ia.scal(wj, C(tkj))))
        bad |= e[0] > 0
    for (tij, tik, tjk, wi, wj, wk) in [(T12, T13, T23, w1, w2, w3), (T23, T12, T13, w2, w3, w1),
                                        (T13, T12, T23, w1, w3, w2)]:
        ok = tij[1] < PI
        for s in np.linspace(0.02, 0.98, nphi):
            phi = ia.scal(s, tij); rest = ia.scal(1 - s, tij)
            m = ia.imin(ia.imin(ia.add(phi, tik), ia.add(rest, tjk)), ia.I(np.full(n, PI)))
            e = ia.add(ia.add(ia.scal(wi, C(phi)), ia.scal(wj, C(rest))), ia.scal(wk, C(m)))
            bad |= ok & (e[0] > 0)
    return bad


# ------------------------------------------------------------------ stable building blocks (duals)
def _exc_cf(r, c, mu):
    """d(x, p1) - R for |x| = r, cos(angle(x,u1)) = c, R = 1/mu:  r (mu r - 2c) / (1 + sqrt(1 - 2 mu r c + mu^2 r^2))."""
    n = len(r.v[0]); nv = len(r.g); one = dn.const(ones(n), nv)
    num = dn.mul(r, dn.sub(dn.mul(mu, r), dn.scal(2.0, c)))
    mr = dn.mul(mu, r)
    inner = dn.add(dn.sq(dn.sub(one, mr)), dn.scal(2.0, dn.mul(mr, dn.sub(one, c))))   # (1-mu r)^2 + 2 mu r (1-c) >= 0
    inner = dn.D((np.maximum(inner.v[0], 0.0), np.maximum(inner.v[1], 0.0)), inner.g)
    den = dn.addc(dn.sqrt(inner), ones(n))
    return dn.div(num, den)


def _sqx_cf(r, c, nu):
    """sqrt(r^2 + h^2 + 2 r h c) - h with nu = 1/h:  r (nu r + 2c) / (1 + sqrt(1 + 2 nu r c + nu^2 r^2))."""
    n = len(r.v[0]); nv = len(r.g); one = dn.const(ones(n), nv)
    num = dn.mul(r, dn.add(dn.mul(nu, r), dn.scal(2.0, c)))
    nr = dn.mul(nu, r)
    inner = dn.add(dn.sq(dn.sub(one, nr)), dn.scal(2.0, dn.mul(nr, dn.add(one, c))))   # (1-nu r)^2 + 2 nu r (1+c) >= 0
    inner = dn.D((np.maximum(inner.v[0], 0.0), np.maximum(inner.v[1], 0.0)), inner.g)
    den = dn.addc(dn.sqrt(inner), ones(n))
    return dn.div(num, den)


def _tri_cf(ra, rb, c):
    """sqrt(ra^2 + rb^2 - 2 ra rb c)"""
    one = dn.const(ones(len(ra.v[0])), len(ra.g))
    x = dn.add(dn.sq(dn.sub(ra, rb)), dn.scal(2.0, dn.mul(dn.mul(ra, rb), dn.sub(one, c))))   # (ra-rb)^2 + 2 ra rb (1-c)
    x = dn.D((np.maximum(x.v[0], 0.0), np.maximum(x.v[1], 0.0)), x.g)
    return dn.sqrt(x)


def _sqx_plain(r, c, nu):
    """sqrt(r^2 + h^2 + 2 r h c) - h = r (nu r + 2c) / (1 + sqrt(1 + 2 nu r c + nu^2 r^2)), plain radicand, clipped at 0."""
    n = len(r.v[0]); one = dn.const(ones(n), len(r.g))
    num = dn.mul(r, dn.add(dn.mul(nu, r), dn.scal(2.0, c)))
    inner = dn.add(dn.add(one, dn.scal(2.0, dn.mul(dn.mul(nu, r), c))), dn.sq(dn.mul(nu, r)))
    inner = dn.D((np.maximum(inner.v[0], 0.0), np.maximum(inner.v[1], 0.0)), inner.g)
    return dn.div(num, dn.addc(dn.sqrt(inner), ones(n)))


def _isect(x, y):
    """Intersection of two valid enclosures of the same function: value and every gradient component.
    NaN in one enclosure is ignored (fmax/fmin); an empty intersection, impossible for valid enclosures, gives NaN."""
    lo = np.fmax(x.v[0], y.v[0]); hi = np.fmin(x.v[1], y.v[1])
    bad = lo > hi
    v = (np.where(bad, np.nan, lo), np.where(bad, np.nan, hi))
    g = []
    for a, b in zip(x.g, y.g):
        gl = np.fmax(a[0], b[0]); gh = np.fmin(a[1], b[1]); gb = gl > gh
        g.append((np.where(gb, np.nan, gl), np.where(gb, np.nan, gh)))
    return dn.D(v, g)


def exc(r, c, mu):
    """d(x, p1) - R: intersection of the cancellation-free and the plain enclosures."""
    return _isect(_exc_cf(r, c, mu), _exc_plain(r, c, mu))


def sqx(r, c, nu):
    """sqrt(r^2 + h^2 + 2 r h c) - h: intersection of the cancellation-free and the plain enclosures."""
    return _isect(_sqx_cf(r, c, nu), _sqx_plain(r, c, nu))


def tri(ra, rb, c):
    """sqrt(ra^2 + rb^2 - 2 ra rb c): intersection of the cancellation-free and the plain enclosures."""
    return _isect(_tri_cf(ra, rb, c), _tri_plain(ra, rb, c))


def Wfull(Ra, Rb, h, c):
    t1 = tri(Ra, h, dn.neg(c)); t2 = tri(Rb, h, c)
    return dn.scal(0.5, dn.add(dn.add(Ra, Rb), dn.add(t1, t2)))


# ------------------------------------------------------------------ D* with mean-value form (5 variables)
def _dstar_G(chart, T12, T23, T13, S, NU, a, b, n):
    one = ones(n)
    r2 = dn.addc(dn.neg(S), one); r3 = S
    c12, c13, c23 = dn.cos(T12), dn.cos(T13), dn.cos(T23)
    d23 = tri(r2, r3, c23)
    if chart == 'B':
        e12 = exc(r2, c12, NU); e13 = exc(r3, c13, NU)
        k1 = dn.scal(0.5, dn.sub(dn.add(e12, e13), d23))
        a2 = dn.scal(0.5, dn.add(dn.sub(e12, e13), d23)); a3 = dn.scal(0.5, dn.add(dn.sub(e13, e12), d23))
        den1 = dn.addc(dn.mul(NU, k1), one)
        good = (den1.v[0] > 1e-12) & (a2.v[1] > 1e-12) & (a3.v[1] > 1e-12)
        clip0 = lambda d: dn.D((np.maximum(d.v[0], 1e-300), np.maximum(d.v[1], 1e-300)), d.g)   # true arms >= 0
        a2m, a3m, den1m = dn.mask_pos(clip0(a2), good), dn.mask_pos(clip0(a3), good), dn.mask_pos(den1, good)
        # clamped-derivative D*: grad(D*-R) = q1 grad k1 + q2 grad a2 + q3 grad a3 + (H/(1+mu k1))^2 grad mu,
        # q_m = 1 - (H/alpha_m)^2 in [0,1]  (H <= min alpha, alpha_1 = (1+mu k1)/mu)
        Iv = lambda d: d.v
        inv = ia.add(ia.add(ia.div_pos(Iv(NU), Iv(den1m)), ia.recip_pos(Iv(a2m))), ia.recip_pos(Iv(a3m)))
        good &= inv[0] > 0
        Hv = ia.recip_pos((np.where(inv[0] > 0, inv[0], 1.0), np.where(inv[0] > 0, inv[1], 1.0)))
        r1 = ia.clip(ia.div_pos(ia.mul(Hv, Iv(NU)), Iv(den1m)), 0.0, 1.0)
        r2_ = ia.clip(ia.div_pos(Hv, Iv(a2m)), 0.0, 1.0); r3_ = ia.clip(ia.div_pos(Hv, Iv(a3m)), 0.0, 1.0)
        q1 = ia.sub(ia.I(np.ones(n)), ia.sq(r1)); q2 = ia.sub(ia.I(np.ones(n)), ia.sq(r2_)); q3 = ia.sub(ia.I(np.ones(n)), ia.sq(r3_))
        cmu = ia.sq(ia.div_pos(Hv, Iv(den1m)))
        val = ia.sub(ia.scal(0.5, ia.add(ia.add(e12.v, e13.v), d23.v)), Hv)
        grads = []
        for k in range(len(S.g)):
            gk = ia.add(ia.add(ia.mul(q1, k1.g[k]), ia.mul(q2, a2.g[k])), ia.add(ia.mul(q3, a3.g[k]), ia.mul(cmu, NU.g[k])))
            grads.append(gk)
        Dm = dn.D(val, grads)                                                 # D* - R
        FW = dn.add(dn.scal(a, r2), dn.scal(b, r3))                          # FW - R
        triv = [dn.sub(e12, FW), dn.sub(e13, FW)]                            # d_1j - R - (FW - R)
    else:
        d12 = tri(NU, r2, c12); d13 = tri(NU, r3, c13)
        a1 = dn.scal(0.5, dn.sub(dn.add(d12, d13), d23))
        a2 = dn.scal(0.5, dn.sub(dn.add(d12, d23), d13)); a3 = dn.scal(0.5, dn.sub(dn.add(d13, d23), d12))
        good = (a1.v[1] > 1e-12) & (a2.v[1] > 1e-12) & (a3.v[1] > 1e-12)
        clip0 = lambda d: dn.D((np.maximum(d.v[0], 1e-300), np.maximum(d.v[1], 1e-300)), d.g)   # true arms >= 0
        a1m, a2m, a3m = dn.mask_pos(clip0(a1), good), dn.mask_pos(clip0(a2), good), dn.mask_pos(clip0(a3), good)
        Iv = lambda d: d.v
        inv = ia.add(ia.add(ia.recip_pos(Iv(a1m)), ia.recip_pos(Iv(a2m))), ia.recip_pos(Iv(a3m)))
        Hv = ia.recip_pos(inv)
        qs = [ia.sub(ia.I(np.ones(n)), ia.sq(ia.clip(ia.div_pos(Hv, Iv(am)), 0.0, 1.0))) for am in (a1m, a2m, a3m)]
        val = ia.sub(ia.scal(0.5, ia.add(ia.add(d12.v, d13.v), d23.v)), Hv)
        grads = []
        for k in range(len(S.g)):
            grads.append(ia.add(ia.add(ia.mul(qs[0], a1.g[k]), ia.mul(qs[1], a2.g[k])), ia.mul(qs[2], a3.g[k])))
        Dm = dn.D(val, grads)
        FW = dn.add(NU, dn.add(dn.scal(a, r2), dn.scal(b, r3)))
        triv = [dn.sub(d12, FW), dn.sub(d13, FW), dn.sub(d23, FW)]
    return dn.sub(Dm, FW), good, triv


def Dstar_mv(B, chart, w):
    """max of three valid lower bounds: clamped-derivative D*, and D* with cancellation-free or plain radicands."""
    return np.maximum(np.maximum(_Dstar_mv4(B, chart, w), _Dstar_mv3(B, chart, w)), _Dstar_mv2(B, chart, w))


def _Dstar_mv4(B, chart, w):
    """Rigorous lower bound of G = D* - FW over each box (mean-value form); -inf where unusable."""
    n = len(B); a, b = w[1], w[2]
    c = 0.5*(B[:, 0::2] + B[:, 1::2])
    rad = ia._up(np.maximum(c - B[:, 0::2], B[:, 1::2] - c))      # half-widths about the rounded centre, rounded up
    V = lambda k, ctr: dn.var(ia.I(c[:, k]) if ctr else (B[:, 2*k], B[:, 2*k+1]), k, 5)
    Gc, goodc, Tc = _dstar_G(chart, V(0, 1), V(1, 1), V(2, 1), V(3, 1), V(4, 1), a, b, n)
    Gb, goodb, Tb = _dstar_G(chart, V(0, 0), V(1, 0), V(2, 0), V(3, 0), V(4, 0), a, b, n)
    def mvlb(dc, db):
        loss = np.zeros(n)
        for k in range(5):
            gk = db.g[k]
            loss = ia._up(loss + ia._up(np.maximum(np.abs(gk[0]), np.abs(gk[1]))*rad[:, k]))
        out = ia._dn(dc.v[0] - loss)
        out = np.where(np.isfinite(out), out, -np.inf)
        return np.maximum(out, np.where(np.isfinite(db.v[0]), db.v[0], -np.inf))   # also plain enclosure
    best = np.where(goodc & goodb, mvlb(Gc, Gb), -np.inf)
    for dc, db in zip(Tc, Tb):       # trivial bounds delta >= d_ij (always valid; sqrt derivative guarded)
        okd = db.v[0] > 1e-9
        best = np.maximum(best, np.where(okd, mvlb(dc, db), np.where(np.isfinite(db.v[0]), db.v[0], -np.inf)))
    return best


def _dstar_G3(chart, T12, T23, T13, S, NU, a, b, n):
    one = ones(n)
    r2 = dn.addc(dn.neg(S), one); r3 = S
    c12, c13, c23 = dn.cos(T12), dn.cos(T13), dn.cos(T23)
    d23 = tri(r2, r3, c23)
    if chart == 'B':
        e12 = exc(r2, c12, NU); e13 = exc(r3, c13, NU)
        k1 = dn.scal(0.5, dn.sub(dn.add(e12, e13), d23))
        a2 = dn.scal(0.5, dn.add(dn.sub(e12, e13), d23)); a3 = dn.scal(0.5, dn.add(dn.sub(e13, e12), d23))
        den1 = dn.addc(dn.mul(NU, k1), one)
        good = (a2.v[0] > 1e-12) & (a3.v[0] > 1e-12) & (den1.v[0] > 1e-12)
        a2m, a3m, den1m = dn.mask_pos(a2, good), dn.mask_pos(a3, good), dn.mask_pos(den1, good)
        inv = dn.add(dn.add(dn.div(NU, den1m), dn.div(dn.const(one, len(S.g)), a2m)),
                     dn.div(dn.const(one, len(S.g)), a3m))
        H = dn.div(dn.const(one, len(S.g)), inv)
        Dm = dn.sub(dn.scal(0.5, dn.add(dn.add(e12, e13), d23)), H)        # D* - R
        FW = dn.add(dn.scal(a, r2), dn.scal(b, r3))                          # FW - R
        triv = [dn.sub(e12, FW), dn.sub(e13, FW)]                            # d_1j - R - (FW - R)
    else:
        d12 = tri(NU, r2, c12); d13 = tri(NU, r3, c13)
        a1 = dn.scal(0.5, dn.sub(dn.add(d12, d13), d23))
        a2 = dn.scal(0.5, dn.sub(dn.add(d12, d23), d13)); a3 = dn.scal(0.5, dn.sub(dn.add(d13, d23), d12))
        good = (a1.v[0] > 1e-12) & (a2.v[0] > 1e-12) & (a3.v[0] > 1e-12)
        a1m, a2m, a3m = dn.mask_pos(a1, good), dn.mask_pos(a2, good), dn.mask_pos(a3, good)
        o = dn.const(one, len(S.g))
        inv = dn.add(dn.add(dn.div(o, a1m), dn.div(o, a2m)), dn.div(o, a3m))
        H = dn.div(o, inv)
        Dm = dn.sub(dn.scal(0.5, dn.add(dn.add(d12, d13), d23)), H)
        FW = dn.add(NU, dn.add(dn.scal(a, r2), dn.scal(b, r3)))
        triv = [dn.sub(d12, FW), dn.sub(d13, FW), dn.sub(d23, FW)]
    return dn.sub(Dm, FW), good, triv


def _Dstar_mv3(B, chart, w):
    """Rigorous lower bound of G = D* - FW over each box (mean-value form); -inf where unusable."""
    n = len(B); a, b = w[1], w[2]
    c = 0.5*(B[:, 0::2] + B[:, 1::2])
    rad = ia._up(np.maximum(c - B[:, 0::2], B[:, 1::2] - c))      # half-widths about the rounded centre, rounded up
    V = lambda k, ctr: dn.var(ia.I(c[:, k]) if ctr else (B[:, 2*k], B[:, 2*k+1]), k, 5)
    Gc, goodc, Tc = _dstar_G3(chart, V(0, 1), V(1, 1), V(2, 1), V(3, 1), V(4, 1), a, b, n)
    Gb, goodb, Tb = _dstar_G3(chart, V(0, 0), V(1, 0), V(2, 0), V(3, 0), V(4, 0), a, b, n)
    def mvlb(dc, db):
        loss = np.zeros(n)
        for k in range(5):
            gk = db.g[k]
            loss = ia._up(loss + ia._up(np.maximum(np.abs(gk[0]), np.abs(gk[1]))*rad[:, k]))
        out = ia._dn(dc.v[0] - loss)
        out = np.where(np.isfinite(out), out, -np.inf)
        return np.maximum(out, np.where(np.isfinite(db.v[0]), db.v[0], -np.inf))   # also plain enclosure
    best = np.where(goodc & goodb, mvlb(Gc, Gb), -np.inf)
    for dc, db in zip(Tc, Tb):       # trivial bounds delta >= d_ij (always valid; sqrt derivative guarded)
        okd = db.v[0] > 1e-9
        best = np.maximum(best, np.where(okd, mvlb(dc, db), np.where(np.isfinite(db.v[0]), db.v[0], -np.inf)))
    return best


# ------------------------------------------------------------------ D* with plain law-of-cosines radicands
# Same bound as _dstar_G3, with the radicands written as x^2 + y^2 - 2xyc (no cancellation-free rewriting).  Both
# forms are valid interval enclosures of the same quantities; on some large boxes of chart B this one is tighter.
def _exc_plain(r, c, mu):
    """d(x, p1) - R = r (mu r - 2c) / (1 + sqrt(1 - 2 mu r c + mu^2 r^2)), radicand in plain form, clipped at 0."""
    one = dn.const(ones(len(r.v[0])), len(r.g))
    num = dn.mul(r, dn.sub(dn.mul(mu, r), dn.scal(2.0, c)))
    inner = dn.add(dn.sub(one, dn.scal(2.0, dn.mul(dn.mul(mu, r), c))), dn.sq(dn.mul(mu, r)))
    inner = dn.D((np.maximum(inner.v[0], 0.0), np.maximum(inner.v[1], 0.0)), inner.g)
    return dn.div(num, dn.addc(dn.sqrt(inner), ones(len(r.v[0]))))


def _tri_plain(ra, rb, c):
    """sqrt(ra^2 + rb^2 - 2 ra rb c), radicand in plain form, clipped at 0."""
    x = dn.sub(dn.add(dn.sq(ra), dn.sq(rb)), dn.scal(2.0, dn.mul(dn.mul(ra, rb), c)))
    x = dn.D((np.maximum(x.v[0], 0.0), np.maximum(x.v[1], 0.0)), x.g)
    return dn.sqrt(x)


def _dstar_G2(chart, T12, T23, T13, S, NU, a, b, n):
    one = ones(n)
    r2 = dn.addc(dn.neg(S), one); r3 = S
    c12, c13, c23 = dn.cos(T12), dn.cos(T13), dn.cos(T23)
    d23 = _tri_plain(r2, r3, c23)
    if chart == 'B':
        e12 = _exc_plain(r2, c12, NU); e13 = _exc_plain(r3, c13, NU)
        k1 = dn.scal(0.5, dn.sub(dn.add(e12, e13), d23))
        a2 = dn.scal(0.5, dn.add(dn.sub(e12, e13), d23)); a3 = dn.scal(0.5, dn.add(dn.sub(e13, e12), d23))
        den1 = dn.addc(dn.mul(NU, k1), one)
        good = (a2.v[0] > 1e-12) & (a3.v[0] > 1e-12) & (den1.v[0] > 1e-12)
        a2m, a3m, den1m = dn.mask_pos(a2, good), dn.mask_pos(a3, good), dn.mask_pos(den1, good)
        inv = dn.add(dn.add(dn.div(NU, den1m), dn.div(dn.const(one, len(S.g)), a2m)),
                     dn.div(dn.const(one, len(S.g)), a3m))
        H = dn.div(dn.const(one, len(S.g)), inv)
        Dm = dn.sub(dn.scal(0.5, dn.add(dn.add(e12, e13), d23)), H)        # D* - R
        FW = dn.add(dn.scal(a, r2), dn.scal(b, r3))                          # FW - R
        triv = [dn.sub(e12, FW), dn.sub(e13, FW)]
    else:
        d12 = _tri_plain(NU, r2, c12); d13 = _tri_plain(NU, r3, c13)
        a1 = dn.scal(0.5, dn.sub(dn.add(d12, d13), d23))
        a2 = dn.scal(0.5, dn.sub(dn.add(d12, d23), d13)); a3 = dn.scal(0.5, dn.sub(dn.add(d13, d23), d12))
        good = (a1.v[0] > 1e-12) & (a2.v[0] > 1e-12) & (a3.v[0] > 1e-12)
        a1m, a2m, a3m = dn.mask_pos(a1, good), dn.mask_pos(a2, good), dn.mask_pos(a3, good)
        o = dn.const(one, len(S.g))
        inv = dn.add(dn.add(dn.div(o, a1m), dn.div(o, a2m)), dn.div(o, a3m))
        H = dn.div(o, inv)
        Dm = dn.sub(dn.scal(0.5, dn.add(dn.add(d12, d13), d23)), H)
        FW = dn.add(NU, dn.add(dn.scal(a, r2), dn.scal(b, r3)))
        triv = [dn.sub(d12, FW), dn.sub(d13, FW), dn.sub(d23, FW)]
    return dn.sub(Dm, FW), good, triv


def _Dstar_mv2(B, chart, w):
    """Rigorous lower bound of G = D* - FW over each box (mean-value form); -inf where unusable."""
    n = len(B); a, b = w[1], w[2]
    c = 0.5*(B[:, 0::2] + B[:, 1::2])
    rad = ia._up(np.maximum(c - B[:, 0::2], B[:, 1::2] - c))      # half-widths about the rounded centre, rounded up
    V = lambda k, ctr: dn.var(ia.I(c[:, k]) if ctr else (B[:, 2*k], B[:, 2*k+1]), k, 5)
    Gc, goodc, Tc = _dstar_G2(chart, V(0, 1), V(1, 1), V(2, 1), V(3, 1), V(4, 1), a, b, n)
    Gb, goodb, Tb = _dstar_G2(chart, V(0, 0), V(1, 0), V(2, 0), V(3, 0), V(4, 0), a, b, n)
    def mvlb(dc, db):
        loss = np.zeros(n)
        for k in range(5):
            gk = db.g[k]
            loss = ia._up(loss + ia._up(np.maximum(np.abs(gk[0]), np.abs(gk[1]))*rad[:, k]))
        out = ia._dn(dc.v[0] - loss)
        out = np.where(np.isfinite(out), out, -np.inf)
        return np.maximum(out, np.where(np.isfinite(db.v[0]), db.v[0], -np.inf))   # also plain enclosure
    best = np.where(goodc & goodb, mvlb(Gc, Gb), -np.inf)
    for dc, db in zip(Tc, Tb):       # trivial bounds delta >= d_ij (always valid; sqrt derivative guarded)
        okd = db.v[0] > 1e-9
        best = np.maximum(best, np.where(okd, mvlb(dc, db), np.where(np.isfinite(db.v[0]), db.v[0], -np.inf)))
    return best



# ------------------------------------------------------------------ side certificate
def comparison_angle_up(l1, l2, l3, l3_ok):
    """Upper bound of the spherical comparison angle opposite l3 (sides l1,l2 at the vertex); pi where the
    comparison is not available (perimeter may reach 2pi, l3 possibly capped, or degenerate)."""
    per_hi = l1[1] + l2[1] + l3[1]
    valid = l3_ok & (per_hi < 2*PI - 1e-9) & (l1[0] > 1e-9) & (l2[0] > 1e-9) & (l1[1] < PI - 1e-9) & (l2[1] < PI - 1e-9)
    num = ia.sub(ia.cos_0pi(l3), ia.mul(ia.cos_0pi(l1), ia.cos_0pi(l2)))
    den = ia.mul(ia.sin_0pi(l1), ia.sin_0pi(l2))
    den = (np.where(valid, den[0], 1.0), np.where(valid, den[1], 1.0))
    q = ia.div_pos(num, den)
    g = ia.arccos(ia.clip(q, -1, 1))
    return np.where(valid, g[1], PI_UP)


SIDES = {0: dict(name='23'), 1: dict(name='12'), 2: dict(name='13')}


def side_setup(B, sidx, w):
    T12, T23, T13 = angles(B)
    a, b = w[1], w[2]
    if sidx == 0:   # side [p2,p3], i=2 (link angle 0), j=3, far k=1
        return T23, T12, T13, a, b, 1.0
    if sidx == 1:   # side [p2,p1], i=2, j=1, far k=3
        return T12, T23, T13, a, 1.0, b
    return T13, T23, T12, b, 1.0, a   # side [p3,p1], i=3, j=1, far k=2


def _geom(chart, sidx, tij, s, S, NU, n):
    """radial- and arc-angle-dependent geometry (duals, NV=3: sigma, nu, theta_ij) of the side point at s*theta_ij."""
    one = ones(n); nv = 3
    r2 = dn.addc(dn.neg(S), one); r3 = S
    T = tij                                   # dual (variable 2)
    phi = dn.scal(s, T); rest = dn.scal(1 - s, T)
    sT, cT = dn.sin(T), dn.cos(T)
    sp, cp = dn.sin(phi), dn.cos(phi)
    sr, cr = dn.sin(rest), dn.cos(rest)
    G = {}
    if sidx == 0:
        ri, rj = r2, r3
        rk = NU
    elif sidx == 1:
        ri, rj, rk = r2, NU, r3
    else:
        ri, rj, rk = r3, NU, r2
    if chart == 'F' or sidx == 0:
        den = dn.add(dn.mul(ri, sp), dn.mul(rj, sr))
        good = den.v[0] > 1e-9
        rho = dn.div(dn.mul(dn.mul(ri, rj), sT), dn.mask_pos(den, good))
        L = tri(ri, rj, cT)
        good &= L.v[0] > 1e-9
        Lm = dn.mask_pos(L, good)
        caj = dn.div(dn.sub(dn.mul(rj, cr), dn.mul(ri, cp)), Lm)
        saj = dn.div(dn.add(dn.mul(rj, sr), dn.mul(ri, sp)), Lm)
        Ri = tri(rho, ri, cp); Rj = tri(rho, rj, cr)
        G.update(rho=rho, Ri=Ri, Rj=Rj, caj=caj, saj=saj, rk=rk, good=good)
    else:
        mu = NU
        den = dn.add(dn.mul(dn.mul(mu, ri), sp), sr)
        good = den.v[0] > 1e-9
        rho = dn.div(dn.mul(ri, sT), dn.mask_pos(den, good))
        Ri = tri(rho, ri, cp)
        ej = exc(rho, cr, mu)
        dj = dn.addc(dn.mul(mu, ej), one)
        good &= dj.v[0] > 1e-9
        nuj = dn.div(mu, dn.mask_pos(dj, good))
        eL = exc(ri, cT, mu)
        muL = dn.addc(dn.mul(mu, eL), one)
        good &= muL.v[0] > 1e-9
        muLm = dn.mask_pos(muL, good)
        caj = dn.div(dn.sub(cr, dn.mul(dn.mul(mu, ri), cp)), muLm)
        saj = dn.div(dn.add(sr, dn.mul(dn.mul(mu, ri), sp)), muLm)
        G.update(rho=rho, Ri=Ri, ej=ej, nuj=nuj, caj=caj, saj=saj, rk=rk, good=good)
    G['FW'] = (dn.add(dn.scal(w_glob[1], r2), dn.scal(w_glob[2], r3)) if chart == 'B'
               else dn.add(NU, dn.add(dn.scal(w_glob[1], r2), dn.scal(w_glob[2], r3))))
    return G


w_glob = None


def _W_pieces(chart, sidx, G, cz, sz, cpj, cpi1, cpi2, NU, want_low=False):
    """G-values (W - FW) for the three adversary pieces: (Wj at psi_j interval, Wi at the two psi_i endpoints).
    cz, sz, cpj, cpi1, cpi2 are interval constants.  Returns three duals and a validity mask."""
    nv = 3; K = lambda x: dn.const(x, nv)
    n = len(cz[0])
    one = ones(n)
    rho, caj, saj = G['rho'], G['caj'], G['saj']
    eh = None; ej = G.get('ej')
    if chart == 'F' or sidx != 0:
        rk = G['rk']
        h = tri(rho, rk, K(cz))
        good = h.v[0] > 1e-9
        hm = dn.mask_pos(h, good)
        ca3 = dn.div(dn.sub(dn.mul(rk, K(cz)), rho), hm); sa3 = dn.div(dn.mul(rk, K(sz)), hm)
    else:
        mu = NU
        eh = exc(rho, K(cz), mu)                       # h - R
        muh = dn.addc(dn.mul(mu, eh), one)             # mu h
        good = muh.v[0] > 1e-9
        muhm = dn.mask_pos(muh, good)
        ca3 = dn.div(dn.sub(K(cz), dn.mul(mu, rho)), muhm); sa3 = dn.div(K(sz), muhm)
        nuh = dn.div(mu, muhm)
    cj = dn.add(dn.mul(caj, ca3), dn.mul(dn.mul(saj, sa3), K(cpj)))
    base = dn.neg(dn.mul(caj, ca3)); ss = dn.mul(saj, sa3)
    ci1 = dn.add(base, dn.mul(ss, K(cpi1))); ci2 = dn.add(base, dn.mul(ss, K(cpi2)))
    FW = G['FW']
    if chart == 'F' or (chart == 'B' and False):
        Ri, Rj = G['Ri'], G['Rj']
        Wj = Wfull(Ri, Rj, h, cj); Wi1 = Wfull(Rj, Ri, h, ci1); Wi2 = Wfull(Rj, Ri, h, ci2)
    elif sidx == 0:      # chart B, far point p1:  W - R = 1/2[Ri + Rj + sqx(Ra,c,nuh) + sqx(Rb,-c,nuh)] + eh
        Ri, Rj = G['Ri'], G['Rj']
        def WB(Ra, Rb, c):
            return dn.add(dn.scal(0.5, dn.add(dn.add(Ra, Rb), dn.add(sqx(Ra, c, nuh), sqx(Rb, dn.neg(c), nuh)))), eh)
        Wj = WB(Ri, Rj, cj); Wi1 = WB(Rj, Ri, ci1); Wi2 = WB(Rj, Ri, ci2)
    else:                # chart B, far endpoint p_j = p1 (R_j = R + ej), finite far point p_k
        Ri, ej, nuj = G['Ri'], G['ej'], G['nuj']
        def WjB(c):      # W(Ri, Rj, h, c) - R = 1/2[Ri + tri(Ri,h,-c) + sqx(h,-c,nuj)] + ej
            return dn.add(dn.scal(0.5, dn.add(dn.add(Ri, tri(Ri, h, dn.neg(c))), sqx(h, dn.neg(c), nuj))), ej)
        def WiB(c):      # W(Rj, Ri, h, c) - R = 1/2[Ri + sqx(h,c,nuj) + tri(Ri,h,c)] + ej
            return dn.add(dn.scal(0.5, dn.add(dn.add(Ri, sqx(h, c, nuj)), tri(Ri, h, c))), ej)
        Wj = WjB(cj); Wi1 = WiB(ci1); Wi2 = WiB(ci2)
    out = [dn.sub(Wj, FW), dn.sub(Wi1, FW), dn.sub(Wi2, FW), good]
    if not want_low:
        return out
    # ---- low-corner bounds: W increasing in its three lengths (and, chart B, in mu at fixed excesses), concave in c
    FWhi = FW.v[1]
    mulo = NU.v[0] if chart == 'B' else None
    def lowW(kind, c):
        lo = None
        for cc in (c.v[0], c.v[1]):
            C = ia.I(np.clip(cc, -1, 1))
            if chart == 'F':
                Ra, Rb, H = (ia.I(Ri.v[0]), ia.I(Rj.v[0]), ia.I(h.v[0])) if kind == 'j' else (ia.I(Rj.v[0]), ia.I(Ri.v[0]), ia.I(h.v[0]))
                O = ia.I(np.ones(len(C[0])))
                t1 = ia.sqrt(ia.add(ia.sq(ia.sub(Ra, H)), ia.scal(2.0, ia.mul(ia.mul(Ra, H), ia.add(O, C)))))
                t2 = ia.sqrt(ia.add(ia.sq(ia.sub(Rb, H)), ia.scal(2.0, ia.mul(ia.mul(Rb, H), ia.sub(O, C)))))
                val = ia.scal(0.5, ia.add(ia.add(Ra, Rb), ia.add(t1, t2)))
            elif sidx == 0:
                MU = ia.I(mulo); EH = ia.I(eh.v[0])
                dd = ia.add(ia.I(np.ones(len(mulo))), ia.mul(MU, EH)); okd = dd[0] > 1e-12
                NUH = ia.div_pos(MU, (np.where(okd, dd[0], 1.0), np.where(okd, dd[1], 1.0)))
                Ra, Rb = (ia.I(Ri.v[0]), ia.I(Rj.v[0])) if kind == 'j' else (ia.I(Rj.v[0]), ia.I(Ri.v[0]))
                def sqxI(r, cI):
                    num = ia.mul(r, ia.add(ia.mul(NUH, r), ia.scal(2.0, cI)))
                    O1 = ia.I(np.ones(len(mulo))); nr = ia.mul(NUH, r)
                    inner = ia.add(ia.sq(ia.sub(O1, nr)), ia.scal(2.0, ia.mul(nr, ia.add(O1, cI))))
                    return ia.div_pos(num, ia.add(ia.sqrt(inner), ia.I(np.ones(len(mulo)))))
                val = ia.add(ia.scal(0.5, ia.add(ia.add(Ra, Rb), ia.add(sqxI(Ra, C), sqxI(Rb, ia.neg(C))))), EH)
            else:
                MU = ia.I(mulo); EJ = ia.I(ej.v[0]); RI = ia.I(Ri.v[0]); H = ia.I(h.v[0])
                dd = ia.add(ia.I(np.ones(len(mulo))), ia.mul(MU, EJ)); okd = dd[0] > 1e-12
                NUJ = ia.div_pos(MU, (np.where(okd, dd[0], 1.0), np.where(okd, dd[1], 1.0)))
                def sqxI(r, cI):
                    num = ia.mul(r, ia.add(ia.mul(NUJ, r), ia.scal(2.0, cI)))
                    O1 = ia.I(np.ones(len(mulo))); nr = ia.mul(NUJ, r)
                    inner = ia.add(ia.sq(ia.sub(O1, nr)), ia.scal(2.0, ia.mul(nr, ia.add(O1, cI))))
                    return ia.div_pos(num, ia.add(ia.sqrt(inner), ia.I(np.ones(len(mulo)))))
                if kind == 'j':   # W(Ri, R+ej, h, c) - R = 1/2[Ri + sqrt(Ri^2+h^2+2Ri h c) + sqx(h,-c,nuj)] + ej
                    O = ia.I(np.ones(len(C[0])))
                    t1 = ia.sqrt(ia.add(ia.sq(ia.sub(RI, H)), ia.scal(2.0, ia.mul(ia.mul(RI, H), ia.add(O, C)))))
                    val = ia.add(ia.scal(0.5, ia.add(ia.add(RI, t1), sqxI(H, ia.neg(C)))), EJ)
                else:             # W(R+ej, Ri, h, c) - R = 1/2[Ri + sqx(h,c,nuj) + sqrt(Ri^2+h^2-2Ri h c)] + ej
                    O = ia.I(np.ones(len(C[0])))
                    t2 = ia.sqrt(ia.add(ia.sq(ia.sub(RI, H)), ia.scal(2.0, ia.mul(ia.mul(RI, H), ia.sub(O, C)))))
                    val = ia.add(ia.scal(0.5, ia.add(ia.add(RI, sqxI(H, C)), t2)), EJ)
            v0 = val[0] if chart == 'F' else np.where(okd, val[0], -np.inf)
            lo = v0 if lo is None else np.minimum(lo, v0)
        res = ia._dn(lo - FWhi)
        return np.where(np.isfinite(res), res, -np.inf)
    out.append((lowW('j', cj), lowW('i', ci1), lowW('i', ci2)))
    return out


def side_certify(B, chart, sidx, s, w, nz0=6, np0=12, maxdepth=7, maxpieces=4000, off=0.0):
    """True where G = SIDE - FW >= 0 is certified on the whole box (radial mean-value form)."""
    global w_glob
    w_glob = w
    n = len(B)
    tij, tik, tjk, wi, wj, wk = side_setup(B, sidx, w)
    usable = tij[1] < PI - 1e-9
    phi = ia.scal(s, tij); rest = ia.scal(1 - s, tij)
    # ---- adversary range for zeta (angles only)
    lb1 = ia.iabs(ia.sub(tik, phi)); lb2 = ia.iabs(ia.sub(tjk, rest))
    A = ia.scal(-1.0/wk, ia.add(ia.scal(wi, ia.cos_0pi(phi)), ia.scal(wj, ia.cos_0pi(rest))))
    infeas_fv = A[1] < -1.0
    lb3 = ia._dn(np.arccos(np.clip(A[1], -1, 1)), 1e-13, 1e-15)
    Zlo = np.maximum(np.maximum(lb1[0], lb2[0]), lb3)
    Zhi = np.minimum(np.minimum(ia.add(phi, tik)[1], ia.add(rest, tjk)[1]), PI_UP)
    empty = ((Zlo > Zhi) | infeas_fv) & np.isfinite(Zlo) & np.isfinite(Zhi)
    res = np.zeros(n, bool)
    res[empty & usable] = True                     # no admissible link data: box contains no configuration
    # ---- radial duals at center and over box
    cs = 0.5*(B[:, 6] + B[:, 7]); cn = 0.5*(B[:, 8] + B[:, 9])
    ws = ia._up(np.maximum(cs - B[:, 6], B[:, 7] - cs)); wn = ia._up(np.maximum(cn - B[:, 8], B[:, 9] - cn))   # half-widths
    SC = dn.var(ia.I(cs), 0, 3); NC = dn.var(ia.I(cn), 1, 3)
    SB = dn.var((B[:, 6], B[:, 7]), 0, 3); NB = dn.var((B[:, 8], B[:, 9]), 1, 3)
    ct = 0.5*(tij[0] + tij[1]); wt = ia._up(np.maximum(ct - tij[0], tij[1] - ct))   # half-width
    TC = dn.var(ia.I(ct), 2, 3); TB = dn.var(tij, 2, 3)
    GC = _geom(chart, sidx, TC, s, SC, NC, n); GB = _geom(chart, sidx, TB, s, SB, NB, n)
    usable &= GC['good'] & GB['good']
    usable &= (GB['rho'].v[0] > 1e-7)
    act = np.where(usable & ~empty)[0]
    if len(act) == 0:
        return res
    tik_ok = tik[1] < PI - 1e-9; tjk_ok = tjk[1] < PI - 1e-9
    bidx = np.repeat(act, nz0*np0); k = np.tile(np.arange(nz0*np0), len(act))
    zi = k // np0; pj = k % np0
    zl = Zlo[bidx] + (Zhi[bidx] - Zlo[bidx])*zi/nz0; zh = Zlo[bidx] + (Zhi[bidx] - Zlo[bidx])*(zi + 1)/nz0
    pl = PI_UP*pj/np0; ph = np.where(pj == np0 - 1, PI_UP, PI_UP*(pj + 1)/np0)
    failed = np.zeros(n, bool); depth = 0
    def tkG(G, idx):
        out = {}
        for key, val in G.items():
            out[key] = val[idx] if key == 'good' else dn.take(val, idx)
        return out
    while len(bidx) > 0:
        tk = lambda X: ia.take(X, bidx)
        Z = (ia._dn(zl, 1e-15, 0), np.minimum(ia._up(zh, 1e-15, 0), PI_UP))
        cz = ia.cos_0pi(Z); sz = ia.sin_0pi(Z)
        gj = comparison_angle_up(tk(rest), Z, tk(tjk), tjk_ok[bidx])
        gi = comparison_angle_up(tk(phi), Z, tk(tik), tik_ok[bidx])
        feas = ~(pl > gj + 1e-12) & ~(ph < PI - gi - 1e-12)          # NaN-safe
        cpj = ia.cos_0pi((pl, ph)); cpi1 = ia.cos_0pi(ia.I(PI - ph)); cpi2 = ia.cos_0pi(ia.I(np.minimum(gi, PI)))
        GCi = tkG(GC, bidx); GBi = tkG(GB, bidx)
        Pc = _W_pieces(chart, sidx, GCi, cz, sz, cpj, cpi1, cpi2, dn.take(NC, bidx))
        Pb = _W_pieces(chart, sidx, GBi, cz, sz, cpj, cpi1, cpi2, dn.take(NB, bidx), want_low=True)
        wsb, wnb, wtb = ws[bidx], wn[bidx], wt[bidx]
        def mv(dc, db):
            loss = ia._up(ia._up(np.maximum(np.abs(db.g[0][0]), np.abs(db.g[0][1]))*wsb) +
                          ia._up(np.maximum(np.abs(db.g[1][0]), np.abs(db.g[1][1]))*wnb))
            loss = ia._up(loss + ia._up(np.maximum(np.abs(db.g[2][0]), np.abs(db.g[2][1]))*wtb))
            out = ia._dn(dc.v[0] - loss)
            out = np.where(np.isfinite(out), out, -np.inf)
            plain = np.where(np.isfinite(db.v[0]), db.v[0], -np.inf)      # natural enclosure over the whole box
            return np.maximum(out, plain)
        okp = Pc[3] & Pb[3]
        Lj, Li1, Li2 = Pb[4]
        LB = np.maximum(np.maximum(mv(Pc[0], Pb[0]), Lj),
                        np.minimum(np.maximum(mv(Pc[1], Pb[1]), Li1), np.maximum(mv(Pc[2], Pb[2]), Li2)))
        LB = np.where(okp, LB, -np.inf)
        bad = feas & ~(LB >= -off)
        if not np.any(bad):
            break
        if depth >= maxdepth:
            failed[np.unique(bidx[bad])] = True
            break
        bb = bidx[bad]; zl_, zh_, pl_, ph_ = zl[bad], zh[bad], pl[bad], ph[bad]
        cnt = np.bincount(bb, minlength=n); failed[cnt > maxpieces//4] = True
        keep = ~failed[bb]; bb, zl_, zh_, pl_, ph_ = bb[keep], zl_[keep], zh_[keep], pl_[keep], ph_[keep]
        zm = 0.5*(zl_ + zh_); pm = 0.5*(pl_ + ph_)
        bidx = np.concatenate([bb, bb, bb, bb])
        zl = np.concatenate([zl_, zm, zl_, zm]); zh = np.concatenate([zm, zh_, zm, zh_])
        pl = np.concatenate([pl_, pl_, pm, pm]); ph = np.concatenate([pm, pm, ph_, ph_])
        depth += 1
    res[act] = ~failed[act]
    return res
