"""Interval-valued forward-mode dual numbers with a per-object number of variables (value interval + gradient intervals).
Same conventions as rho3/rigorous/dual.py, plus cos/sin of angle duals (angles in [0,pi])."""
import numpy as np, sys

import ia


class D:
    __slots__ = ('v', 'g')

    def __init__(self, v, g):
        self.v = v
        self.g = g


def const(v, nv):
    z = np.zeros(v[0].shape)
    return D(v, [(z, z) for _ in range(nv)])


def var(v, k, nv):
    d = const(v, nv)
    d.g = list(d.g)
    d.g[k] = (np.ones(v[0].shape), np.ones(v[0].shape))
    return d


def add(a, b): return D(ia.add(a.v, b.v), [ia.add(x, y) for x, y in zip(a.g, b.g)])
def sub(a, b): return D(ia.sub(a.v, b.v), [ia.sub(x, y) for x, y in zip(a.g, b.g)])
def neg(a): return D(ia.neg(a.v), [ia.neg(x) for x in a.g])
def mul(a, b): return D(ia.mul(a.v, b.v), [ia.add(ia.mul(a.v, y), ia.mul(b.v, x)) for x, y in zip(a.g, b.g)])
def scal(c, a): return D(ia.scal(c, a.v), [ia.scal(c, x) for x in a.g])
def sq(a): return D(ia.sq(a.v), [ia.scal(2.0, ia.mul(a.v, x)) for x in a.g])
def addc(a, c):  # a + interval constant c
    return D(ia.add(a.v, c), list(a.g))


def div(a, b):   # requires b.v lower bound > 0
    q = ia.div_pos(a.v, b.v)
    return D(q, [ia.div_pos(ia.sub(x, ia.mul(q, y)), b.v) for x, y in zip(a.g, b.g)])


def sqrt(a):     # where the argument's enclosure reaches 0 the derivative enclosure is (-inf, inf)
    s = ia.sqrt(a.v)
    zero = ~(a.v[0] > 0)
    s_pos = (np.where(zero, 1.0, s[0]), np.where(zero, 1.0, s[1]))
    out = []
    for x in a.g:
        g = ia.scal(0.5, ia.div_pos(x, s_pos))
        out.append((np.where(zero, -np.inf, g[0]), np.where(zero, np.inf, g[1])))
    return D(s, out)


def cos(a):      # a = angle dual with value in [0,pi]
    c = ia.cos_0pi(a.v); s = ia.sin_0pi(a.v)
    return D(c, [ia.neg(ia.mul(s, x)) for x in a.g])


def sin(a):
    c = ia.cos_0pi(a.v); s = ia.sin_0pi(a.v)
    return D(s, [ia.mul(c, x) for x in a.g])


def take(d, idx):
    return D(ia.take(d.v, idx), [ia.take(x, idx) for x in d.g])


def mask_pos(d, good, fill=1.0):
    """replace value by fill where ~good (to keep divisions/sqrt defined; caller must discard those entries)"""
    v = (np.where(good, d.v[0], fill), np.where(good, d.v[1], fill))
    return D(v, [(np.where(good, x[0], 0.0), np.where(good, x[1], 0.0)) for x in d.g])
