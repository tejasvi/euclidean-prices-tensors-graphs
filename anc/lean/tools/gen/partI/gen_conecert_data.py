"""Generate exact constants for CompHyp/ConeCert.lean from the shipped certificates (read-only).
usage: python gen_conecert_data.py CERTDIR
Prints: per certificate (a, b, chart, header decimals), the verified weights (smallest double >= decimal, as in
check_cert.py `up`) as exact rationals, S_LIST doubles, linspace(0.02, 0.98, 13) doubles, PI_UP."""
import sys, os, json, lzma, math
from fractions import Fraction
import numpy as np

def up(x):
    d = Fraction(repr(float(x)))
    return float(x) if Fraction(float(x)) >= d else math.nextafter(float(x), math.inf)

def lean_q(fr):
    fr = Fraction(fr)
    return "(%d / %d : ℚ)" % (fr.numerator, fr.denominator)

certdir = sys.argv[1]
rows = []
for fn in sorted(os.listdir(certdir)):
    if not fn.endswith('.cert.xz'): continue
    with lzma.open(os.path.join(certdir, fn), 'rb') as fh:
        hdr = json.loads(fh.readline().decode())
    a, b = up(hdr['a']), up(hdr['b'])
    rows.append((fn, hdr['a'], hdr['b'], hdr['chart'], a, b, {k: v for k, v in hdr.items() if k not in ('a', 'b', 'chart')}))
for r in rows:
    fn, ad, bd, ch, a, b, rest = r
    print(fn, repr(ad), repr(bd), ch, "ahat=%r bhat=%r" % (a, b), "ahat-a=%s" % (Fraction(a) - Fraction(repr(float(ad)))), list(rest.keys()))
pts = sorted(set((repr(float(r[1])), repr(float(r[2]))) for r in rows), key=lambda t: float(t[0]))
print("points", len(pts))
for ad, bd in pts:
    a, b = up(ad), up(bd)
    charts = sorted(r[3] for r in rows if repr(float(r[1])) == ad and repr(float(r[2])) == bd)
    print("PT", ad, bd, charts, lean_q(Fraction(ad)), lean_q(Fraction(bd)), lean_q(Fraction(a)), lean_q(Fraction(b)))
S_LIST = [0.12, 0.2, 0.3, 0.38, 0.44, 0.5, 0.56, 0.62, 0.67, 0.72, 0.82, 0.9]
print("S", [lean_q(Fraction(s)) for s in S_LIST])
L = np.linspace(0.02, 0.98, 13).tolist()
print("LIN", [repr(x) for x in L])
print("LINQ", [lean_q(Fraction(x)) for x in L])
PI_UP = np.nextafter(np.pi, 4.0)
print("PIUP", lean_q(Fraction(float(PI_UP))), repr(float(PI_UP)), "np.pi", lean_q(Fraction(float(np.pi))))
