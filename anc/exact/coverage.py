"""Exact rational check of the coverage lemma (Lemma 6.1 of the paper): the 21 certified points with
a^2 + b^2 < 0.9, together with their mirror images, dominate the quarter disk a^2 + b^2 <= 4/5.
Standard library only.  usage: python3 coverage.py"""
from fractions import Fraction as Fr
P = ["0.64 0.64", "0.641 0.6253", "0.6545 0.6248", "0.6555 0.6101", "0.665 0.61", "0.6695 0.6096", "0.6705 0.5936",
     "0.6857 0.5931", "0.70 0.575", "0.7038 0.5743", "0.7048 0.5525", "0.7237 0.5519", "0.7247 0.5261",
     "0.7471 0.5256", "0.75 0.515", "0.7747 0.4917", "0.80 0.45", "0.8093 0.4471", "0.8356 0.3897", "0.85 0.35",
     "0.90 0.28"]
P = [tuple(Fr(x) for x in s.split()) for s in P]
R = Fr(4, 5)
assert all(P[k][0] < P[k+1][0] and P[k][1] > P[k+1][1] for k in range(len(P) - 1)), "not a staircase"
assert P[0][0] == P[0][1] and 2*P[0][0]**2 >= R, "diagonal not covered"
corners = [(P[k][0]**2 + P[k+1][1]**2, k) for k in range(len(P) - 1)]
assert all(c >= R for c, _ in corners), "an inner corner lies inside the disk"
assert P[-1][0]**2 > R, "the end of the arc is not covered"
c, k = min(corners)
print("PASS: %d points; smallest inner corner a_k^2 + b_{k+1}^2 = %s = %.8f at k = %d" % (len(P), c, float(c), k))
