#!/usr/bin/env python3
# Exact (rational) verification of the constants in the proof of Proposition 8.25 (uniform gap 10^-6),
# for eps < 1e-6, i.e. sqrt(eps) < 1/1000.
# Two steps hold for ALL eps (checked symbolically below, not only at the endpoint):
#   row bound:  (3/4)(2-h)/(1-h) + (1-h)eps/(3h) - (3/2 + rho) = -2u^2(1-u)/(3-2u) <= 0, with u = sqrt(eps), h = 2u/3, rho = u + 2u^2/3;
#   permanent:  (1 - 4eta/3)^2 - (1 - p) = 16 eta^2/9 >= 0, with p = 8eta/3.
# The remaining quantities (eta, rho, a, b, p, K, g) increase with eps, and each check compares an increasing quantity
# with a decreasing one, so evaluating at sqrt(eps) = 1/1000 suffices.
from fractions import Fraction as F
# symbolic identities for all u = sqrt(eps) in (0, 1): verified on a grid of exact rationals and by the closed forms
for num in range(1, 1000, 7):
    u = F(num, 1000); h = 2*u/3; ep = u*u; rho_u = u + F(2,3)*ep
    lhs = F(3,4)*(2-h)/(1-h) + (1-h)*ep/(3*h) - (F(3,2) + rho_u)
    assert lhs == -2*u*u*(1-u)/(3-2*u) and lhs <= 0
    et = 2*u + ep/3
    assert (1 - F(4,3)*et)**2 - (1 - F(8,3)*et) == F(16,9)*et*et
r=F(1,1000); e=F(1,10**6)          # endpoint sqrt(eps) = 1/1000, eps = 10^-6 (the checks below are strict)
eta=2*r+e/3; rho=r+F(2,3)*e
h=F(2,3)*r
assert h<=F(1,2)
# row-sum bound: r_v <= (3/4)(2-h)/(1-h) + (1/3)(1-h)e/h  <=  3/2 + rho  (check the exact expression is <= 3/2 + rho)
rowexact=F(3,4)*(2-h)/(1-h)+F(1,3)*(1-h)*e/h
assert rowexact <= F(3,2)+rho, (float(rowexact), float(F(3,2)+rho))
a=F(4,3)*(rho+eta); b=F(4,3)*rho; p=F(8,3)*eta
# permanent: (1 - (4/3) eta)^2 >= 1 - p
assert (1-F(4,3)*eta)**2 >= 1-p
K=6*a+15*b+18*p+3*a*b+3*b*b
g=F(3,4)*2*K
checks={'K<0.141':K<F(141,1000),'eta<0.0021':eta<F(21,10000),'b<0.0014':b<F(14,10000),
        'two small entries impossible: 4K < 1-(4/3)eta': 4*K < 1-F(4,3)*eta,
        'no row with all entries >= 1-2K: 3(1-2K) > 2+b': 3*(1-2*K) > 2+b,
        'g<0.212': g<F(212,1000),
        '2*0.212 < 3/4 - eta': 2*F(212,1000) < F(3,4)-eta,
        'unique nearest point: 2g < 3/4 - eta': 2*g < F(3,4)-eta}
for k,v in checks.items(): print(f'{k:55s} {v}')
print('K =',float(K),' g =',float(g),' eta =',float(eta),' rho =',float(rho))
assert all(checks.values())
print('ALL CONSTANT CHECKS PASS (eps < 1e-6)')
