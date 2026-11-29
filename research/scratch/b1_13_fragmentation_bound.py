"""Enclose the explicit Ford–Maynard abstract upper bound using rational arithmetic."""
from fractions import Fraction as F
from math import factorial

a, c, r = F(3,23), F(10,23), F(7,13)
s = F(161,239)
log_lo = 2*sum(s**(2*k+1)/(2*k+1) for k in range(50))
log_hi = log_lo+2*s**101/(101*(1-s*s))
lo = hi = F(0)
for d in range(1, 40, 2):
    poly = sum((-a)**j * r**(d-j)/(d-j) for j in range(d))
    lo += F(2,3*d)*(poly+(-a)**d*log_hi)
    hi += F(2,3*d)*(poly+(-a)**d*log_lo)
hi += F(2,3)*r**42/(a*41*42*(1-r*r))

b, width = c/2, (F(7,15)-c)/2
delta = 5*b-1
quartets = 54*width**2
five = F(6*12, factorial(4)*factorial(5))*delta**2/(b*b*(1-2*b))
assert quartets == F(363,26450) and five == F(23,3250)
assert F('0.22651326041868') < lo <= hi < F('0.22651326041872')
assert F('0.52617254852421') < 1-2*hi-quartets-five
assert 1-2*lo-quartets-five < F('0.52617254852427')
print('Constructed upper-bound expression in (0.52617254852421, 0.52617254852427)')
