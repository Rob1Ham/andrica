"""Rational bounds for the four- and five-factor Ford–Maynard construction."""
from fractions import Fraction as F
from math import factorial

c, theta = F(10,23), F(7,15)
gamma, k = 1-c, F(1,2)-theta
a, b, width = 1-2*c, c/2, theta-c


def atanh_integral(R):
    """Enclose (2/3) integral_0^R atanh(r)/(r+a) dr."""
    s = R/(R+2*a)
    log_lo = 2*sum(s**(2*j+1)/(2*j+1) for j in range(60))
    log_hi = log_lo+2*s**121/(121*(1-s*s))
    lo = hi = F(0)
    for d in range(1,60,2):
        poly = sum((-a)**j*R**(d-j)/(d-j) for j in range(d))
        lo += F(2,3*d)*(poly+(-a)**d*log_hi)
        hi += F(2,3*d)*(poly+(-a)**d*log_lo)
    hi += F(2,3)*R**62/(a*61*62*(1-R*R))
    return lo,hi


def area(s):
    D,E = c-s/2, c-(1-s)/2
    return (D-2*k)*E+k*k/2


# Simpson's rule is exact for this quadratic.
volume = 2*width*(area(c)+4*area((theta+c)/2)+area(theta))/6
assert volume == F(183788,123190875)
amplitude = 4/(c*gamma**2*(c/2-k))
assert (1-theta)*theta**2*(c-(1-theta)/2)/4 < 1/amplitude
overlap = 2*width*amplitude*b*b*gamma
assert overlap == F(440,1651)
delta = 5*b-1
quintet = (1-overlap)*11/(b*b*gamma*delta**2)*6*F(8,3)*delta**4/(factorial(4)*factorial(5))
assert quintet == F(306383,24145875)
base = 1-volume*amplitude-quintet
assert base == F(10921996,14487525)
jc_lo,jc_hi = atanh_integral((c-a)/(1-c))
jt_lo,jt_hi = atanh_integral((theta-a)/(1-theta))
assert F('0.30086318772221') < base-2*jc_hi <= base-2*jc_lo < F('0.30086318772223')
assert F('0.20239968778659') < 1+4*jc_lo-6*jt_hi <= 1+4*jc_hi-6*jt_lo < F('0.20239968778661')
print('Abstract upper bound < 0.300863187723')
print('Degree-at-most-four construction floor > 0.20239968778659')
