"""Exact endpoint checks for the Vaughan and reciprocal zero-sum estimates."""
from fractions import Fraction as F
from itertools import product


def type_two(beta, s):
    return ((2*beta-1-s)/4, (2*beta-F(3,2)+s)/4, beta-F(1,2)-s/2, beta-F(3,4))


def main():
    for theta in (F(11,20), F(57,100), F(59,100), F(599,1000)):
        # Affine inequalities on the trapezoid have their extrema at vertices.
        margins = [a for beta,side in product((F(1,2),theta),(2,3))
                   for a in type_two(beta,beta/side)]
        assert max(margins) < 0
        assert theta/3+F(1,4) < F(1,2) and 3*theta/2-F(1,2) < F(1,2)
        print('divisor cutoff',theta,'worst Type II exponent relative to H',max(margins))
    assert type_two(F(3,5),F(1,5))[0] == type_two(F(3,5),F(1,5))[2] == 0
    assert type_two(F(3,5),F(3,10))[1] == 0

    def zero_exponent(v, tau, b):
        return (F(12,5)*tau-1+v)*(1-b)+max(tau/2-v, -tau/2)

    # Each of the two branches is affine separately in all three parameters.
    bounds=[zero_exponent(v,tau,b) for v,tau,b in product(
        (F(3,8),F(41,100)),(F(3,8),F(1,2)),(F(4,5),F(1)))]
    assert max(bounds)==F(-1,100)
    print('high-real-part zero bound, worst relative exponent',max(bounds))
    for v in (F(3,8),F(2,5),F(41,100)):
        b=F(1,2)
        assert F(1,2) + b-1 + v*(F(1,2)-b) == 0
    print('critical-line absolute mean-square exponent reaches zero')


if __name__ == '__main__':
    main()
