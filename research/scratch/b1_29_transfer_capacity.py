"""Rational lower bounds for the signed model and an upper bound on its recipients."""

from fractions import Fraction
from math import ceil

from b1_23_richert_bounds import log_bounds


def capacity_lower(n=2000):
    # x,y are six times the exponents of a,b. Use only full, disjoint cells
    # with .001 <= x < y <= 1 and x+y >= 1.001. A third exponent can range
    # from 1.001 to 2.39-x-y when this interval is nonempty.
    assert n % 1000 == 0
    scale = 10**12
    minimum = n // 1000
    product_minimum = 1001 * n // 1000
    total_maximum = 239 * n // 100
    reciprocal = [scale // (i + 1) for i in range(n)]
    third = []
    for ij in range(2*n-1):
        top = total_maximum - ij - 2
        # log(t) >= 2(t-1)/(t+1) for t >= 1.
        lower = max(0, 2*(top-product_minimum)*scale // (top+product_minimum))
        third.append(lower)
    pair_sum = triple_sum = 0
    for i in range(minimum, n):
        for j in range(max(i+1, product_minimum-i), n):
            mass = reciprocal[i] * reciprocal[j]
            pair_sum += mass
            triple_sum += mass * third[i+j]
    return Fraction(pair_sum, scale**2), Fraction(triple_sum, scale**3)


def all_receivers_upper():
    # Bare pair integral = (1/2) sum_{m>=1} m^-2. Bound its tail by an integral.
    scale = 10**14
    n = 1000
    pair = Fraction(sum((scale+m*m-1)//(m*m) for m in range(1,n+1)), 2*scale)
    pair += Fraction(1, 2*n)

    # Triple integral = integral_0^.4 -log(t) log(1.4-t)/(1+t) dt.
    # The second factor decreases. Integrate the first exactly on each cell.
    n = 1024
    previous_lo = 0
    upper_sum = 0
    for i in range(n):
        left = Fraction(2*i,5*n)
        right = Fraction(2*(i+1),5*n)
        log_lo, log_hi = log_bounds(right)
        right_hi = right * (1-log_lo)
        mass_hi = right_hi-previous_lo
        multiplier_hi = log_bounds(Fraction(7,5)-left)[1]/(1+left)
        upper_sum += ceil(scale * multiplier_hi * mass_hi)
        previous_lo = right * (1-log_hi)
    triple = Fraction(upper_sum,scale)

    # Lower bound the initial donor mass incident to a factor in [D^.9,D].
    high_pairs = (1+log_bounds(10)[0])/10 - log_bounds(Fraction(10,9))[1]**2/2
    high_triples = (1+log_bounds(Fraction(19,10))[0])*log_bounds(Fraction(6,5))[0]/10
    # The singleton raw multiplier is at most 6 on this region. Subtract
    # the ordinary reciprocal mass there before budgeting an increment.
    receiver_gain = 5*log_bounds(Fraction(10,9))[1]*log_bounds(Fraction(3,2))[1]
    total = pair+triple-high_pairs-high_triples+receiver_gain+Fraction(".133748")
    assert total < Fraction(".971")
    return total


if __name__ == "__main__":
    pair, triple = capacity_lower()
    bin_log = log_bounds(Fraction(199, 167))
    bin_lower = bin_log[0]**2/2
    bin_upper = bin_log[1]**2/2
    total_lower = pair + triple + 3*bin_lower
    assert pair > Fraction("0.81096") and triple > Fraction("0.14392")
    assert total_lower > Fraction("1.0007")
    # Every negative donor uses a or b above the square root of the divisor
    # cutoff. That endpoint must receive the lost mass in its singleton row.
    high_recipient_mass = log_bounds(Fraction(2))[1] * log_bounds(Fraction(19,17))[1]
    budget_upper = 8*high_recipient_mass + 3*bin_upper
    assert budget_upper < Fraction("0.664")
    for label, value in (("pair lower", pair), ("triple lower", triple),
                         ("transfer lower", total_lower),
                         ("narrow receiver upper", budget_upper),
                         ("all receivers through p^.4 upper", all_receivers_upper())):
        print(label, f"{float(value):.10f}", "(rounded)")
