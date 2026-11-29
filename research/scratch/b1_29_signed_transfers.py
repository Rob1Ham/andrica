"""Exact finite maximum for one-hit squarefree doubleton-to-singleton transfers.

Run python3 -B research/scratch/b1_29_signed_transfers.py. Start from unit
prime weights, H=1+isqrt(4p), D=floor(p^(1/6)). A proper changed label r>H
has a unique multiple jr in the window. Only squarefree composite j in the
B1_26 proper range are eligible. A donor has two nontrivial divisors a,b <=D
and a*b>D. A receiving row has exactly one such divisor. Other proper weights
are fixed. Changes preserve the *sums* over j divisible by each k<=D. The k=1
balance includes terminal prime deletions. Logarithmic transfers are real;
exact cancellations follow from the incidence relations, while all printed
weight and capacity bounds use validated integer enclosures of the logarithms.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, prod

from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import log_floor, signed_mass
from b1_25_transfer_gate import factor_interval, marked_weights
from b1_26_richert_gate import PAIR_WITNESS


def log_bounds(labels):
    lower = sum(log_floor(r) for r in labels)
    return lower, lower + len(labels)


def enclose(lower, upper):
    """Format an interval in millionths by rounding both sides outwards."""
    lo = (lower * 10**6).__floor__()
    hi = (upper * 10**6).__ceil__()
    return f'[{lo},{hi}]/10^6'


def may_be_old_box(factors, p):
    """Can (p/2 <= X <= p) and X^.17<s<t<=X^.18 hold simultaneously?"""
    if len(factors) != 2:
        return False
    s, t = factors
    return (s < t and 2**17 * s**100 > p**17 and t**50 <= p**9
            and t**17 < s**18)


def check(p):
    assert all(p % q for q in primes_to(isqrt(p)))
    h = isqrt(4*p) + 1
    d = root_floor(p, 1, 6)
    m = p // root_floor(p, 1, 3)
    singles = defaultdict(list)
    doubles = defaultdict(list)
    terminals = []
    semiprimes = Counter()
    labels = {}
    old_box = 0
    for i, factors in enumerate(factor_interval(p, h), 1):
        assert factors == sorted(factors) and prod(factors) == p + i
        r = factors[-1]
        if len(factors) == 1:
            terminals.append(r)
            continue
        if len(factors) == 2:
            semiprimes[factors[0]] += 1
        cofactors = factors[:-1]
        j = prod(cofactors)
        if (r <= h or j > m or len(cofactors) < 2
                or len(set(cofactors)) != len(cofactors)):
            continue
        small = tuple(k for k in range(2, d + 1) if j % k == 0)
        if len(small) not in (1, 2):
            continue
        assert all(k in cofactors for k in small)
        # The full B1_28 wedge needs both factors strictly above p^(1/6).
        assert not (len(cofactors) == 2 and cofactors[0]**6 > p and j*j <= p)
        if may_be_old_box(cofactors, p):
            old_box += 1
            continue
        assert r not in labels and p // r + 1 == (p + h) // r == j
        labels[r] = j
        if len(small) == 1:
            singles[small[0]].append(r)
        else:
            a,b = small
            assert a < b and a*b > d
            doubles[(a,b)].append(r)

    # A donor with a missing recipient class cannot lose mass: the row sum
    # for that k would become strictly negative. Every remaining donor can
    # be set to weight zero simultaneously as recipients have no upper bound.
    eligible = {pair: rs for pair, rs in doubles.items() if all(k in singles for k in pair)}
    donors = [r for rs in eligible.values() for r in rs]
    neg = log_bounds(donors)
    term = log_bounds(terminals)
    assert neg[1] < term[0]  # the terminal pool can fund the entire net gain.
    charges = defaultdict(list)
    for (a,b), rs in eligible.items():
        charges[a].extend(rs)
        charges[b].extend(rs)
    # Every negative donor log occurs exactly twice in the positive rows.
    assert sorted(r for rs in charges.values() for r in rs) == sorted(donors * 2)
    peak_lo = peak_hi = Fraction(1)
    witness = None
    for k in range(2, d + 1):
        negative_rows = sorted(r for r in donors if labels[r] % k == 0)
        assert negative_rows == sorted(charges[k])
        if negative_rows:
            assert all(tuple(i for i in range(2, d+1) if labels[r] % i == 0) == (k,)
                       for r in singles[k])
            # Give every recipient of class k the same increment, its exact
            # charged log mass divided by its initial recipient log mass.
            charge = log_bounds(negative_rows)
            supply = log_bounds(singles[k])
            peak_lo = max(peak_lo, 1 + Fraction(charge[0], supply[1]))
            peak_hi = max(peak_hi, 1 + Fraction(charge[1], supply[0]))
            if witness is None:
                donor = negative_rows[0]
                a,b = next(pair for pair, rs in eligible.items() if donor in rs)
                witness = [(donor, labels[donor])] + [
                    (singles[t][0],labels[singles[t][0]]) for t in (a,b)]
    # Delete fraction sum(log donors)/sum(log terminals) from each terminal
    # prime weight. This restores k=1 exactly and all weights stay nonnegative.
    lp = log_floor(p)
    marked = marked_weights(p, primes_to(isqrt(p+h)), lp)
    counts = {q: count for q, count in semiprimes.items() if q in marked}
    # No changed proper label occurs at a semiprime site, so W_m is preserved.
    w_lo, w_hi = signed_mass(counts, 0, marked, lp, h)
    retained_lo = 1 - Fraction(neg[1], term[0])
    retained_hi = 1 - Fraction(neg[0], term[1])
    signed_lo = w_lo - 3 * len(terminals) * retained_hi * Fraction(lp+1, h*SCALE)
    signed_hi = w_hi - 3 * len(terminals) * retained_lo * Fraction(lp, h*SCALE)
    if p == 1327:
        assert signed_lo > Fraction(23,100)
    else:
        assert signed_hi < Fraction(23,100)

    def mass(bound):
        return enclose(Fraction(bound[0], h*SCALE), Fraction(bound[1], h*SCALE))

    all_donors = [r for rs in doubles.values() for r in rs]
    print(f'p={p} H={h} D={d} old-box-exclusions={old_box} '
          f'singletons={sum(map(len,singles.values()))} '
          f'donors={len(donors)}/{len(all_donors)} eligible/total; '
          f'max proper net/H={mass(neg)}, all donor mass/H={mass(log_bounds(all_donors))}; '
          f'peak final weight={enclose(peak_lo,peak_hi)}; '
          f'all k>=2 charged negative/H={mass((2*neg[0],2*neg[1]))}; '
          f'even negative/H={mass(log_bounds(charges[2]))}; '
          f'(W_m-3P_weighted)/N={enclose(signed_lo,signed_hi)}; '
          f'terminal log/H={mass(term)}; example (r,j)={witness}', flush=True)


if __name__ == '__main__':
    for start in (*RECORDS, PAIR_WITNESS):
        check(start)
