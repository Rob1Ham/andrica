"""Finite gate for the sparse-pair recurrence in Heath-Brown, Lemma 6.

Run python3 -B research/scratch/a1_02_sparse_pair_gate.py. The predicate is
|log(m1*n1/(m2*n2))| <= 2*pi/T for positive n1,n2 <= N. The source is
https://arxiv.org/pdf/1808.02947#page=12. We test the elementary reduction
using primitive rays, not the source's lattice-basis construction.
"""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd


NS = (1, 2, 3, 5, 8, 13, 21, 34, 55)
N0S = (1, 4, 8, 13, 23, 34, 55, 64)
BOUNDS = sorted(set(NS) | set(N0S))
LIMIT = max(BOUNDS)
RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
SLOPES = sorted(F(a,b) for a in range(1,LIMIT+1) for b in range(1,LIMIT+1)
                if gcd(a,b) == 1)
FIXED = 10**30


def rounded(lo, hi):
    return F((FIXED * lo).__floor__(), FIXED), F((FIXED * hi).__ceil__(), FIXED)


def atan_bounds(q):
    # Alternating Taylor sum for atan(1/q) brackets after each successive term.
    total = F(0)
    for i in range(24):
        total += F((-1)**i, (2*i+1) * q**(2*i+1))
    return total, total + F(1, 49 * q**49)


def pi_bounds():
    a,b = atan_bounds(5)
    c,d = atan_bounds(239)
    # Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    return rounded(16*a-4*d, 16*b-4*c)


@lru_cache(None)
def exp_band(t):
    a,b = pi_bounds()
    x, y = 2*a/t, 2*b/t
    lo = hi = term_lo = term_hi = F(1)
    for k in range(1, 33):
        term_lo *= x/k
        term_hi *= y/k
        lo += term_lo
        hi += term_hi
    assert 0 < y < 34
    # Tail starts at term 33; its subsequent ratios are <= y/34.
    return rounded(lo, hi + term_hi * y / 33 / (1-y/34))


def by_rows(n, lo, hi):
    # Count the original (n1,n2) directly, retaining both boundary endpoints.
    count = 0
    for n2 in range(1, n + 1):
        first = max(1, -(-lo.numerator * n2 // lo.denominator))
        last = min(n, hi.numerator * n2 // hi.denominator)
        count += max(0, last-first+1)
    return count


def run(label, labels, samples):
    cases = Counter()
    max_ratio = {'line':F(0), 'rank2':F(0), 'spacing':F(0)}
    for t, (band_lo, band_hi), small in samples:
        for i,m1 in enumerate(labels):
            for m2 in labels[:i+1]:
                assert 1 <= m2 <= m1 <= t
                mult = 1 if m1 == m2 else 2  # bijection n1 <-> n2 on swapping labels
                ratio = F(m2,m1)
                inner_lo, inner_hi = ratio/band_lo, ratio*band_lo
                outer_lo, outer_hi = ratio/band_hi, ratio*band_hi
                left, right = bisect_left(SLOPES, inner_lo), bisect_right(SLOPES, inner_hi)
                # No admissible reduced rational can be in an undecided boundary strip.
                assert left == bisect_left(SLOPES,outer_lo)
                assert right == bisect_right(SLOPES,outer_hi)
                rays = [(f,max(f.numerator,f.denominator)) for f in SLOPES[left:right]]
                counts = {}
                for n in BOUNDS:
                    observed = sum(n//q for _,q in rays)
                    assert observed == by_rows(n,inner_lo,inner_hi)
                    counts[n] = observed

                for n in NS:
                    found = [(f,n//q) for f,q in rays if q <= n]
                    count = counts[n]
                    category = ('empty' if not found else 'line' if len(found)==1 else 'rank2')
                    cases[category] += mult
                    if small:
                        cases['small-T checks'] += mult
                        cases['failures'] += mult * (t*count > 32*n*n)
                    if len(found) >= 2:
                        span = found[-1][0] - found[0][0]
                        cases['failures'] += mult * (count > 2*n*n*span)
                        max_ratio['spacing'] = max(max_ratio['spacing'],F(count,n*n)/span)
                        for (u,k), (v,l) in zip(found,found[1:]):
                            assert n*n*(v-u) >= k*l >= F(k+l,2)
                        if not small:
                            cases['failures'] += mult * (t*count > 32*n*n)
                            max_ratio['rank2'] = max(max_ratio['rank2'], F(t*count,n*n))
                    for n0 in N0S:
                        rhs = n*(1+counts[n0])
                        if len(found) == 1:
                            side = 'below' if n0<n else 'above' if n0>n else 'equal'
                            cases['line N0 '+side] += mult
                            cases['failures'] += mult * (n0*count > rhs)
                            max_ratio['line'] = max(max_ratio['line'],F(n0*count,rhs))
                        # Clear denominators in the pointwise sum of both RHS terms.
                        cases['combined'] += mult
                        cases['failures'] += mult * (t*n0*count > 32*n*n*n0+t*rhs)
    print(label, dict(cases), 'max(line, T*count/N^2, count/(N^2*span))',
          tuple(str(r) for r in max_ratio.values()), flush=True)
    assert cases['failures'] == 0


if __name__ == '__main__':
    def sample(ts, small=False):
        return [(t,exp_band(t),small) for t in ts]

    run('dense 1..16', tuple(range(1,17)), sample((20,21,32,65,125,512,2048,8192)))
    run('sparse separated/mixed', (1,7,97,997,1009,8191,8209),
        sample((8210,25000,100000)))
    run('sparse at intermediate T', (1,7,43,97,127,251,257), sample((257,511,2048)))
    run('nine record primes as multiplier labels', RECORDS, sample((2010734,10000000)))
    # Boundary oracle with exact exp(2*pi/T*)=5/4 (so endpoints are hits).
    # T*=2*pi/log(5/4) is between 28 and 29, as checked independently. Using
    # 29 in the inequalities makes the right-hand side only smaller.
    q = F(5,4)
    assert exp_band(29)[1] < q < exp_band(28)[0]
    assert by_rows(5,1/q,q) == by_rows(4,1/q,q) + 3  # (4,5),(5,4),(5,5)
    run('inclusive boundaries, exp(2*pi/T*)=5/4', (1,2,3,5,7,11), [(29,(q,q),False)])
    run('small-T crude bound', tuple(range(1,9)), sample((8,12,19),True))
