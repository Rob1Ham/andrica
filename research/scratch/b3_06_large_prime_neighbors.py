"""Finite tests of large-prime neighbors and the residue-class binomial. Run with python3 -B."""
from collections import Counter
from decimal import Decimal, localcontext
from functools import cache
from fractions import Fraction as Q
from math import gcd, isqrt
from b1_23_richert_gate import RECORDS, primes_to, root_floor
from b1_25_transfer_gate import factor_interval

LARGE = 9_000_000_001
MODULI = (1, 2, 6, 30)
# Strictly below the four limits, in order: raw sites, raw edges, clipped sites, clipped edges.
BARS = tuple(Q(x) for x in ('.53249', '.06499', '.51239', '.02479'))


WHOLE_BARS = tuple(Q(x) for x in ('.60296', '.20593', '.58286', '.16573',
                                  '.50590', '.01181', '.50765', '.01531'))


def log_bounds(x, count=16):
    """Rational enclosure of log(x) for rational x >= 1."""
    z = (x - 1) / (x + 1)
    value = 2 * sum(z**(2*i+1)/(2*i+1) for i in range(count))
    return value, value + 2*z**(2*count+1)/((2*count+1)*(1-z*z))


def controls():
    t = Q(7, 60)
    lo, _ = log_bounds(1/(1-2*t))
    _, tail = log_bounds(Q(100, 99))
    raw = (Q(1, 2)-2*t+(1-2*t)*lo)/(1-t)
    clip = raw-2*tail
    assert all(b < v for b, v in zip(BARS, (raw, 2*raw-1, clip, 2*clip-1)))
    b = Q(19, 200)
    low6, _ = log_bounds(Q(6, 5))
    lowb, _ = log_bounds(1/(1-2*b))
    whole = low6+(Q(2, 5)-2*b+(1-2*b)*lowb)/(1-b)
    z = whole-2*tail
    band54 = z-log_bounds(Q(27, 25))[1]
    band55 = whole-log_bounds(Q(11, 10))[1]
    vals = (whole, 2*whole-1, z, 2*z-1, band54, 2*band54-1, band55, 2*band55-1)
    assert all(c < v for c, v in zip(WHOLE_BARS, vals))
    # Half marked sites on the even positions carry normalized mass 1/2 and give no edge.
    assert counts([i%2 == 0 for i in range(100)]) == (50, 0)
    # A binary path can actually attain the exact lower edge bound.
    assert counts([True, False]*46+[True]*8) == (54, 7)


def counts(marks):
    return sum(marks), sum(a and b for a, b in zip(marks, marks[1:]))


@cache
def log_cell(n):
    # Decimal.ln is correctly rounded; a full unit at 10^-12 comfortably covers its error.
    assert 1 <= n <= 10**10
    with localcontext() as c:
        c.prec = 36
        return int(Decimal(n).ln()*10**12)


@cache
def phi(k):
    return sum(gcd(i, k) == 1 for i in range(1, k+1))


def finite_tail(p, h, w, g, upper, seen):
    # For n=g*i*q, the residue fixes a reduced q class modulo k=w/g.
    k = w//g
    bound = Q(0)
    for i in range(1, (p+h)//(upper+1)//g+1):
        if gcd(i, k) != 1:
            continue
        v = h//(w*i)
        cap = Q(1+v)
        if v >= 2:
            b = v.bit_length()-1
            # log(H/(wi)) >= b*log(2) > 2b/3; MV Theorem 2.
            cap = min(cap, Q(3*h, g*phi(k)*i*b))
        bound += cap
    assert seen <= bound


def factorial_v(l, q):
    v = 0
    while l:
        l //= q
        v += l
    return v


def quotient_test(p, h, fs, w, prime_list):
    """Independently compare segmented prime factors with progression counts at prime powers."""
    programs = 0
    for a in range(w):
        g = gcd(a, w)
        k = w//g
        first = (a-p-1)%w
        l = len(range(first, h, w))
        if not l:
            continue
        m0 = (p+1+first)//g
        top = m0+k*(l-1)
        observed = Counter(q for f in fs[first:h:w] for q in f)
        for q in prime_list:
            x = g
            while x%q == 0:
                observed[q] -= l
                x //= q
            if k%q == 0:
                assert observed[q] == 0
                continue
            residual = observed[q]-factorial_v(l, q)
            v = 0
            power = q
            while power <= top:
                idx = (-m0*pow(k, -1, power))%power
                hits = 0 if idx >= l else 1+(l-1-idx)//power
                b = hits-l//power
                assert b in (0, 1)
                v += b
                power *= q
            assert residual == v
        # Larger labels occur once across the entire window and never enter the factorial.
        assert all(e == 1 for q, e in observed.items() if q>h)
        programs += 1
    return programs


def evaluate(p, fs, totals, tag, verify=False):
    h = 1+isqrt(4*p)
    assert len(fs) == h
    interior = next(i for i, f in enumerate(fs) if len(f) == 1)
    upper = root_floor(p, 199, 200)
    raw = [f[-1] > h for f in fs]
    clip = [h < f[-1] <= upper for f in fs]
    if verify:
        small = primes_to(h)
        for w in MODULI:
            totals[tag, 'valuations'] += quotient_test(p, h, fs, w, small)
    # The raw half-log mass has an O(H) error of either sign.
    cells = [log_cell(f[-1]) for f in fs if f[-1]>h]
    lm = 2*sum(cells)
    ref = h*log_cell(p)
    assert lm+4*len(cells) < ref-h or lm-2*len(cells) > ref+2*h
    totals[tag, 'mass-below-half'] += lm < ref
    for num, den in ((1, 1), (199, 200), (53, 60)):
        cutoff = root_floor(p, num, den)
        hot = [f[-1]>cutoff for f in fs]
        for w in MODULI:
            for first in range(min(w, h)):
                g = gcd(p+1+first, w)
                finite_tail(p, h, w, g, cutoff, sum(hot[first:h:w]))
                totals[tag, 'tail-cases'] += 1
    for label, length in [('full', h), ('interior', interior)]:
        lo54 = max(h, root_floor(p, 27, 50))
        lo55 = max(h, root_floor(p, 11, 20))
        tight = [lo54 < f[-1] <= upper for f in fs[:length]]
        high = [lo55 < f[-1] for f in fs[:length]]
        values = (*counts(raw[:length]), *counts(clip[:length]), *counts(tight), *counts(high))
        if verify and label == 'full':
            print('two bands', p, *counts(tight), *counts(high))
        for i, v in enumerate(values):
            totals[tag,label,'whole',i] += v*WHOLE_BARS[i].denominator < length*WHOLE_BARS[i].numerator
        for w in MODULI:
            for first in range(min(w, length)):
                l = len(range(first, length, w))
                c, e = counts(raw[first:length:w])
                z, f = counts(clip[first:length:w])
                assert e >= 2*c-l-1 and f >= 2*z-l-1
                totals[tag, label, w, 'cases'] += 1
                for i, v in enumerate((c, e, z, f)):
                    if v*BARS[i].denominator < l*BARS[i].numerator:
                        totals[tag, label, w, i] += 1
    if verify:
        print(p, h, interior, *counts(raw), *counts(clip), *counts(clip[:interior]))


def main():
    controls()
    dense = [p for p in primes_to(20_000) if p >= 1000]
    all_factors = factor_interval(0, 20_000+1+isqrt(80_000))
    total = Counter()
    for p in dense:
        h = 1+isqrt(4*p)
        evaluate(p, all_factors[p:p+h], total, 'dense')
    for p in (*RECORDS, LARGE):
        assert all(p % q for q in primes_to(isqrt(p)))
        h = 1+isqrt(4*p)
        evaluate(p, factor_interval(p, h), total, 'records+large', verify=True)
    for tag in ('dense', 'records+large'):
        print(tag, 'full mass below 1/2:', total[tag,'mass-below-half'],
              'exact tail checks:', total[tag,'tail-cases'])
        for length in ('full', 'interior'):
            print(tag, length, 'B1_41', *(total[tag,length,'whole',i] for i in range(8)))
            for w in MODULI:
                print(tag, length, w, total[tag,length,w,'cases'],
                      *(total[tag,length,w,i] for i in range(4)))
    print('nonempty full-progression quotient tests:', total['records+large','valuations'])


if __name__ == '__main__':
    main()
