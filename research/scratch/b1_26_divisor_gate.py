"""Test the log divisor decomposition on genuine prime starts, at two widths.

Run python3 -B research/scratch/b1_26_divisor_gate.py. Exact integer prime-power
coefficients certify the identities. Decimal logarithms use outward enclosures.
"""
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, prod

from b1_23_richert_bounds import log_bounds
from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import HOLDOUT, log_floor, signed_mass
from b1_25_candidate_gate import TARGET, select_deficient
from b1_25_transfer_gate import BIG_START, factor_interval, marked_weights

HARMONIC_SCALE = SCALE * 10**9


def gamma_bounds():
    """Euler–Maclaurin for H_n, bounded by its first omitted term."""
    n = 256
    partial = (sum(Fraction(1, k) for k in range(1, n+1)) - Fraction(1, 2*n)
               + Fraction(1, 12*n**2) - Fraction(1, 120*n**4) + Fraction(1, 252*n**6))
    ln_lo, ln_hi = log_bounds(n)
    return partial-ln_hi-Fraction(1, 240*n**8), partial-ln_lo


GAMMA = gamma_bounds()


def reciprocals(x, count):
    # Write x = 2^j * a * (1+r/b), where b=2^j*a and 0<=r/b<1/1024.
    # Only the small table of log(a) needs general-purpose decimal logs.
    j = max(0, x.bit_length()-11)
    a = x >> j
    b = a << j
    r = x-b
    base = log_floor(a)+j*log_floor(2)
    if r:
        # The fifth Taylor polynomial bounds log(1+r/b) from above. The
        # absolute error is <= (r/b)^6/6 < 1/SCALE.
        num = r*(60*b**4+r*(-30*b**3+r*(20*b*b+r*(-15*b+12*r))))
        term = SCALE*num//(60*b**5)
        lo, hi = base+term-1, base+(1+j)+term+1
    else:
        lo, hi = base, base+1+j
    return (count * lo * (HARMONIC_SCALE//SCALE) // x,
            -(-count * hi * (HARMONIC_SCALE//SCALE) // x))


def large_harmonic_tail(first, last):
    """Certified sum over the high witness's exceptional extra prime range.

    Sieve odd integers by segments, then bound log(r)/r by its endpoint
    values in each small subinterval. The function decreases above e.
    """
    least = first if first % 2 else first+1
    small_primes = primes_to(isqrt(last))[1:]
    lower = upper = 0
    segment_size = 1 << 21
    for a in range(least, last+1, segment_size):
        size = min(segment_size//2, (last-a)//2+1)
        high = a+2*(size-1)
        alive = bytearray(b'\x01')*size
        for q in small_primes:
            if q*q > high:
                break
            m = max(q*q, ((a+q-1)//q)*q)
            if m % 2 == 0:
                m += q
            if m <= high:
                j = (m-a)//2
                alive[j::q] = bytes((size-1-j)//q+1)
        start = 0
        while start < size:
            x = a+2*start
            stop = min(size, start+max(1,x//(2*4096)))
            y = a+2*(stop-1)
            count = alive.count(1,start,stop)
            lower += reciprocals(y, count)[0]
            upper += reciprocals(x, count)[1]
            start = stop
    return lower, upper


def harmonic_rows(primes, starts):
    """Enclose sum_{p^(1/3)<r<=p} log(r)/r for every requested p."""
    cubes = {p: root_floor(p, 1, 3) for p in starts}
    last = max(p for p in starts if p != BIG_START)
    cutoffs = sorted((set(starts)-{BIG_START}) | set(cubes.values()))
    partial = {}
    lower = upper = index = 0
    for stop in cutoffs:
        while primes[index] <= stop:
            lo, hi = reciprocals(primes[index], 1)
            lower += lo
            upper += hi
            index += 1
        partial[stop] = lower, upper
    tail_lo, tail_hi = large_harmonic_tail(last+1,BIG_START)
    partial[BIG_START] = partial[last][0]+tail_lo, partial[last][1]+tail_hi
    return {p: (Fraction(partial[p][0]-partial[cubes[p]][1], HARMONIC_SCALE),
                Fraction(partial[p][1]-partial[cubes[p]][0], HARMONIC_SCALE)) for p in starts}


@dataclass
class Window:
    p: int
    h: int
    pi: int
    donor_rows: int
    donor: tuple
    broad: tuple
    small_error: tuple
    original: tuple
    log_signed: tuple
    main_signed: tuple
    composite_cofactor_hits: int
    marked_without_large: int
    centered: tuple
    centered_signed: tuple


def rate_of_row_error(discrepancy, lp, h):
    ends = [discrepancy*x/(h*SCALE) for x in (lp, lp+1)]
    return min(ends), max(ends)


def observe(p, h, factored, harmonic):
    end, lp = p+h, log_floor(p)
    z = isqrt(end)
    assert z < p and end < 2*p
    valuations, distinct = Counter(), Counter()
    large_composites, prime_values, semiprimes = Counter(), [], Counter()
    marked_without_large = 0
    marks = marked_weights(p, {fs[0] for fs in factored if len(fs) == 2}, lp)
    for n, fs in zip(range(p+1, end+1), factored):
        assert prod(fs) == n
        valuations.update(fs)
        distinct.update(set(fs))
        r = fs[-1]
        if len(fs) == 1:
            assert n > z
            prime_values.append(n)
        elif r > z:
            assert fs[-2] <= z and r <= p
            large_composites[r] += 1
        if len(fs) == 2 and fs[0] in marks:
            semiprimes[fs[0]] += 1
            marked_without_large += r <= z
    assert len(factored) == h
    # After removing the small prime powers from log n, at most one factor
    # survives per site. Subtracting the composite rows leaves each prime once.
    residual = Counter({q: v for q, v in valuations.items() if q > z})
    for r in large_composites:
        assert large_composites[r] == end//r-p//r
    residual.subtract(large_composites)
    assert residual == Counter(prime_values)

    small = primes_to(z)
    power_error_lo = power_error_hi = 0
    for q in small:
        lq, m, tally = log_floor(q), q, 0
        while m <= end:
            actual = end//m - p//m
            tally += actual
            # E = sum over small prime powers of (M_m - h/m)*log q.
            numerator = m*actual-h
            low, high = sorted((numerator*lq, numerator*(lq+1)))
            power_error_lo += low*(HARMONIC_SCALE//SCALE)//m
            power_error_hi += -(-high*(HARMONIC_SCALE//SCALE)//m)
            m *= q
        assert tally == valuations[q]
    small_error = (Fraction(power_error_lo, h*HARMONIC_SCALE), Fraction(power_error_hi, h*HARMONIC_SCALE))

    narrow_lo = root_floor(p, 147, 1000)
    narrow_hi = root_floor(p, 3, 20)
    broad_hi = root_floor(p, 1, 6)
    narrow, broad = [], []
    for q in small:
        if q > broad_hi:
            break
        actual = end//q-p//q
        assert actual == distinct[q]
        discrepancy = actual-Fraction(h, q)
        assert abs(discrepancy) < 1
        broad.append(discrepancy)
        if narrow_lo < q <= narrow_hi:
            narrow.append(discrepancy)
    donor = rate_of_row_error(sum(narrow, Fraction()), lp, h)
    broad_rate = rate_of_row_error(sum(broad, Fraction()), lp, h)

    pi = len(prime_values)
    original = signed_mass(semiprimes, pi, marks, lp, h)
    weighted = signed_mass(semiprimes, 0, marks, lp, h)
    prime_log = sum(log_floor(q) for q in prime_values)
    log_signed = (weighted[0]-Fraction(3*(prime_log+pi), SCALE*h),
                  weighted[1]-Fraction(3*prime_log, SCALE*h))
    # Using sum log(n) - h*sum(log q/q^k) in place of the exact L_z adds
    # E to L_z and subtracts 3E/h from the normalized signed statistic.
    main_signed = (log_signed[0]-3*small_error[1], log_signed[1]-3*small_error[0])
    assert all(hi-lo < Fraction(1, 10**15) for lo, hi in
               (donor, broad_rate, small_error, original, log_signed, main_signed))
    cutoff = root_floor(p,1,3)
    row_lo = row_hi = 0
    for r, count in distinct.items():
        if cutoff < r <= p:
            assert count == end//r-p//r
            lr = log_floor(r)
            row_lo += count*lr
            row_hi += count*(lr+1)
    d_lo = Fraction(row_lo, h*SCALE)-harmonic[1]
    d_hi = Fraction(row_hi, h*SCALE)-harmonic[0]
    centered = (Fraction(pi*lp, h*SCALE)+d_lo-GAMMA[1],
                Fraction(pi*(lp+1), h*SCALE)+d_hi-GAMMA[0])
    centered_signed = (weighted[0]+3*(d_lo-GAMMA[1]), weighted[1]+3*(d_hi-GAMMA[0]))
    assert centered_signed[0] <= original[1]+3*centered[1]
    assert original[0]+3*centered[0] <= centered_signed[1]
    tol = Fraction(1,100) if p == BIG_START else Fraction(1,10**15)
    assert all(hi-lo < tol for lo, hi in (centered, centered_signed))
    return Window(p, h, pi, len(narrow), donor, broad_rate, small_error, original,
                  log_signed, main_signed, sum(large_composites.values()), marked_without_large,
                  centered, centered_signed)


def fails(pair, cap=TARGET):
    if pair[0] > cap:
        return True
    assert pair[1] <= cap
    return False


def report(label, rows):
    print(label, 'windows/entries/empty/with donor rows', len(rows), sum(r.h for r in rows),
          sum(r.pi == 0 for r in rows), sum(r.donor_rows > 0 for r in rows))
    for name in ('donor', 'broad', 'small_error', 'original', 'log_signed', 'main_signed',
                 'centered','centered_signed'):
        pairs = [(getattr(r, name), r.p) for r in rows]
        low, p_low = min(pairs, key=lambda x: x[0][0])
        high, p_high = max(pairs, key=lambda x: x[0][1])
        above = sum(fails(value) for value, p in pairs)
        print(label, name, 'min/max outer', (p_low, float(low[0])), (p_high, float(high[1])), 'above .23', above)
    print(label, 'large composite incidences, marked missing large factor',
          sum(r.composite_cofactor_hits for r in rows), sum(r.marked_without_large for r in rows))
    width = max(hi-lo for r in rows for lo, hi in
                (r.donor, r.broad, r.small_error, r.original, r.log_signed, r.main_signed,
                 r.centered, r.centered_signed))
    print(label, 'largest normalized enclosure width', float(width))


if __name__ == '__main__':
    primes = primes_to(11_000_001+isqrt(4*11_000_000))
    deficient, population = select_deficient(primes)
    print('primary and holdout populations, low', population, len(deficient))
    primary = sorted(set(RECORDS) | set(primes[bisect_right(primes,999):bisect_right(primes,10000)]))
    holdout = primes[bisect_right(primes,HOLDOUT[0]-1):bisect_right(primes,HOLDOUT[1])]
    assert all(BIG_START % q for q in primes_to(isqrt(BIG_START)))
    full, gap = {}, {}
    starts = sorted(set(primary) | set(holdout) | set(deficient) | {BIG_START})
    harmonic = harmonic_rows(primes, starts)
    for p in starts:
        h = 1+isqrt(4*p)
        factored = factor_interval(p, h)
        full[p] = observe(p, h, factored, harmonic[p])
        if p != BIG_START:
            assert full[p].pi == bisect_right(primes,p+h)-bisect_right(primes,p)
        if p in RECORDS:
            r = full[p]
            print('record p,H,P,donor,error,log signed,main signed,centered,centered signed', p,h,r.pi,
                  *(float(s[0]) for s in (r.donor,r.small_error,r.log_signed,r.main_signed,r.centered,r.centered_signed)))
        if p in primary or p in holdout:
            interior = primes[bisect_right(primes,p)]-p-1
            assert 0 < interior <= h
            gap[p] = observe(p, interior, factored[:interior], harmonic[p])
            assert gap[p].pi == 0
    for label, starts in (('primary', primary), ('holdout', holdout), ('full low', deficient),
                          ('large witness', [BIG_START])):
        report(label, [full[p] for p in starts])
        if label in ('primary', 'holdout'):
            report(label+' interiors', [gap[p] for p in starts])
