"""Test the explicit B1_24 rough-composite baseline at threshold 23/100.

Run python3 -B research/scratch/b1_24_rough_gate.py. The empirical identity
is checked by matching the coefficient of each distinct marked prime divisor.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

from b1_23_richert_gate import RECORDS, SCALE, primes_to, scaled_log

CUTOFF = Fraction(23, 100)
WEIGHT_SCALE = 15093 * SCALE
HOLDOUT = (10_000_001, 10_002_000)
PRIMES = primes_to(isqrt(HOLDOUT[1] + isqrt(4 * HOLDOUT[1]) + 1))
log_floor = lru_cache(None)(scaled_log)


@lru_cache(None)
def factors(n):
    result = []
    for q in PRIMES:
        if q * q > n:
            break
        while n % q == 0:
            result.append(q)
            n //= q
    if n > 1:
        result.append(n)
    return tuple(result)


def weights(p, log_p):
    """Enclose w_q log(p) in units of 1/WEIGHT_SCALE for each marked q."""
    values = {}
    for q in PRIMES:
        if q * q >= p:
            break
        if q ** 6 <= p:
            continue
        log_q = log_floor(q)
        if 1_000_000 * log_q > 499_999 * (log_p + 1):
            break
        assert 1_000_000 * (log_q + 1) <= 499_999 * log_p
        if q ** 274 >= p ** 117:
            values[q] = (15093 * log_p, 15093 * (log_p + 1))
        else:
            values[q] = (54800 * log_q - 8307 * (log_p + 1),
                         54800 * (log_q + 1) - 8307 * log_p)
    return values


def signed_mass(counts, prime_count, weight, log_p, width):
    lower = sum(k * weight[q][0] for q, k in counts.items())
    upper = sum(k * weight[q][1] for q, k in counts.items())
    lower -= 3 * prime_count * 15093 * (log_p + 1)
    upper -= 3 * prime_count * 15093 * log_p
    return Fraction(lower, width * WEIGHT_SCALE), Fraction(upper, width * WEIGHT_SCALE)


def observe(p, width):
    log_p = log_floor(p)
    assert log_p // SCALE == (log_p + 1) // SCALE
    u = log_p // SCALE
    while u ** 6 > p:
        u -= 1
    density = prod(Fraction(q - 1, q) for q in PRIMES if q <= u)
    weight = weights(p, log_p)
    assert all(q > u for q in weight)

    all_marks, many_factor_marks, semiprime_marks = Counter(), Counter(), Counter()
    prime_count = rough = composites = 0
    for n in range(p + 1, p + width + 1):
        fs = factors(n)
        if len(fs) == 1:
            prime_count += 1
        if len(fs) == 2 and fs[0] in weight:
            semiprime_marks[fs[0]] += 1
        if fs[0] <= u:
            continue
        rough += 1
        composites += len(fs) >= 2
        marks = {q for q in fs if q in weight}
        all_marks.update(marks)
        if len(fs) >= 3:
            many_factor_marks.update(marks)

    # F minus observed R(3-sigma) equals W_m-3P identically.
    assert composites - rough == -prime_count
    assert all(all_marks[q] - many_factor_marks[q] == semiprime_marks[q] for q in weight)
    signed = signed_mass(semiprime_marks, prime_count, weight, log_p, width)

    # F log(p) = 3 log(p) times the rough composite count, less the
    # marked incidences on rough n with three or more prime factors.
    f_lo = 3 * 15093 * composites * log_p
    f_hi = 3 * 15093 * composites * (log_p + 1)
    for q, k in many_factor_marks.items():
        f_lo -= k * weight[q][1]
        f_hi -= k * weight[q][0]

    # Outward integer rounding once per prime bounds the reciprocal sum in
    # the explicit baseline V(U)(3 - sum w_q/q) log(p).
    sigma_lo = sum(lo // q for q, (lo, _) in weight.items())
    sigma_hi = sum(-(-hi // q) for q, (_, hi) in weight.items())
    baseline_lo = density * (3 * 15093 * log_p - sigma_hi) / WEIGHT_SCALE
    baseline_hi = density * (3 * 15093 * (log_p + 1) - sigma_lo) / WEIGHT_SCALE
    diff = (Fraction(f_lo, width * WEIGHT_SCALE) - baseline_hi,
            Fraction(f_hi, width * WEIGHT_SCALE) - baseline_lo)
    return p, prime_count, width, u, diff, signed


def extrema(rows, column, maximum):
    candidates = sorted(((r[column], r[0]) for r in rows), reverse=maximum)
    (lo, hi), p = candidates[0]
    others = [interval for interval, _ in candidates[1:]]
    assert (all(lo > v[1] for v in others) if maximum
            else all(hi < v[0] for v in others))
    return f'{float((lo+hi)/2):.9f} at {p}'


def report_shorter_windows(starts):
    samples = {kind: [] for kind in ('half', 'quarter', 'gap interior')}
    for p in starts:
        full = 1 + isqrt(4*p)
        next_prime = next(n for n in range(p+1, p+full+1) if len(factors(n)) == 1)
        for kind, width in (('half', full//2), ('quarter', full//4),
                            ('gap interior', next_prime-p-1)):
            samples[kind].append(observe(p, width))
    for kind, rows in samples.items():
        empty = [r for r in rows if r[1] == 0]
        print(kind, 'widths', (min(r[2] for r in rows), max(r[2] for r in rows)),
              'empty', len(empty), '/', len(rows))
        for group, sample in (('all', rows), ('empty', empty)):
            for statistic, i in (('explicit', 4), ('signed', 5)):
                assert all(r[i][1] <= CUTOFF or r[i][0] > CUTOFF for r in sample)
                bad = [r[0] for r in sample if r[i][0] > CUTOFF]
                print(kind, group, statistic, 'failures', len(bad), 'first three', bad[:3])


def report_narrow_band(starts):
    failures = [0, 0, 0]
    for p in starts:
        width = 1 + isqrt(4*p)
        lp = log_floor(p)
        w = weights(p, lp)
        narrow = set()
        for q in w:
            if q**5 <= p:
                continue
            lq = log_floor(q)
            if 2000*(lq+1) <= 999*lp:
                narrow.add(q)
            else:
                assert 2000*lq > 999*(lp+1)
        marked = Counter()
        primes = 0
        for n in range(p+1, p+width+1):
            fs = factors(n)
            primes += len(fs) == 1
            if len(fs) == 2 and fs[0] in narrow:
                marked[fs[0]] += 1
        raw = signed_mass(marked, 0, w, lp, width)
        signed = signed_mass(marked, primes, w, lp, width)
        total = (raw[0] + Fraction(primes*lp, width*SCALE),
                 raw[1] + Fraction(primes*(lp+1), width*SCALE))
        for i, (interval, cap) in enumerate(((total, Fraction(762, 10000)),
                                              (raw, Fraction(762, 10000)),
                                              (signed, Fraction(7, 100)))):
            lo, hi = interval
            assert lo > cap or hi <= cap
            failures[i] += (hi <= cap if i < 2 else lo > cap)
    print('narrow band (W+P)<=.0762, W<=.0762, (W-3P)>.07, normalized:',
          failures, 'among', len(starts))


def report(label, starts):
    rows = [observe(p, 1 + isqrt(4*p)) for p in starts]
    print(label, 'starts', len(rows), 'evaluated window entries', sum(r[2] for r in rows),
          'prime-free windows', sum(r[1] == 0 for r in rows))
    for name, idx in [('F minus explicit baseline', 4), ('W_m minus 3P', 5)]:
        assert all(hi <= CUTOFF or lo > CUTOFF for lo, hi in (r[idx] for r in rows))
        failed = [r[0] for r in rows if r[idx][0] > CUTOFF]
        print(name, 'failures', len(failed), 'first ten', failed[:10],
              'min', extrema(rows, idx, False), 'max', extrema(rows, idx, True))
    deviations = [(p, (explicit[0] - signed[1], explicit[1] - signed[0]))
                  for p, _, _, _, explicit, signed in rows]
    print('observed minus explicit baseline, min', extrema(deviations, 1, False),
          'max', extrema(deviations, 1, True))
    prime_rates = [(p, (Fraction(k * log_floor(p), width * SCALE),
                        Fraction(k * (log_floor(p) + 1), width * SCALE)))
                   for p, k, width, _, _, _ in rows]
    for threshold in (Fraction(4, 5), Fraction(802, 1000), Fraction(984, 1000)):
        assert all(hi < threshold or lo >= threshold for _, (lo, hi) in prime_rates)
        print('normalized prime counts below', float(threshold),
              sum(hi < threshold for _, (_, hi) in prime_rates))
    print('minimum normalized prime count', extrema(prime_rates, 1, False))
    print('largest enclosure width', float(max(hi - lo for r in rows for lo, hi in r[4:])))
    for p, primes, width, u, explicit, signed in rows:
        if p in RECORDS:
            print('record', p, 'P', primes, 'H', width, 'U', u, 'explicit',
                  f'{float(sum(explicit)/2):.9f}', 'signed', f'{float(sum(signed)/2):.9f}')
    report_narrow_band(starts)
    report_shorter_windows(starts)


if __name__ == '__main__':
    report('primary', sorted(set(RECORDS) | {p for p in primes_to(10000) if p >= 1000}))
    report('holdout', [p for p in range(HOLDOUT[0], HOLDOUT[1] + 1) if len(factors(p)) == 1])
