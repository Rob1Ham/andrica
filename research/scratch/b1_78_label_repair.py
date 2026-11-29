"""Finite per-prime repair of the balanced-semiprime transfer, with a log moment."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, divisors, lg
from b1_55_pair_debit import add, flip
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify
from b1_74_unmarked_triples import above, normalized, scale
from b1_77_balanced_pair_bound import panel


def mean_bounds(values):
    return (
        F(sum(v[0] for v in values), len(values)),
        F(sum(v[1] for v in values), len(values)),
    )


def log_mass(fs, cutoff, lower=0):
    powers = Counter(fs)
    retained = 1
    for prime, exponent in powers.items():
        power = 1
        for _ in range(exponent):
            power *= prime
            if power > cutoff:
                break
            if lower < power:
                retained *= prime
    return lg(retained), lg(retained) + int(retained != 1)


def audit(p, width, factors):
    sixth = integer_root(p, 6)
    marked = integer_root(p**19, 100)
    floor = integer_root(p**12, 25)
    top = integer_root(p**247, 500)
    cutoff = integer_root(p**23, 50)
    partner_cutoff = integer_root(p**53, 100)
    partner_gains = defaultdict(list)
    primes = 0
    rows = defaultdict(list)
    donors = defaultdict(list)
    high, low = [], []
    genuine = (0, 0)
    raw_pairs = 0
    for offset, fs in enumerate(factors[:width], 1):
        n = p + offset
        if len(fs) == 1:
            primes += 1
        if fs[0] > sixth and len(set(fs)) == len(fs):
            marks = [r for r in fs if r <= marked]
            j = classify(n, fs, marks)
            if len(fs) != 3 or len(marks) != 1:
                genuine = add(genuine, j)
            if len(fs) == 2 and floor < fs[0] <= top:
                assert not marks and n % 2 and fs[1] > top and fs[0] > cutoff
                rows[fs[0]].append(j)
                partner_gains[fs[0]].append(log_mass(fs[1:], partner_cutoff, cutoff))
        pairs = sum(d > floor for d in divisors(fs, top))
        raw_pairs += pairs
        if fs[0] != 2 or sixth < 2:
            continue
        logs = log_mass(fs, cutoff)
        if fs[-1] <= sixth and logs[0] == lg(n):
            high.append((logs, pairs))
        elif len(fs) == 2 and fs[1] > max(marked, top, cutoff):
            assert fs[1] > partner_cutoff and (cutoff >= 2 or partner_cutoff < 2)
            low.append((logs, pairs))
        elif floor < fs[-1] <= top and fs[-2] <= sixth:
            tail = log_mass(fs[:-1], partner_cutoff, cutoff)
            donors[fs[-1]].append((logs, pairs, tail))
    sources = {q: min(19 * len(sites), len(donors[q])) for q, sites in rows.items()}
    supply = sum(sources.values())
    chosen = min(primes, supply)
    stats = Counter(
        windows=1,
        capacity=supply,
        receivers=sum(map(len, rows.values())),
        donor_sites=sum(len(donors[q]) for q in rows),
        primes=primes,
    )
    diagnostics = None
    if not chosen or not low or not high:
        stats["missing_restore"] = int(chosen > 0)
        return stats, diagnostics
    ratio = F(chosen, supply)
    average = (0, 0)
    count_change = F(chosen)
    gain = (0, 0)
    partner_delta = (0, 0)
    for q, capacity in sources.items():
        if not capacity:
            continue
        mass = ratio * capacity
        added_per_site = mass / len(rows[q])
        removed_per_site = mass / len(donors[q])
        assert (
            mass == added_per_site * len(rows[q]) == removed_per_site * len(donors[q])
        )
        assert added_per_site <= 19 and removed_per_site <= 1
        gain = add(gain, scale(tuple(map(sum, zip(*rows[q]))), added_per_site))
        average = add(
            average, scale(mean_bounds([s[0] for s in donors[q]]), mass / chosen)
        )
        row_tail = add(
            mean_bounds(partner_gains[q]), flip(mean_bounds([s[2] for s in donors[q]]))
        )
        partner_delta = add(partner_delta, scale(row_tail, mass))
        count_change -= removed_per_site * sum(s[1] for s in donors[q])
    lo = mean_bounds([t[0] for t in low])
    hi = mean_bounds([t[0] for t in high])
    assert lo[1] < hi[0]
    if average[0] <= lo[1] or average[1] >= hi[0]:
        stats["unbracketed"] = 1
        return stats, diagnostics
    # A uniform mixture on the two supports matches the exact real moment.
    # Outward enclosures suffice to certify that both mixing weights are positive.
    frac = (
        (average[0] - lo[1]) / (hi[1] - lo[0]),
        (average[1] - lo[0]) / (hi[0] - lo[1]),
    )
    assert 0 < frac[0] <= frac[1] < 1
    low_pairs = F(sum(t[1] for t in low), len(low))
    high_pairs = F(sum(t[1] for t in high), len(high))
    raw_changes = sorted(
        count_change + chosen * (low_pairs + x * (high_pairs - low_pairs)) for x in frac
    )
    assert raw_changes[1] - raw_changes[0] < F(1, 10**13)
    assert (
        raw_changes[1] < 0
        or raw_changes[0] > 0
        or raw_changes[0] == raw_changes[1] == 0
    )
    assert partner_delta[1] - partner_delta[0] < S * width * F(1, 10**15)
    assert partner_delta[0] > 0 or partner_delta[1] < 0 or partner_delta == (0, 0)
    before = above(normalized(genuine, p, width), F(2826, 1000))
    after = above(normalized(add(genuine, gain), p, width), F(2826, 1000))
    stats.update(
        repaired=1,
        moved=chosen,
        fully_erased=int(primes == chosen),
        upper_fail=int(after),
        new_upper_fail=int(after and not before),
        unsifted_positive=int(raw_changes[0] > 0),
        unsifted_negative=int(raw_changes[1] < 0),
        partner_positive=int(partner_delta[0] > 0),
        partner_negative=int(partner_delta[1] < 0),
    )
    # On even sites the entire band-incidence change is exactly -chosen.
    diagnostics = (
        primes,
        chosen,
        raw_pairs,
        float(raw_changes[0]),
        float(frac[0]),
        float(normalized(add(genuine, gain), p, width)[0]),
        float(partner_delta[0] / (S * width)),
    )
    return stats, diagnostics


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    detail = parser.parse_args().details
    groups = defaultdict(Counter)
    for p in panel():
        h = 1 + isqrt(4 * p)
        factors = factor_interval(p, h)
        gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
        for kind, width in [("full", h), ("interior", gap)]:
            stats, row = audit(p, width, factors)
            groups[kind].update(stats)
            if detail or p in (*RECORDS, LARGE):
                print(
                    p,
                    kind,
                    dict(stats),
                    "P, moved, pairs, pair gain, high fraction, upper, partner moment gain/width",
                    row,
                )
    for kind, counts in groups.items():
        print("total", kind, dict(counts))


if __name__ == "__main__":
    main()
