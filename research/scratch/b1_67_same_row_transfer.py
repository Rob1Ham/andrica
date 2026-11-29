"""B1_67. Test bounded transfers on actual rows at the B1_64 starts.

A transfer deletes one true triple and adds one unit at a distinct physical
recipient in the same (q,b,block) class. A recipient may accept up to 64 units.
Run with --details to print each finite case. The second tag band changes the
upper endpoint by a fixed factor, useful on the finite panel.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify

CAPACITY = 64


def cut(p, numerator, denominator):
    return integer_root(p**numerator, denominator)


def gate(p, h, fs, widened):
    block = cut(p, 497, 1000)
    z, v = cut(p, 1, 6), cut(p, 19, 100)
    middle, top = cut(p, 23, 100), cut(p, 39, 100)
    cut_271 = cut(p, 271, 1000)
    small = cut(p, 3, 100)
    tag_minimum = cut(p, 31, 1000)
    tag_maximum = integer_root((4 if widened else 1)**1000 * p**39, 1000)
    donors, recipients, changes = defaultdict(list), defaultdict(list), Counter()
    all_credit, removed_credit = (0, 0), (0, 0)
    for index, factors in enumerate(fs[:h]):
        if len(factors) == 3:
            q, b, c = factors
            if z < q <= v < b < c and b <= top:
                credit = flip(classify(p + index + 1, factors, [q]))
                all_credit = add(all_credit, credit)
                if b <= middle and c > top:
                    donors[q, b, index // block].append((index, credit))
        elif len(factors) == 4:
            r, q, b, partner = factors
            if tag_minimum < r <= min(z, tag_maximum) and z < q <= v < b <= middle and partner > top:
                recipients[q, b, index // block].append(index)

    for row, source in donors.items():
        targets = recipients.get(row, [])
        limit = min(len(source), CAPACITY * len(targets))
        for j, (index, credit) in enumerate(source[:limit]):
            changes[index] -= 1
            changes[targets[j // CAPACITY]] += 1
            removed_credit = add(removed_credit, credit)

    # Reconstruct row incidences from the factorization of each changed site.
    # The divisor-1 rows balance per block. Every higher allowed divisor row is
    # exactly zero on the changes since both remaining partner types are rough.
    differences = Counter()
    tag_increase = 0
    for index, delta in changes.items():
        factors = fs[index]
        qs = [f for f in factors if z < f <= v]
        bs = [f for f in factors if v < f <= top]
        assert len(qs) == len(bs) == 1 and len(set(factors)) == len(factors)
        assert all(f > small for f in factors if f not in qs + bs)
        assert sum(v < f <= cut_271 for f in factors) == 1
        tag_increase += delta * sum(tag_minimum < f <= min(z, tag_maximum) for f in factors)
        differences[qs[0], bs[0], index // block] += delta
        assert -1 <= delta <= CAPACITY
    assert not any(differences.values()) and sum(changes.values()) == 0
    assert tag_increase == sum(d < 0 for d in changes.values())
    norm = (Fraction(lg(p), h*S*G), Fraction(lg(p)+1, h*S*G))
    raw = all_credit[0]*norm[0], all_credit[1]*norm[1]
    remaining = add(all_credit, flip(removed_credit))
    after = remaining[0]*norm[0], remaining[1]*norm[1]
    threshold = Fraction(3, 100)
    assert all(hi-lo < Fraction(1, 10**15) and (hi < threshold or lo >= threshold)
               for lo, hi in (raw, after))
    counts = Counter(windows=1, donors=sum(map(len, donors.values())),
                     recipients=sum(map(len, recipients.values())),
                     moved=tag_increase,
                     active=int(bool(changes)), genuine_pass=int(raw[0] >= threshold),
                     model_pass=int(after[0] >= threshold),
                     switched=int(after[1] < threshold <= raw[0]))
    return counts, float(sum(raw)/2), float(sum(after)/2), min(z, tag_maximum)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--details', action='store_true')
    details = parser.parse_args().details
    flags, _ = mangoldt_sieve(10_000_000)
    sample = {flags.find(b'\x01', 10**d + 9*i*10**d//32) for d in range(3, 7) for i in range(32)}
    starts = sample | set(RECORDS) | {flags.rfind(b'\x01', 0, 10_000_001), 10_000_019, 1_300_000_003, LARGE}
    assert len(starts) == 141
    totals = defaultdict(Counter)
    for p in sorted(starts):
        H = 1 + isqrt(4*p)
        factors = factor_interval(p, H)
        short = next(i for i, fs in enumerate(factors) if len(fs) == 1)
        for width, h in [('full', H), ('gap', short)]:
            for name, widened in [('literal', False), ('widened', True)]:
                counts, raw, after, top = gate(p, h, factors, widened)
                totals[width, name].update(counts)
                if details or counts['switched'] or p in set(RECORDS) | {LARGE}:
                    print(p, width, h, name, 'max_tag', top, dict(counts),
                          'true/model', round(raw, 9), round(after, 9))
    for key, counts in sorted(totals.items()):
        print('total', key, dict(counts))


if __name__ == '__main__':
    main()
