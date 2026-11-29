"""Exact paired counts for A1_12. Run with Python 3."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import isqrt

RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
STARTS = tuple(sorted(set(RECORDS + (1009, 10007, 100003, 1000003, 10000019, 9000000001))))


def primes_to(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if flags[d]:
            start = d * d
            flags[start::d] = bytes((limit - start) // d + 1)
    return flags


def least_factor(n, primes):
    if primes[n]:
        return n
    return next(d for d in range(2, isqrt(n) + 1) if n % d == 0)


def pairs_in_interval(labels, start, width):
    return sum(bisect_right(labels, (start + width) // q)
               - bisect_right(labels, start // q) for q in labels)


def direct_count(labels, start, width):
    return sum(start < q * r <= start + width for q in labels for r in labels)


def cube_gate(primes, starts, label):
    counts = Counter()
    worst = None
    for p in starts:
        left, right = 0, isqrt(p) + 1
        while left + 1 < right:
            mid = (left + right) // 2
            if (41 * mid)**3 <= 40**3 * p:
                left = mid
            else:
                right = mid
        labels = [q for q in range(max(2, left+1), 21*left//20+1) if primes[q]]
        for j in (1, 4, 16):
            h = max(1, isqrt(p) // j)
            mass = []
            for width in (h, 8*h):
                upper = p+width
                raw = sum(bisect_right(labels, upper//(q*r)) - bisect_right(labels, p//(q*r))
                          for q in labels for r in labels)
                cubes = sum(p < q**3 <= upper for q in labels)
                value = sum(p < q*r*t <= upper for q in labels for r in labels
                            for t in labels if q < r and q <= t)
                assert raw - cubes == 3*value
                counts['ordered prime tuples'] += value
                mass.append(value)
            score = Fraction(abs(8*mass[0]-mass[1])*(p.bit_length()-1),8*h)
            counts['windows'] += 1
            counts['empty short'] += mass[0] == 0
            counts['exceeds unit'] += score > 1
            if worst is None or score > worst[0]:
                worst = (score, p, j, mass)
    print(label, dict(counts), "largest scaled discrepancy", worst)


def main():
    primes = primes_to(2 * isqrt(max(STARTS)) + 2)
    cube_gate(primes, STARTS, "ordered prime cube, standard starts")
    anchors = set()
    large = [q for q in range(500, 2000) if primes[q]]
    for i in range(0, len(large)-2, 7):
        q, r, t = large[i:i+3]
        if 100*t > 102*q:
            continue
        for n in (q*r*r, q*r*t):
            v = n-1
            while any(v % d == 0 for d in range(2, isqrt(v)+1)):
                v -= 1
            anchors.add(v)
    cube_gate(primes, sorted(anchors), "ordered prime cube, starts before marked products")
    stats = Counter()
    worst = {}
    for p in STARTS:
        assert all(p % d for d in range(2, isqrt(p) + 1))
        # Center the box at sqrt(p), so that the windows sample its interior.
        lo = isqrt(1600 * p) // 41
        hi = 21 * lo // 20
        site = list(range(max(lo + 1, 2), hi + 1))
        supports = {
            "prime": [n for n in site if primes[n]],
            "rough": [n for n in site if least_factor(n, primes) ** 12 > p],
            "integer": site,
        }
        for name, labels in supports.items():
            for j in (1, 4, 16):
                h = max(1, isqrt(p) // j)
                short = pairs_in_interval(labels, p, h)
                long = pairs_in_interval(labels, p, 8 * h)
                blocks = sum(pairs_in_interval(labels, p + k * h, h) for k in range(8))
                assert long == blocks and 0 <= short <= long
                if p in RECORDS:
                    assert (short, long) == (direct_count(labels, p, h), direct_count(labels, p, 8*h))
                    stats[name, "direct"] += 1
                error = Fraction(abs(8 * short - long), 8)
                scaled = error * (p.bit_length() - 1) / h
                assert error <= max(short, Fraction(long, 8))
                stats[name, "cases"] += 1
                stats[name, "empty short"] += short == 0
                stats[name, "exceeds unit"] += scaled > 1
                if name not in worst or scaled > worst[name][0]:
                    worst[name] = (scaled, p, j, short, long)
    for name in ("prime", "rough", "integer"):
        print(name, {key: stats[name,key] for key in ("cases", "direct", "empty short", "exceeds unit")},
              "largest scaled absolute discrepancy and p,j,short,long", worst[name])

    # Without roughness the average raw count is of order h, even in a fixed narrow box.
    Q, h = 4000, 50
    labels = list(range(Q + 1, 21 * Q // 20 + 1))
    left, right = (Q + 1)**2 - h, labels[-1]**2 - 1
    total = len(labels)**2 * h
    assert min(labels)**2 - h >= left and max(labels)**2 - 1 <= right
    print("integer-start average raw mass divided by h", Fraction(total, (right-left+1)*h),
          "pairs",len(labels)**2,"starts",right-left+1)


if __name__ == "__main__":
    main()
