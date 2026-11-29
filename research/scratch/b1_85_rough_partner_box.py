"""Finite same-start debit on the B1_85 three-prime box; standard library."""

from math import isqrt

from b1_31_visible_cofactor_rows import RECORDS, S, lg, segment
from b1_55_pair_debit import G, add, overlap
from b1_84_vaughan_partners import NAMED


def normalized_debit(H, log_p, log_q, log_k):
    # w(q) log(p) = log(p) + 2 log(q) throughout this box.
    lo, hi = log_k
    floor = G * (log_p + 2 * log_q) * lo // (H * S * (log_p - log_q + 1))
    upper_numer = G * (log_p + 2 * log_q + 3) * hi
    ceiling = -(-upper_numer // (H * S * (log_p - log_q - 1)))
    return floor, ceiling


def audit(p):
    H = 1 + isqrt(4 * p)
    log_p = lg(p)
    total = (0, 0)
    count = 0
    assert segment(p - 1, 1) == [[p]]
    for j, factors in enumerate(segment(p, H), 1):
        if len(factors) != 3:
            continue
        r, q, b = factors
        if not (r < q < b and p < r**20 <= p**3 and p < q**5 <= p**2):
            continue
        k = (p + j) // q
        # Both factors exceed U. The only raw contributions at q are -log r and -log b.
        assert r**1000 > p**49 and k == r * b
        log_k, log_q = lg(k), lg(q)
        direct = normalized_debit(H, log_p, log_q, (log_k, log_k + 1))
        by_factors = lg(r) + lg(b)
        separate = normalized_debit(H, log_p, log_q, (by_factors, by_factors + 2))
        assert overlap(direct, separate)
        count += 1
        total = add(total, direct)
    cutoff = 142 * G // 100
    assert total[0] >= cutoff or total[1] < cutoff
    assert (total[1] - total[0]) * 10**12 < G
    return count, total, total[1] < cutoff


if __name__ == "__main__":
    starts = (*RECORDS, *NAMED, 5459696059)
    rows = []
    for p in starts:
        count, box, failed = audit(p)
        rows.append((p, count, box, failed))
        print(
            p,
            "triples",
            count,
            "debit/N",
            (box[0] + box[1]) / (2 * G),
            "below 1.42",
            failed,
        )
    print(
        "total triples",
        sum(row[1] for row in rows),
        "failures",
        sum(row[3] for row in rows),
    )
    print(
        "minimum",
        min(row[2][0] for row in rows) / G,
        "maximum",
        max(row[2][1] for row in rows) / G,
    )
    print("maximum enclosure width", max(row[2][1] - row[2][0] for row in rows) / G)
