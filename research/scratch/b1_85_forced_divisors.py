"""Signed Vaughan Type II contributions on the complete 2, 3 and 6 partner rows."""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt, prod

from b1_23_richert_gate import primes_to
from b1_31_visible_cofactor_rows import RECORDS, S, lg, segment
from b1_55_pair_debit import G, add, flip, overlap
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import positive_semi
from b1_84_rough_debit import directed_product_ratio, first_three
from b1_84_vaughan_partners import NAMED, mobius


GROUPS = ("2", "3", "6", "union")
ZERO = (0, 0)


@dataclass
class Row:
    count: int = 0
    positive_count: int = 0
    negative_count: int = 0
    positive: tuple[int, int] = ZERO
    negative: tuple[int, int] = ZERO

    def record(self, signed):
        self.count += 1
        if signed[0] > 0:
            self.positive_count += 1
            self.positive = add(self.positive, signed)
        elif signed[1] < 0:
            self.negative_count += 1
            self.negative = add(self.negative, signed)
        else:
            assert signed == ZERO, "ambiguous sign"

    def signed(self):
        return add(self.positive, self.negative)


def coefficients(k, factors, U, mu):
    """Recover every prime-log coefficient directly and independently by subtraction."""
    result = []
    divisors = [(d, m) for d, m in mu if k % d == 0]
    for ell, exponent in factors.items():
        lower_log = 0
        for d, m in divisors:
            remaining, valuation = d, 0
            while remaining % ell == 0:
                remaining //= ell
                valuation += 1
            lower_log += m * (exponent - valuation)
        lower_mangoldt = 0
        raw = 0
        power = 1
        for _ in range(exponent):
            power *= ell
            a = k // power
            truncated = sum(m for d, m in divisors if a % d == 0)
            if power <= U:
                lower_mangoldt -= truncated
            else:
                raw += int(a == 1) - truncated
        lambda_coefficient = int(len(factors) == 1)
        single = lambda_coefficient * int(k <= U)
        assert raw == lambda_coefficient - lower_log - lower_mangoldt - single
        result.append((ell, raw))
    return result


def weighted_row(logs, weight, H):
    lower = upper = 0
    for ell, c in logs:
        left = c * lg(ell)
        right = left + c
        lower += min(left, right)
        upper += max(left, right)
    products = [w * x for w in weight for x in (lower, upper)]
    return min(products) // (H * S), -(-max(products) // (H * S))


def finite_test(p):
    H = 1 + isqrt(4 * p)
    U = integer_root(p**49, 1000)
    small = integer_root(p, 6)
    mark = integer_root(p**19, 100)
    limit = isqrt(p)
    lp = lg(p)
    assert segment(p - 1, 1) == [[p]]
    mu = [(d, mobius(d)) for d in range(1, U + 1) if mobius(d)]

    @lru_cache(None)
    def normalized_weight(q):
        logq = lg(q)
        weight = (
            positive_semi(q, p)
            if q <= mark
            else (G + 2 * G * logq // (lp + 1), G - (-2 * G * (logq + 1) // lp))
        )
        return directed_product_ratio(
            weight, (lp, lp + 1), (lp - logq - 1, lp - logq + 1)
        )

    rows = {group: Row() for group in GROUPS}
    incidence_count = 0
    largest_width = 0
    for j, primes in enumerate(segment(p, H), 1):
        n = p + j
        factorization = Counter(primes)
        for q in factorization:
            if not small < q <= limit:
                continue
            k = n // q
            assert k > q
            incidence_count += 1
            if k % 2 and k % 3:
                continue
            factors = factorization.copy()
            factors[q] -= 1
            if not factors[q]:
                del factors[q]
            signed = weighted_row(
                coefficients(k, factors, U, mu), normalized_weight(q), H
            )
            largest_width = max(largest_width, signed[1] - signed[0])
            for group in ("2", "3", "6"):
                if k % int(group) == 0:
                    rows[group].record(signed)
            rows["union"].record(signed)

    independent = dict.fromkeys((1, 2, 3, 6), 0)
    for q in primes_to(limit):
        if q > small:
            for d in independent:
                independent[d] += (p + H) // (q * d) - p // (q * d)
    assert independent[1] == incidence_count
    for d in (2, 3, 6):
        assert independent[d] == rows[str(d)].count
    assert rows["union"].count == independent[2] + independent[3] - independent[6]
    for attr in ("positive_count", "negative_count", "positive", "negative"):
        two, three, six, union = (getattr(rows[key], attr) for key in GROUPS)
        if isinstance(union, int):
            assert two + three - six == union
        else:
            assert overlap(add(add(two, three), flip(six)), union)
    widths = [row.signed()[1] - row.signed()[0] for row in rows.values()]
    assert max(widths + [largest_width]) * 10**12 < G
    return U, incidence_count, rows, max(widths)


def fails_tracer(box):
    limit = G // 20
    if -limit <= box[0] and box[1] <= limit:
        return False
    assert box[0] > limit or box[1] < -limit, "undecided tracer"
    return True


def show(box):
    return f"{(box[0] + box[1]) / (2 * G):.6f}"


def first_escaping_cutoff_witness():
    """Certify an individual positive short incidence coprime to 6 at U=7."""
    p = 350010500010500071
    q, large = 100003, 100000000003
    factors_of_predecessor = (2, 3, 3, 5, 7, 19, 182059, 160610809)
    assert prod(factors_of_predecessor) == p - 1
    for prime in {*factors_of_predecessor, q, large}:
        assert prime >= 2 and all(prime % d for d in range(2, isqrt(prime) + 1))
    # The residue 7 has order p-1. Lagrange's theorem forces phi(p)=p-1.
    assert pow(7, p - 1, p) == 1
    for prime in set(factors_of_predecessor):
        assert gcd(pow(7, (p - 1) // prime, p) - 1, p) == 1
    k = 35 * large
    n = q * k
    assert n - p == 244 and n <= p + 1 + isqrt(4 * p)
    assert 7**1000 <= p**49 < 8**1000
    labels = [r for r in (5, 7, q, large) if r**6 > p and r * r <= p]
    assert labels == [q] and gcd(k, 6) == 1
    mu = [(d, mobius(d)) for d in range(1, 8)]
    actual = coefficients(k, {5: 1, 7: 1, large: 1}, 7, mu)
    assert actual == [(5, 0), (7, 0), (large, 1)]
    return p, n, q, k, large


if __name__ == "__main__":
    print(
        "single escaping U=7 incidence (p,n,q,k,positive log base)",
        first_escaping_cutoff_witness(),
    )
    hold = first_three()
    failures = Counter()
    total = Counter()
    max_width = 0
    for p in (*RECORDS, *NAMED, hold):
        U, all_labels, rows, width = finite_test(p)
        max_width = max(max_width, width)
        total["all"] += all_labels
        for group, row in rows.items():
            failures[group] += fails_tracer(row.signed())
            total[group] += row.count
        print(
            p,
            U,
            all_labels,
            [(key, row.count, show(row.signed())) for key, row in rows.items()],
            flush=True,
        )
        if p == hold:
            for key, row in rows.items():
                print(
                    "hold",
                    key,
                    "positive",
                    row.positive_count,
                    show(row.positive),
                    "negative",
                    row.negative_count,
                    show(row.negative),
                    "zero",
                    row.count - row.positive_count - row.negative_count,
                )
    print(
        "failures",
        dict(failures),
        "incidences",
        dict(total),
        "max width",
        max_width / G,
    )
