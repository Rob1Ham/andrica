"""Audit finite-prime CRT covers at the actual height of a prime start.

Run python3 -B research/scratch/b3_01_crt_height.py. All tests are exact.
H(p) = 1 + isqrt(4*p). Covering p+i requires a *proper* prime divisor
of p+i in the allowed wheel. A common divisor with the wheel need not
certify compositeness when the covered integer is itself a wheel prime.

Table 1 of Ziller and Morack, https://arxiv.org/pdf/1611.03310#page=23,
gives j(19#)=34, j(43#)=90, j(251#)=858. The last two are inputs. The
19# period is also exhausted directly, independently of the table.
"""

from math import gcd, isqrt, prod

from b1_23_richert_gate import RECORDS, primes_to


JACOBSTHAL = {19: 34, 43: 90, 251: 858}
CRT_START = 1_173_441_490_596_317


def width(p):
    return isqrt(4 * p) + 1


def smallest_factor(n):
    """Trial division through sqrt(n), returning n itself for a prime."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for d in range(5, isqrt(n) + 1, 6):
        if n % d == 0:
            return d
        if n % (d + 2) == 0:
            return d + 2
    return n


def marked_sites(primes, stop, proper):
    marks = bytearray(stop + 1)
    for q in primes:
        start = 2 * q if proper else q
        if start <= stop:
            marks[start::q] = b'\x01' * (1 + (stop - start) // q)
    return marks


def check_small_period():
    primes = primes_to(19)
    modulus = prod(primes)
    marks = marked_sites(primes, modulus, proper=False)
    # Residues 1 and M-1 are coprime; a run crossing M has length one.
    length = JACOBSTHAL[19] - 1
    assert marks[1] == marks[modulus-1] == 0 and marks[modulus] == 1
    witness = marks.find(b'\x01' * length, 1)
    assert witness > 0 and b'\x01' * (length + 1) not in marks
    print(f"19# independent full period: M={modulus}, max={length}, "
          f"first covered interval [{witness},{witness+length-1}]")


def check_small_moduli():
    # The squarefree exceptions to the direct comparison of (2^k-1)^2
    # with Q, where k counts the distinct primes of Q.
    for modulus, expected_gap in ((6, 4), (30, 6), (42, 6), (210, 10)):
        units = [i for i in range(1, modulus) if gcd(i, modulus) == 1]
        cyclic_next = units[1:] + [units[0] + modulus]
        assert max(b - a for a, b in zip(units, cyclic_next)) == expected_gap
        assert (expected_gap - 1)**2 <= modulus or modulus == 6


def first_escape(marks, p, h):
    """First unmarked offset through h; h+1 means that all h offsets are marked."""
    index = marks.find(b'\0', p + 1, p + h + 1)
    return index - p if index >= 0 else h + 1


def check_all_starts(largest_factor, jacobsthal):
    length = jacobsthal - 1
    # H(p) <= L iff 4p < L^2, including integer endpoints.
    cap = (length**2 - 1) // 4
    assert width(cap) <= length < width(cap + 1)
    stop = cap + width(cap)
    eligible = primes_to(cap)
    primes = primes_to(largest_factor)
    proper = marked_sites(primes, stop, proper=True)
    raw = marked_sites(primes, stop, proper=False)
    for q in primes:
        if q <= stop:
            assert raw[q] and not proper[q]
    full = raw_full = composite_escape = 0
    best_numer, best_denom, best_prime = 0, 1, None
    for p in eligible:
        h = width(p)
        offset = first_escape(proper, p, h)
        if offset == h + 1:
            full += 1
        else:
            m = p + offset
            if smallest_factor(m) < m:
                composite_escape += 1
        raw_full += first_escape(raw, p, h) == h + 1
        prefix = offset - 1
        if prefix * best_denom > best_numer * h:
            best_numer, best_denom, best_prime = prefix, h, p
    print(f"q<={largest_factor}: j={jacobsthal}, L={length}, cap={cap}, "
          f"eligible starts={len(eligible)}, proper covers={full}, "
          f"raw-gcd covers={raw_full}, composite first escapes={composite_escape}, "
          f"maximum proper prefix/H={best_numer}/{best_denom} at p={best_prime}")
    assert full == 0


def check_old_witness():
    x = CRT_START
    wheel = primes_to(43)
    modulus = prod(wheel)
    gap = 104
    # For every prime r | n, the order of 2 mod r divides n-1 and
    # fails to divide (n-1)/q for each listed q. Thus every such q
    # divides the order, and r >= 1 + product(q) > sqrt(n). These
    # certificates use only trial division of leaves up to 299011.
    certified = set()
    for n, factors in (
        (6_822_334_247_653, (8231, 299011)),
        (1_047_023_833, (108793,)),
        (x, (6_822_334_247_653,)),
        (x + gap, (1_047_023_833,)),
    ):
        assert len(set(factors)) == len(factors) and prod(factors)**2 > n
        assert pow(2, n - 1, n) == 1
        for q in factors:
            assert q in certified or smallest_factor(q) == q
            assert (n - 1) % q == 0
            assert gcd(pow(2, (n - 1) // q, n) - 1, n) == 1
        certified.add(n)
    assert 0 < x < modulus
    assert gcd(x, modulus) == 1
    i = 1
    while gcd(x + i, modulus) > 1:
        i += 1
    assert i == 90 and x + 1 > wheel[-1]
    tail = []
    for j in range(i, gap):
        m = x + j
        d = smallest_factor(m)
        assert 1 < d < m and m % d == 0
        tail.append((j, d))
    assert width(x) == 68_511_065
    assert (gap - 1)**2 < 4*x
    print(f"Original CRT: M={modulus}, least positive start={x}, "
          f"wheel prefix={i-1}, next prime={x+gap}, gap={gap}, H={width(x)}")
    print("Extension from first wheel escape to next prime, (offset, least divisor):",
          tail)


def check_records():
    print("Record p, H, actual prime gap, proper prefix (43#), proper prefix (251#)")
    for p in RECORDS:
        assert smallest_factor(p) == p
        factors = []
        for i in range(1, width(p) + 1):
            n = p + i
            d = smallest_factor(n)
            if d == n:
                break
            factors.append(d)
        else:
            raise AssertionError(f"No prime through p+H for record {p}")
        prefixes = [next((j for j, d in enumerate(factors) if d > cap), len(factors))
                    for cap in (43, 251)]
        print(p, width(p), len(factors) + 1, *prefixes)


if __name__ == "__main__":
    check_small_moduli()
    check_small_period()
    for y, value in JACOBSTHAL.items():
        check_all_starts(y, value)
    check_records()
    check_old_witness()
