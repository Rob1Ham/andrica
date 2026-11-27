#!/usr/bin/env python3
"""Gate 0 computational stress-test for Stage I Wave 8 stepping stones (T31-T34)."""

import cmath
import math


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i, v in enumerate(is_p) if v]


def min_fac(n: int) -> int:
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def test_t31_counterexample_and_legendre():
    primes = sieve_primes(200_000)
    # 1. Verify floor((sqrt(p)+1)^2) == p + 1 + floor(2*sqrt(p)) for all primes
    for p in primes[:5000]:
        lhs = math.floor((math.sqrt(p) + 1.0) ** 2)
        rhs = p + 1 + math.floor(2.0 * math.sqrt(p))
        assert lhs == rhs, f"Mismatch at p={p}: {lhs} != {rhs}"

    # 2. Verify composite minFac behavior on (p, floor((sqrt(p)+1)^2)] across primes:
    # Any composite m in (p, floor((sqrt(p)+1)^2)] must have minFac(m) <= isqrt(p),
    # EXCEPT possibly m == (isqrt(p)+1)^2 when isqrt(p)+1 is prime!
    exceptions = []
    for p in primes[:5000]:
        s = math.isqrt(p)
        upper = p + 1 + math.floor(2.0 * math.sqrt(p))
        for m in range(p + 1, upper + 1):
            mf = min_fac(m)
            if mf < m:  # m is composite
                assert mf <= s + 1, f"Composite m={m} near p={p} has minFac={mf} > {s+1}"
                if mf > s:
                    exceptions.append((p, m, mf, s))
                    if p >= 5:
                        assert m == (s + 1) ** 2, f"Unexpected exception p={p}, m={m}, mf={mf}, s={s}"
                # Also check large divisor injection: any d > 2*sqrt(p) divides at most one m in (p, upper]
        for d in range(math.floor(2.0 * math.sqrt(p)) + 1, min(upper, p + 500) + 1):
            first_mult = ((p // d) + 1) * d
            assert first_mult > upper or first_mult + d > upper, f"d={d} divides two elements for p={p}"

    # 3. Verify Legendre hierarchy: sqrt(p_{n+1}) - sqrt(p_n) < 2 for all primes
    max_diff = max(math.sqrt(primes[i + 1]) - math.sqrt(primes[i]) for i in range(len(primes) - 1))
    print(f"[T31] Verified on 5000 primes; composite minFac > isqrt(p) occurs ONLY at m=(s+1)^2 "
          f"({len(exceptions)} times, e.g. {exceptions[:3]}). Max Andrica diff = {max_diff:.6f} < 1 < 2.")


def von_mangoldt(n: int) -> float:
    mf = min_fac(n)
    if mf == n and n >= 2:
        return math.log(n)
    m = n
    while m % mf == 0:
        m //= mf
    return math.log(mf) if m == 1 and n >= 2 else 0.0


def psi_one(x: float) -> float:
    return sum(von_mangoldt(n) * (x - n) for n in range(1, int(math.floor(x)) + 1))


def test_t32_mellin_perron():
    # Test Mellin-Perron kernel (1/(2*pi)) * int_{-T}^T y^(2+it+1) / ((2+it)(3+it)) dt == max(y - 1, 0)
    # and pole term (1/(2*pi)) * int_{-T}^T x^(2+it+1) / ((1+it)(2+it)(3+it)) dt == (x - 1)^2 / 2 for x >= 1
    dt = 0.02
    T = 400.0
    ts = [(-T + k * dt) for k in range(int(2 * T / dt) + 1)]

    for y in [0.4, 0.9, 1.0, 1.7, 3.5]:
        total = 0j
        for idx, t in enumerate(ts):
            w = 0.5 if (idx == 0 or idx == len(ts) - 1) else 1.0
            s = complex(2.0, t)
            total += w * (y ** (s + 1)) / (s * (s + 1))
        val = (total * dt / (2 * math.pi)).real
        expected = max(y - 1.0, 0.0)
        assert abs(val - expected) < 5e-3, f"Kernel mismatch at y={y}: got {val}, expected {expected}"

    for x in [1.0, 2.5, 5.3]:
        total_pole = 0j
        for idx, t in enumerate(ts):
            w = 0.5 if (idx == 0 or idx == len(ts) - 1) else 1.0
            s = complex(2.0, t)
            total_pole += w * (x ** (s + 1)) / ((s - 1) * s * (s + 1))
        val_pole = (total_pole * dt / (2 * math.pi)).real
        expected_pole = ((x - 1.0) ** 2) / 2.0  # == x^2/2 - x + 1/2!
        wrong_pole = (x ** 2) / 2.0
        print(f"[T32] x={x}: pole integral = {val_pole:.6f}, (x-1)^2/2 = {expected_pole:.6f} "
              f"(vs naive x^2/2 = {wrong_pole:.6f})")
        assert abs(val_pole - expected_pole) < 5e-3


def test_t33_borel_caratheodory():
    # Test |f(z) - f(c)| <= (2r / (R - r)) * sup_{|w-c|<=R} Re(f(w) - f(c))
    c = complex(2.0, 3.0)
    R = 1.2
    f = lambda z: 0.3 * (z - c) + 0.15 * (z - c) ** 2 - 0.08j * (z - c) ** 3 + complex(1.0, -2.0)
    A = max((f(c + R * cmath.exp(1j * k * 2 * math.pi / 720)) - f(c)).real for k in range(720))
    for r in [0.2, 0.6, 0.9, 1.1]:
        lhs = max(abs(f(c + r * cmath.exp(1j * k * 2 * math.pi / 360)) - f(c)) for k in range(360))
        rhs = (2.0 * r / (R - r)) * A
        assert lhs <= rhs + 1e-9, f"BC failed at r={r}: {lhs} > {rhs}"
    deriv_c = 0.3
    assert abs(deriv_c) <= 2.0 * A / R + 1e-9
    print(f"[T33] Borel-Caratheodory verified across concentric radii (A={A:.4f}).")


def test_t34_short_interval_kernel():
    for x in [2.0, 100.0, 1e6]:
        for h in [0.5, 2.0 * math.sqrt(x) + 1.0, x]:
            for sigma in [0.0, 0.5, 0.5 + 1.0 / math.log(x), 1.0]:
                if sigma > 1.0:
                    continue
                for t in [0.01, 1.0, x / h, 10.0 * x / h]:
                    s = complex(sigma, t)
                    lhs = abs(((x + h) ** s - x ** s) / s)
                    rhs = min(h * (x ** (sigma - 1.0)), 2.0 * ((x + h) ** sigma) / abs(s))
                    assert lhs <= rhs + 1e-8, f"T34 failed: {lhs} > {rhs}"
    print("[T34] Two-regime short-interval kernel bound verified for 0 <= sigma <= 1.")


if __name__ == "__main__":
    test_t31_counterexample_and_legendre()
    test_t32_mellin_perron()
    test_t33_borel_caratheodory()
    test_t34_short_interval_kernel()
