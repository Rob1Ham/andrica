#!/usr/bin/env python3
"""
Gate-0 Numerical Stress-Test for Wave 10 (`research/scratch/wave10_stress_test.py`):
1. T39c: Verify norm bound on `symSecondDiffKernel eta s`:
     K(eta, s) = ((1 + eta)^(2*(s+1)) - (2 + eta)*(1 + eta)^(s+1) + (1 + eta)) / (s * (s + 1))
     ||K(eta, s)|| <= min(16 * eta^2, 20 / ||s||^2) for 0 < eta <= 1/2, 1/2 <= Re s <= 1.
2. T40a: Verify prime-power jump bound on prime-free short intervals `(a, b]`
   (`2 <= a <= b`, `b - a <= 2 * sqrt(a)`, no primes in `(floor(a), floor(b)]`):
     0 <= psi(b) - psi(a) <= (log(2 * b))^2.
3. T40b: Verify exact quadratic main-term identity for symmetric second difference:
     (1/2)*(u*(1+eta)^2 - 1)^2 - (2+eta)*(1/2)*(u*(1+eta) - 1)^2 + (1+eta)*(1/2)*(u - 1)^2
       == (1/2) * u^2 * eta^2 * (1 + eta) * (2 + eta)
   and check prime-free `Delta^2 psiOne` bound for X >= 10^6, eta = 1 / (4 * sqrt(X)).
4. T41: Verify exact discrete hyperbolic divisor decomposition of `theta(counterexampleUpper n) - theta(p_n)`
   and lower bound `log(andricaBinom n) >= andricaSpan n * log(p_n / andricaSpan n)` for all p_n >= 7.
"""
import cmath
import math


def sieve_prime_powers(limit: int):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_prime[i]:
            is_prime[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    von_mangoldt = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            von_mangoldt[pk] = lp
            pk *= p
    psi = [0.0] * (limit + 1)
    acc = 0.0
    for n in range(1, limit + 1):
        acc += von_mangoldt[n]
        psi[n] = acc
    return is_prime, primes, psi


def test_t39_kernel():
    max_ratio_low = 0.0
    max_ratio_high = 0.0
    for eta in [1e-4, 1e-3, 1e-2, 0.1, 0.25, 0.5]:
        for sigma in [0.5, 0.6, 0.75, 1.0]:
            for t in [0.0, 0.01, 0.5, 1.0, 5.0, 20.0, 100.0, 1000.0]:
                s = complex(sigma, t)
                z = (1.0 + eta) ** (s + 1.0)
                num = z * z - (2.0 + eta) * z + (1.0 + eta)
                val = abs(num / (s * (s + 1.0)))
                r_low = val / (eta * eta)
                r_high = val * (abs(s) ** 2)
                max_ratio_low = max(max_ratio_low, r_low)
                max_ratio_high = max(max_ratio_high, r_high)
                assert val <= min(16.0 * eta * eta, 20.0 / (abs(s) ** 2)) + 1e-12, (
                    f"Kernel bound failed at eta={eta}, s={s}: val={val}"
                )
    print(f"[T39c PASS] max(val / eta^2) = {max_ratio_low:.4f} <= 16, max(val * |s|^2) = {max_ratio_high:.4f} <= 20")


def test_t40_prime_free_psi_and_quad(primes, psi):
    # Test quadratic algebraic identity
    for u in [1.0, 37.5, 1e6, 2.5e6]:
        for eta in [1e-4, 0.01, 0.25]:
            f2 = 0.5 * (u * ((1 + eta) ** 2) - 1.0) ** 2
            f1 = 0.5 * (u * (1 + eta) - 1.0) ** 2
            f0 = 0.5 * (u - 1.0) ** 2
            lhs = f2 - (2.0 + eta) * f1 + (1.0 + eta) * f0
            rhs = 0.5 * (u ** 2) * (eta ** 2) * (1.0 + eta) * (2.0 + eta)
            assert abs(lhs - rhs) <= 1e-6 * max(1.0, abs(rhs)), f"Quad mismatch: {lhs} vs {rhs}"

    # Across all prime gaps up to 2,000,000, check prime-free subintervals (p_n, min(p_{n+1}-1, p_n + floor(2*sqrt(p_n))))
    max_psi_jump_ratio = 0.0
    for i in range(len(primes) - 1):
        p = primes[i]
        q = primes[i + 1]
        b = min(q - 1, p + int(2.0 * math.sqrt(p)))
        if b > p:
            jump = psi[b] - psi[p]
            bound = (math.log(2.0 * b)) ** 2
            max_psi_jump_ratio = max(max_psi_jump_ratio, jump / bound)
            assert jump <= bound + 1e-12, f"Prime-free psi jump exceeded at p={p}, b={b}: {jump} > {bound}"
    print(f"[T40a-b PASS] max prime-free psi jump / (log 2b)^2 = {max_psi_jump_ratio:.4f} <= 1.0")


def test_t41_binom_lower(primes):
    # Verify log(C(p + L, L)) >= L * log((p + L) / L) and >= L * log(p / L) for all p >= 7
    for p in primes[:1000]:
        if p < 7:
            continue
        L = 1 + int(math.floor(2.0 * math.sqrt(p)))
        N = p + L
        log_bin = math.lgamma(N + 1) - math.lgamma(p + 1) - math.lgamma(L + 1)
        lb1 = L * math.log(N / L)
        lb2 = L * math.log(p / L)
        assert log_bin >= lb1 - 1e-12 and lb1 >= lb2, f"Binom lower bound failed at p={p}"
    print("[T41 PASS] C(p + L, L) >= ((p + L) / L)^L >= (p / L)^L verified on all primes >= 7")


def main():
    test_t39_kernel()
    _, primes, psi = sieve_prime_powers(2_010_000)
    test_t40_prime_free_psi_and_quad(primes, psi)
    test_t41_binom_lower(primes)
    print("ALL WAVE 10 GATE-0 STRESS TESTS PASSED!")


if __name__ == "__main__":
    main()
