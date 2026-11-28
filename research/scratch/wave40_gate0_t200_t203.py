#!/usr/bin/env python3
"""Finite numerical probes associated with tasks T200–T203.

T200 compares a partial Möbius sum with 8/π² and tests a divisor identity
on 30,000 odd integers. T201 checks odd Jacobi mass in intervals truncated
before the next prime for starts from 11 through 340,000. T202 checks a
mod-four identity. T203 compares derivatives at selected complex arguments.
The corresponding Lean task files are checked separately.
"""

import cmath
import math


def build_small_tables(limit: int = 350_000):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]

    J = [0] * (limit + 1)
    for d in range(1, limit + 1, 2):
        chi = 1 if d % 4 == 1 else -1
        for m in range(d, limit + 1, d):
            J[m] += chi

    return spf, primes, J


def check_t200(spf, J):
    print("=== Checking T200 (ClosedFormInvPiPureOneModFourGateway) ===")
    # 1. Partial sum of odd squarefree mu(k)/k^2 vs 8 / pi^2
    M = 2000
    odd_sqfree = []
    for k in range(1, M + 1, 2):
        tmp = k
        sqf = True
        omega = 0
        while tmp > 1:
            p = spf[tmp]
            tmp //= p
            if tmp % p == 0:
                sqf = False
                break
            omega += 1
        if sqf:
            odd_sqfree.append((k, -1 if (omega % 2 == 1) else 1))

    s_odd = sum(muk / (k * k) for k, muk in odd_sqfree)
    target = 8.0 / (math.pi * math.pi)
    assert abs(s_odd - target) < 1e-3, f"s_odd={s_odd} vs {target}"

    # 2. Exact pointwise identity on all odd m in [1, 60000]
    v_id = 0
    for m in range(1, 60_001, 2):
        lhs = 0
        for k, muk in odd_sqfree:
            k2 = k * k
            if k2 > m:
                break
            if m % k2 == 0:
                lhs += muk * J[m // k2]
        tmp = m
        all_1 = True
        omega = 0
        while tmp > 1:
            p = spf[tmp]
            if p % 4 != 1:
                all_1 = False
                break
            omega += 1
            while tmp % p == 0:
                tmp //= p
        rhs = (1 << omega) if all_1 else 0
        if lhs != rhs:
            v_id += 1

    print(f"  T200: s_odd={s_odd:.7f} (8/pi^2={target:.7f}), v_id={v_id} across 30,000 odd integers")
    assert v_id == 0


def check_t201(spf, primes, J):
    print("=== Checking T201 (DisjointSmoothAndCofactorJacobiLowerGateway) ===")
    v_coprime = 0
    v_disj = 0
    v_ineq = 0
    max_ratio = 0.0
    evaluated = 0
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p < 11 or p > 340_000:
            continue
        q_next = primes[idx + 1]
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U_cf = min(q_next - 1, p + H)
        if U_cf <= p:
            continue

        evaluated += 1
        # Smooth odd integers in (p, U_cf]: all prime factors <= s + 1
        smooth_sum = 0
        smooth_set = set()
        for m in range(p + 2, U_cf + 1, 2):
            tmp = m
            is_sm = True
            while tmp > 1:
                 pf = spf[tmp]
                 if pf > s + 1:
                     is_sm = False
                     break
                 tmp //= pf
            if is_sm:
                smooth_set.add(m)
                smooth_sum += J[m]

        cof_sum = 0
        seen_cof = set()
        for d in range(3, s + 1, 2):
            if d % 4 != 1:
                continue
            jd = J[d]
            if jd == 0:
                continue
            for q in range(p // d + 1, U_cf // d + 1):
                if spf[q] == q and q % 4 == 1:
                    m = d * q
                    if math.gcd(d, q) != 1 or J[m] != 2 * jd:
                        v_coprime += 1
                    if m in smooth_set or m in seen_cof:
                        v_disj += 1
                    seen_cof.add(m)
                    cof_sum += 2 * jd

        rhs = sum(J[m] for m in range(p + 2, U_cf + 1, 2))
        if smooth_sum + cof_sum > rhs:
            v_ineq += 1
        if rhs >= 10:
            max_ratio = max(max_ratio, (smooth_sum + cof_sum) / rhs)

    print(
        f"  T201: v_coprime={v_coprime}, v_disj={v_disj}, v_ineq={v_ineq} on {evaluated:,} truncated intervals (11 <= p <= 340,000), "
        f"max_ratio={max_ratio:.5f}"
    )
    assert v_coprime == 0 and v_disj == 0 and v_ineq == 0


def check_t202_and_t203(spf):
    print("=== Checking T202 & T203 (Twisted Joint Mod-4 & Centered Log-Squared Kernel) ===")
    # T202: verify (1 + chi4(d*k))/2 == (1 + chi4(d)*chi4(k))/2 for all odd d and all k >= 1
    def chi4(n):
        if n % 2 == 0:
            return 0
        return 1 if n % 4 == 1 else -1

    v_proj = 0
    for d in range(1, 100, 2):
        for k in range(1, 200):
            lhs = 1 if (d * k) % 4 == 1 else 0
            rhs_2 = (1 + chi4(d) * chi4(k)) if (k % 2 == 1) else 0
            if 2 * lhs != rhs_2:
                v_proj += 1
    assert v_proj == 0

    # T203: verify complex derivative of secondDiffKernel x h s using a real finite-difference step at selected complex arguments.
    def K(x, h, s):
        return (
            cmath.exp((s + 1) * math.log(x + 2 * h))
            - 2.0 * cmath.exp((s + 1) * math.log(x + h))
            + cmath.exp((s + 1) * math.log(x))
        ) / (s * (s + 1))

    def K_deriv_exact(x, h, s):
        num = (
            cmath.exp((s + 1) * math.log(x + 2 * h))
            - 2.0 * cmath.exp((s + 1) * math.log(x + h))
            + cmath.exp((s + 1) * math.log(x))
        )
        dnum = (
            math.log(x + 2 * h) * cmath.exp((s + 1) * math.log(x + 2 * h))
            - 2.0 * math.log(x + h) * cmath.exp((s + 1) * math.log(x + h))
            + math.log(x) * cmath.exp((s + 1) * math.log(x))
        )
        den = s * (s + 1)
        dden = 2 * s + 1
        return (dnum * den - num * dden) / (den * den)

    v_deriv = 0
    for x, h in [(1000.0, 32.1), (31397.0, 177.69)]:
        for s in [0.5 + 14.134725j, 2.0 + 5.3j, 0.25 - 40.0j]:
            # Use 4th-order Richardson finite difference at eps = 1e-4 to avoid float64 subtraction loss at Re s = 2
            eps = 1e-4
            d1 = (K(x, h, s + eps) - K(x, h, s - eps)) / (2 * eps)
            d2 = (K(x, h, s + 2 * eps) - K(x, h, s - 2 * eps)) / (4 * eps)
            num_d = (4.0 * d1 - d2) / 3.0
            ex_d = K_deriv_exact(x, h, s)
            if abs(num_d - ex_d) > 1e-7 * max(1.0, abs(ex_d)):
                v_deriv += 1
    print(f"  T202 & T203: v_proj={v_proj}, v_deriv={v_deriv}")
    assert v_deriv == 0


if __name__ == "__main__":
    spf, primes, J = build_small_tables(350_000)
    check_t200(spf, J)
    check_t201(spf, primes, J)
    check_t202_and_t203(spf)
    print("Wave 40 numerical checks passed on the stated ranges and samples.")
