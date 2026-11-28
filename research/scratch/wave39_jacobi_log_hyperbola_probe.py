#!/usr/bin/env python3
"""
Probe the exact 2-range partition of T181.4's Logarithmic Jacobi Identity:
  sum_{m in I, Odd m} J(m) log m = 2 * sum_{m in I, Odd m} sum_{d | m, (m/d)%4==1} J(d) Lambda(m/d)
split at K1 = p^theta (e.g., theta = 9/16 or 17/30):
  Piece A (large k > K1, so d = m/k < U/K1 ~ p^(1-theta), and for theta > 1/2, k is PRIME > sqrt(U)):
    S_A = 2 * sum_{d <= U/K1, Odd d} J(d) * sum_{q in I_d, q > K1, q%4==1} Lambda(q)
  Piece B (k <= K1, k%4==1):
    S_B = 2 * sum_{k <= K1, k%4==1} Lambda(k) * sum_{d in (p/k, U/k], Odd d} J(d)
Check exact values of S_A and S_B on:
  (1) Normal intervals with primes around p ~ 10^6..4.65*10^6
  (2) Genuine maximal prime-free gaps (p = 370261, 492113, 1357201, 2010733, 4652353)
"""

import math


def run_probe():
    LIMIT = 4_660_000
    sieve = bytearray(b"\x01") * (LIMIT + 1)
    sieve[0] = 0
    sieve[1] = 0
    sieve[4 : LIMIT + 1 : 2] = b"\x00" * ((LIMIT - 4) // 2 + 1)
    for i in range(3, int(math.isqrt(LIMIT)) + 1, 2):
        if sieve[i]:
            sieve[i * i : LIMIT + 1 : 2 * i] = b"\x00" * ((LIMIT - i * i) // (2 * i) + 1)

    # Build prime powers for Lambda
    lam = {}
    for p in range(2, LIMIT + 1):
        if sieve[p]:
            lp = math.log(p)
            pk = p * p
            while pk <= LIMIT:
                lam[pk] = lp
                pk *= p

    def get_lam(n):
        if sieve[n]:
            return math.log(n)
        return lam.get(n, 0.0)

    def get_J_upto(N):
        J = [0] * (N + 1)
        for d in range(1, N + 1, 2):
            c = 1 if d % 4 == 1 else -1
            for m in range(d, N + 1, d):
                J[m] += c
        return J

    J_small = get_J_upto(200_000)

    def J_exact(m):
        while m % 2 == 0:
            m //= 2
        if m <= 200_000:
            return J_small[m]
        res = 1
        d = 3
        while d * d <= m:
            if m % d == 0:
                cnt = 0
                while m % d == 0:
                    m //= d
                    cnt += 1
                if d % 4 == 1:
                    res *= cnt + 1
                elif cnt % 2 == 1:
                    return 0
            d += 2
        if m > 1:
            if m % 4 == 1:
                res *= 2
            else:
                return 0
        return res

    test_cases = [
        ("MaxGap 370261 (g=112)", 370261, 370261 + 111),
        ("Control 370373 (w/ primes)", 370373, 370373 + 111),
        ("MaxGap 1357201 (g=132)", 1357201, 1357201 + 131),
        ("Control 1357333 (w/ primes)", 1357333, 1357333 + 131),
        ("MaxGap 2010733 (g=148)", 2010733, 2010733 + 147),
        ("MaxGap 4652353 (g=154)", 4652353, 4652353 + 153),
        ("Control 4652507 (w/ primes)", 4652507, 4652507 + 153),
    ]

    theta = 17.0 / 30.0
    print(f"Testing T181.4 split at theta = 17/30 = {theta:.5f} (pi/8 = {math.pi/8:.5f}):")
    for label, p, U in test_cases:
        L = U - p
        K1 = int(p ** theta)
        lhs = sum(J_exact(m) * math.log(m) for m in range(p + 1, U + 1) if m % 2 == 1)
        s_d1 = 0.0  # d = 1 (primes/prime powers in I)
        s_A_gt1 = 0.0  # d >= 3, k > K1
        s_B = 0.0  # k <= K1 (split into k <= sqrt(p) and sqrt(p) < k <= K1!)
        s_B_low = 0.0
        s_B_mid = 0.0
        sp = int(math.isqrt(p))
        for m in range(p + 1, U + 1):
            if m % 2 == 0:
                continue
            # Factor divisors of m
            divs = []
            r = 1
            while r * r <= m:
                if m % r == 0:
                    divs.append(r)
                    if r * r != m:
                        divs.append(m // r)
                r += 2
            for d in divs:
                k = m // d
                if k % 4 != 1:
                    continue
                lk = get_lam(k)
                if lk == 0.0:
                    continue
                term = 2.0 * J_exact(d) * lk
                if k > K1:
                    if d == 1:
                        s_d1 += term
                    else:
                        s_A_gt1 += term
                else:
                    s_B += term
                    if k <= sp:
                        s_B_low += term
                    else:
                        s_B_mid += term
        norm = L * math.log(p)
        assert abs(lhs - (s_d1 + s_A_gt1 + s_B)) < 1e-7
        print(
            f"  {label:28s}: LHS/(L log p)={lhs/norm:.4f} [expect {math.pi/8:.4f}] | "
            f"d=1:{s_d1/norm:.4f}, A(d>=3,k>p^17/30):{s_A_gt1/norm:.4f} [pred {(1-theta)*math.pi/8:.4f}], "
            f"B_low(k<=sqrt):{s_B_low/norm:.4f} [pred {0.5*math.pi/8:.4f}], "
            f"B_mid(sqrt..p^17/30):{s_B_mid/norm:.4f} [pred {(theta-0.5)*math.pi/8:.4f}]"
        )


if __name__ == "__main__":
    run_probe()
