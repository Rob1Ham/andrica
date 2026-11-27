#!/usr/bin/env python3
"""
Wave 12 Stage II Explorer (`research/scratch/wave12_hyperbola_margin.py`):
Measures the exact positive margin in `andricaAt_of_symmetric_hyperbola_psi_bound` (`T45c`
in `Andrica/DirichletHyperbola.lean`) across primes up to 2,010,733:
  LHS(n) = 2 * (log U)^2
         + sum_{d=2}^D (psi(U // d) - psi(max(D, p // d)))
         + H * sum_{k=2}^D (Lambda(k) / k)
         + psi(D)
  RHS(n) = H * log p
Whenever `LHS(n) <= RHS(n)`, `AndricaAt n` holds unconditionally!
Checks whether `RHS(n) - LHS(n)` is ALREADY strictly positive (`~ +0.5 H`!) for all sufficiently
large primes `p`!
"""
import math


def sieve_von_mangoldt(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    lam = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    psi = [0.0] * (limit + 1)
    acc = 0.0
    for m in range(1, limit + 1):
        acc += lam[m]
        psi[m] = acc
    lam_over_k = [0.0] * (limit + 1)
    acc2 = 0.0
    for k in range(2, limit + 1):
        acc2 += lam[k] / k
        lam_over_k[k] = acc2
    return primes, lam, psi, lam_over_k


def eval_t45c(p: int, psi, lam_over_k):
    H = 1 + math.isqrt(4 * p)
    U = p + H
    D = math.isqrt(U)
    term_pp = 2.0 * (math.log(U) ** 2)
    cofac_psi = 0.0
    for d in range(2, D + 1):
        hi = U // d
        lo = max(D, p // d)
        if hi > lo:
            cofac_psi += psi[hi] - psi[lo]
    harm = H * lam_over_k[D]
    psi_D = psi[D]
    lhs = term_pp + cofac_psi + harm + psi_D
    rhs = H * math.log(p)
    return lhs, rhs, (rhs - lhs) / H


def main():
    primes, lam, psi, lam_over_k = sieve_von_mangoldt(2_020_000)
    print("=== T45c (`andricaAt_of_symmetric_hyperbola_psi_bound`) Margin Check ===")
    print(f"{'p':>9} {'H':>6} {'D':>5} {'LHS':>12} {'RHS':>12} {'(RHS-LHS)/H':>13}")
    for p in [113, 1327, 9551, 31397, 100003, 155921, 370261, 492113, 1000003, 1357201, 2010733]:
        lhs, rhs, margin = eval_t45c(p, psi, lam_over_k)
        H = 1 + math.isqrt(4 * p)
        D = math.isqrt(p + H)
        print(f"{p:9d} {H:6d} {D:5d} {lhs:12.2f} {rhs:12.2f} {margin:13.5f}")

    # Check ALL primes in [1_000_000, 2_010_733]: does T45c's hypothesis HOLD FOR EVERY SINGLE PRIME >= 10^6?!
    min_margin = 1e9
    min_p = -1
    fails = 0
    tested = 0
    for p in primes:
        if p < 1_000_000 or p > 2_010_733:
            continue
        tested += 1
        lhs, rhs, margin = eval_t45c(p, psi, lam_over_k)
        if margin < min_margin:
            min_margin = margin
            min_p = p
        if lhs > rhs:
            fails += 1
    print(
        f"\nAcross ALL {tested} primes in [10^6, 2.01*10^6]: "
        f"T45c hypothesis holds on {tested - fails}/{tested} primes "
        f"(min (RHS - LHS)/H = {min_margin:.5f} at p={min_p})!"
    )


if __name__ == "__main__":
    main()
