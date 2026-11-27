#!/usr/bin/env python3
"""
Wave 11 Stage II Probe (`research/scratch/wave11_pritsker_probe.py`):
Tests the Gelfond-Schnirelman / Pritsker shifted-polynomial integrality criterion
on `(p, p + H]` (`H = 1 + isqrt(4 * p)`):
For any integer polynomial `P(x) = sum_{j=0}^{M-1} c_j x^j` (`M <= H`),
`I(P) = int_0^1 x^p P(x) dx = sum_{j=0}^{M-1} c_j / (p + 1 + j)` satisfies
`lcm(p + 1, ..., p + M) * I(P) in Z`.
1. Computes `log lcm_comp(p + 1 .. p + H)` vs `-log Beta(p + 1, H)` (`P(x) = (1 - x)^(H - 1)`).
2. Computes the shifted Legendre / Müntz-Szász minimum `min_{P in R[x] monic? no, c in Z^M \ {0}} |I(P)|`
   and checks Minkowski's theorem vs `lcm_comp`!
   Wait: with `M` free integer variables `c_0, ..., c_{M-1}` and ONLY ONE linear form `sum c_j / (p+1+j)`,
   if `|c_j| <= B`, there are `(2B+1)^M` integer vectors, so pigeonhole ALWAYS makes `|I(P)|` arbitrarily
   small (even `0` if `I(P) = 0` — wait: can `sum_{j=0}^{M-1} c_j / (p + 1 + j) == 0` for small `c_j`?!).
   Aha! Check when `I(P) != 0` IS GUARANTEED:
   - Positivity: `P(x) = Q(x)^2 >= 0` (`deg Q < H / 2`, so `I(Q^2) > 0` for ALL `Q != 0`!!)!
   Let's compute the EXACT minimum of `int_0^1 x^p Q(x)^2 dx` over monic / integer polynomials `Q != 0`
   with `2 * deg(Q) <= H - 1` (`m = deg Q = (H - 1) // 2`), AND also check `x^p (1 - x)^a Q(x)^2`!
"""
import math


def sieve_spf(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, primes


def log_lcm_comp(p: int, H: int, spf) -> float:
    max_e = {}
    for m in range(p + 1, p + H + 1):
        if spf[m] == m:
            continue
        x = m
        while x > 1:
            q = spf[x]
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            if e > max_e.get(q, 0):
                max_e[q] = e
    return sum(e * math.log(q) for q, e in max_e.items())


def log_jacobi_norm_sq(p: int, b: int, m: int) -> float:
    """
    Exact L^2 norm squared of the degree-m shifted Jacobi polynomial on [0, 1]
    with weight x^p (1 - x)^b, normalized to have LEADING COEFFICIENT 1 (`monic`):
    Wait: integer polynomials are NOT monic — by Gauss / Chebyshev, an integer polynomial
    on [0, 1] can have leading coefficient `~ 4^m` (Wait: `T_m(2x - 1)` has leading coeff `2^(2m-1)`!).
    Actually, for ANY `Q(x) in Z[x] \ {0}`:
    Wait: what if `Q(0) != 0` or `Q(1) != 0` or `discriminant` / resultant integrality?
    Even better: for shifted Jacobi polynomial `J_m^{(b, p)}(2x - 1)` in `Z[x]`?
    Recall Rodriguez formula:
    `P_m(x) = (1 / m!) x^(-p) (1 - x)^(-b) (d/dx)^m [ x^(p + m) (1 - x)^(b + m) ]`
    HAS INTEGER COEFFICIENTS IN `Z[x]`!!
    WAIT A SECOND! CHECK THAT!
    `(1 / m!) (d/dx)^m [ x^(p+m) (1-x)^(b+m) ]`
    `= sum_{k=0}^m (-1)^(m-k) C(p+m, m-k) C(b+m, k) x^(p+k) (1-x)^(b+m-k)`
    DIVIDED BY `x^p (1-x)^b` IS:
    `P_m(x) = sum_{k=0}^m (-1)^(m-k) C(p+m, m-k) C(b+m, k) x^k (1-x)^(m-k) in Z[x]`!!
    IT IS AUTOMATICALLY IN `Z[x]` FOR EVERY `p, b, m in N`!!
    Let's compute `int_0^1 x^p (1 - x)^b P_m(x)^2 dx`!
    By integration by parts `m` times:
    `int_0^1 x^p (1-x)^b P_m(x)^2 dx` is POSITIVE (`P_m != 0`), and has total degree `b + 2m <= H - 1`!
    Wait: what is `int_0^1 x^p (1-x)^b P_m(x) dx` (LINEAR, not squared)? Zero if `m >= 1`? No, orthogonal to `< m`, so for `m >= 1`, `int_0^1 x^p (1-x)^b P_m(x) dx = 0`!
    For `P_m(x)^2`, standard Jacobi norm formula on `[0, 1]`:
    `int_0^1 x^p (1-x)^b P_m(x)^2 dx = C(p+m, m) C(b+m, m) / ((p + b + 2m + 1) * C(p + b + 2m, p + m))`?
    Let's verify numerically for small `(p, b, m)` first!
    """
    # Exact log of C(p+m, m) * C(b+m, m) * (p+m)! * (b+m)! / (m!^2 ...):
    # Wait: by Rodriguez IBP m times:
    # leading coeff of P_m(x) is (-1)^m sum_{k=0}^m C(p+m, m-k) C(b+m, k) = (-1)^m C(p + b + 2m, m)!
    # So (1/m!) (d/dx)^m P_m(x) = (-1)^m C(p + b + 2m, m)!
    # Hence int_0^1 x^p (1-x)^b P_m(x)^2 dx
    # = C(p + b + 2m, m) * int_0^1 x^(p+m) (1-x)^(b+m) dx
    # = C(p + b + 2m, m) * (p+m)! * (b+m)! / (p + b + 2m + 1)!
    return (
        math.lgamma(p + b + 2 * m + 1)
        - math.lgamma(m + 1)
        - math.lgamma(p + b + m + 1)
        + math.lgamma(p + m + 1)
        + math.lgamma(b + m + 1)
        - math.lgamma(p + b + 2 * m + 2)
    )


def main():
    # Verify exact Rodriguez Jacobi L^2 formula at p=5, b=2, m=3:
    p0, b0, m0 = 5, 2, 3
    # Numerical quadrature:
    def P_val(x):
        s = 0.0
        for k in range(m0 + 1):
            s += ((-1) ** (m0 - k)) * math.comb(p0 + m0, m0 - k) * math.comb(b0 + m0, k) * (x ** k) * ((1 - x) ** (m0 - k))
        return s

    N_grid = 4000
    num = sum(
        ((i + 0.5) / N_grid) ** p0 * (1.0 - (i + 0.5) / N_grid) ** b0 * (P_val((i + 0.5) / N_grid) ** 2)
        for i in range(N_grid)
    ) / N_grid
    exact = math.exp(log_jacobi_norm_sq(p0, b0, m0))
    assert abs(num - exact) / exact < 1e-6, f"Mismatch: {num} vs {exact}"
    print(f"[Jacobi Integral Identity Verified] num={num:.8e}, exact={exact:.8e}")

    spf, primes = sieve_spf(2_020_000)
    print(f"{'p':>9} {'H':>5} {'log(L_comp)':>13} {'min_-log_I':>13} {'best_(b,m)':>14}")
    for p in [113, 1327, 9551, 31397, 370261, 2010733]:
        H = 1 + math.isqrt(4 * p)
        lc = log_lcm_comp(p, H, spf)
        best_neg_log = -1e18
        best_bm = None
        for m in range(0, H // 2 + 1):
            b = (H - 1) - 2 * m
            neg_log_I = -log_jacobi_norm_sq(p, b, m)
            if neg_log_I > best_neg_log:
                best_neg_log = neg_log_I
                best_bm = (b, m)
        print(f"{p:9d} {H:5d} {lc:13.2f} {best_neg_log:13.2f} {str(best_bm):>14}")


if __name__ == "__main__":
    main()
