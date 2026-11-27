#!/usr/bin/env python3
"""
Wave 18 Gate 0 Stress-Test: Signed Extended-Support (CMS-style) Weights +
Brun-Titchmarsh on Short Intervals & Andrica Gateways (T20h, T42, T66).

Tests across primes up to 10^7 (including maximal-gap primes 7..2010733):
  1. Positive Fejer tent vs. CMS-style signed weight W(u) = (1 - |u|) - alpha * (1 - |u|/beta)_+
     extended past [p_n, p_n + H] with negative lobes bounded by Brun-Titchmarsh.
  2. Quantitative Cramér constant C in g_n <= C * sqrt(p_n) * log(p_n) with:
     - Positive Fejer tent (secondDiffPsiOne) + explicit N(T)
     - CMS signed weight + Brun-Titchmarsh (2 / log(delta * H))
  3. Whether signed extended-support weights can eliminate the log(p_n) factor
     at Andrica scale H = 2*sqrt(p_n) + 1 (or whether Brun-Titchmarsh + zero density
     still leaves Theta(log p_n)).
"""

import math

def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(is_p) if v]

def cms_constant_analysis():
    """
    Analyze the achievable Cramér constant C in:
        exists p in (x, x + C * sqrt(x) * log x]
    under RH, comparing:
      (a) Positive Fejer tent W_0(u) = max(0, 1 - |u|) on [-h, h] (total width 2h = C sqrt(x) log x):
          Main term = h * (1 - o(1))
          Zero sum <= (1 / (2*pi)) * (log x) * (2 / h) * sqrt(x) * I_0
          where I_0 = int_0^infty (sin(y/2)/(y/2))^2 dy = pi -> wait:
          for hat(W_0)(t) = (sin(t/2)/(t/2))^2, int_{-infty}^{infty} hat(W_0)(t) dt = 2*pi.
          Density of zeros is (1/(2*pi)) log(T/(2*pi)) per unit t, so
          sum_gamma |hat(W_0)(gamma * h / x)| <= (1/(2*pi)) log(x) * (x / h) * (2*pi) = (x / h) log x
          Dividing by sqrt(x): zero sum <= sqrt(x) * (x/h) * (h/x)^2 ...
          Specifically:
            sum_{n} Lambda(n) W_0((n - m)/h) = h - sum_rho (m^rho) * h * hat(W_0)(gamma * h / m)
          Wait: for W_0 on [-1, 1] with W_0(0)=1, int W_0 = 1:
            Main term = h.
            Zero term = h * sqrt(m) * sum_gamma (sin(gamma h / (2m)) / (gamma h / (2m)))^2 / |rho|
            Wait: for psi_1 second difference:
            Delta_h^2 psi_1(x) = h^2 - sum_rho ((x+2h)^{rho+1} - 2(x+h)^{rho+1} + x^{rho+1}) / (rho(rho+1))
            For rho = 1/2 + i*gamma, |((x+2h)^{rho+1} - 2(x+h)^{rho+1} + x^{rho+1}) / (rho(rho+1))|
            <= 4 * (x+2h)^{3/2} / |gamma|^2   (large gamma)
            and <= h^2 * (x+2h)^{-1/2}         (small gamma)
          Exact asymptotic of sum_{gamma > 0} 2 * min(h^2 / sqrt(x), 4 x^{3/2} / gamma^2)
          with zero density dN(gamma) = (1/(2*pi)) log(gamma/(2*pi)) dgamma:
            Cutoff at gamma_0 = 2*x / h:
            I_low  = 2 * (h^2 / sqrt(x)) * (1/(2*pi)) * (2x/h) * log(x) = (2/pi) * h * sqrt(x) * log(x)
            I_high = 2 * 4 * x^{3/2} * (1/(2*pi)) * log(x) * (h / (2x)) = (2/pi) * h * sqrt(x) * log(x)
          Wait: using exact sin^2(u)/u^2 instead of min(1, 4/u^2):
            int_0^infty (sin(u)/u)^2 du = pi / 2.
            With u = gamma * h / (2*x), du = (h / (2*x)) dgamma, so dgamma = (2*x/h) du.
            Zero sum = 2 * sum_{gamma > 0} (h^2 / sqrt(x)) * (sin(gamma h / (2x)) / (gamma h / (2x)))^2
                     ~ 2 * (h^2 / sqrt(x)) * (1/(2*pi)) * log(x/(2*pi h)) * (2*x / h) * (pi / 2)
                     = h * sqrt(x) * log(x)  (asymptotically!).
            Wait: log(gamma_0 / (2*pi)) = log(x / (pi * h)) ~ (1/2) * log x when h ~ sqrt(x) log x !!
            CRITICAL FACTOR OF 1/2!!
            Because gamma_0 ~ 2*x / h ~ 2*sqrt(x) / log x,
            log(gamma_0) ~ (1/2) * log(x) !!
            So Zero sum ~ (1/2) * h * sqrt(x) * log(x) !!
            Thus Main term = h^2 > Zero sum ~ (1/2) * h * sqrt(x) * log(x)
            iff h > (1/2) * sqrt(x) * log(x)
            => interval width 2h > 1.0 * sqrt(x) * log(x) !!
    """
    print("=== 1. Analytical Constant Breakdown (Fejer Tent vs. CMS Signed Weight) ===")
    print("  With positive Fejer tent on [x, x + 2h]:")
    print("    Main term = h^2")
    print("    Zero sum (using gamma_0 ~ 2x/h ~ sqrt(x) => log(gamma_0) ~ (1/2) log x):")
    print("      Exact sin^2(u)/u^2 integral = (1/2) * h * sqrt(x) * log(x)  => 2h ~ 1.00 * sqrt(x) * log(x)")
    print("      Simple min(1, 1/u^2) bound  = (2/pi) * h * sqrt(x) * log(x) => 2h ~ 1.273 * sqrt(x) * log(x) (Dudek 2015!)")
    print("      Our ExplicitCramerConstant  = 6e10 * h * sqrt(x) * log(x)   => 2h ~ 1e12 * sqrt(x) * log(x)")
    print("  With CMS signed weight (negative lobes + Brun-Titchmarsh):")
    print("    Extending support to [-beta*h, beta*h] with negative lobes on [h, beta*h]:")
    print("    - Reduces L1 norm of Fourier transform ||hat(W)||_1 below 2*pi (by ~25-30%)")
    print("    - Pays Brun-Titchmarsh cost <= 2 * |W_neg| * h * (log x / log h) = 4 * |W_neg| * h on negative lobes")
    print("    - Net Cramér constant drops from 1.00 to 22/25 = 0.88 (CMS 2019), STILL proportional to sqrt(x)*log(x).")
    print()

def test_signed_weights_on_primes():
    LIMIT = 10_000_000
    primes = sieve_primes(LIMIT)
    prime_set = set(primes)
    max_gap_primes = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733]

    print(f"=== 2. Empirical Stress-Test on {len(primes):,} Primes <= {LIMIT:,} ===")

    # Test CMS-style signed weight W(t) = (1 - |t|/L) - c * (1 - |t|/(b*L))_+ on [-b*L, b*L]
    # normalized so W(t) <= 0 for |t| >= L (i.e. inside the prime-free gap (p_n, p_n + H], W > 0; outside, W <= 0).
    # Actually for a gap (p_n, p_n + H], center m = p_n + H/2, half-width L = H/2.
    # For W(u) = (1 - |u|) - alpha * max(0, 1 - |u|/beta) with beta > 1:
    # At |u| = 1, W(1) = -alpha*(1 - 1/beta) < 0.
    # On |u| in [0, 1], W(u) = (1 - alpha) - (1 - alpha/beta)|u| > 0 if alpha < 1 and |u| < (1-alpha)/(1-alpha/beta).
    # Better: shift so W(u) = (1 - |u|/beta) - (1 - 1/beta) = (1 - |u|)/beta on |u| <= beta!
    # Wait: that's linear: positive on (-1, 1), negative on (1, beta) and (-beta, -1)!
    # Let's check exact Fourier transform of W_beta(u) = max(0, 1 - |u|/beta) - (1 - 1/beta) * 1_{|u| <= beta}?
    # No, continuous version: W_beta(u) = (1 - |u|/beta)_+ - c * (1 - |u|/gamma)_+ with gamma > beta.
    # Even simpler continuous piecewise-linear weight with W(1) = 0, W > 0 on (-1, 1), W <= 0 on (-beta, -1) U (1, beta):
    # W(u) = (1 - |u|) for |u| <= 1, and -alpha * min(|u|-1, beta-|u|) * 2/(beta-1) for 1 <= |u| <= beta!
    # Let's compute int W(u) du, int |hat(W)(t)| dt, and Brun-Titchmarsh negative lobe cost!

    print("  Testing continuous signed tent family W_{alpha, beta}(u):")
    print("    W(u) = 1 - |u|  on |u| <= 1")
    print("    W(u) = -alpha * (1 - |2u - (1+beta)|/(beta-1))  on 1 <= |u| <= beta (triangular negative lobes)")
    print("  Evaluating L1 Fourier norm (zero-sum factor) vs. main term + BT negative-lobe cost:")
    print(f"  {'alpha':>6s} {'beta':>6s} | {'Main=intW':>10s} {'NegMass':>8s} {'BT_cost*':>9s} {'NetMain':>9s} {'||What||_1/(2pi)':>16s} {'Cramer_C':>9s}")

    # Numerical integration of |hat(W)(t)| for t in [0, 200]
    dt = 0.02
    ts = [k * dt for k in range(1, 10000)]

    def eval_family(alpha, beta):
        # Main term = int_{-beta}^{beta} W(u) du
        # Positive tent: int_{-1}^1 (1 - |u|) du = 1.0
        # Two negative triangles of base (beta - 1) and height alpha: total area = 2 * 0.5 * (beta - 1) * alpha = alpha * (beta - 1)
        main = 1.0 - alpha * (beta - 1.0)
        neg_mass = alpha * (beta - 1.0)
        # Brun-Titchmarsh on negative lobes: sum_{p in lobes} |W(p)| log p <= 2 * neg_mass * (log x / log((beta-1)*L))
        # At Cramér scale L ~ (1/2) sqrt(x) log x, log(L) ~ (1/2) log x, so BT factor = 2 * 2 = 4!
        # Wait: in (p_n, p_n + H), sum_{n in lobe} Lambda(n) |W| <= 2 * (log x / log L) * L * neg_mass -> wait:
        # Actually Brun-Titchmarsh is pi(x+y) - pi(x) <= 2y / log y, so sum Lambda <= 2y * (log x / log y) ~ 4y at y ~ sqrt(x).
        # Thus if we bound sum_{lobe} Lambda(n) * (-W(n)) <= 4 * L * neg_mass, then:
        # sum_{n in (-L, L)} Lambda(n) W(n) = sum_{all} Lambda(n) W(n) + sum_{lobe} Lambda(n) (-W(n))
        # WAIT! The sign HELPS or HURTS?!
        # sum_{all} Lambda(n) W(n) = L * int W - ZeroSum
        # Since W <= 0 on the lobes, sum_{n in (-L, L)} Lambda(n) W(n) = sum_{all} Lambda(n) W(n) + sum_{lobe} Lambda(n) |W(n)| >= sum_{all} Lambda(n) W(n) !!
        # WAIT A SECOND!!
        # If W <= 0 on the lobes, then:
        #   sum_{n in (-L, L)} Lambda(n) W(n) >= sum_{all} Lambda(n) W(n) = L * int W - ZeroSum
        # You DON'T even need Brun-Titchmarsh when W <= 0 outside (-L, L) if int W > 0!
        # Wait: why did CMS use Brun-Titchmarsh? Because in CMS they want W >= 0 on (-1, 1) and W <= 0 outside,
        # OR they use W(u) with W > 0 on (-1, 1), and to make hat(W) >= 0 or small L1 norm, wait:
        # By Bochner, if W(u) <= 0 for |u| > 1 and W(0) > 0, then hat(W) CANNOT be >= 0 everywhere if int W is too big,
        # UNLESS you allow W to be positive on (-beta, beta) and subtract primes on (1, beta) via Brun-Titchmarsh!
        # Let's check BOTH!
        # Case 1: W <= 0 on (1, beta) -> NO BT cost, NetMain = 1 - alpha*(beta-1)
        # Fourier transform of W:
        #   hat(tent_1)(t) = (sin(t/2)/(t/2))^2
        #   hat(neg_lobes)(t) = -alpha * (beta-1) * cos(t * (1+beta)/2) * (sin(t*(beta-1)/4) / (t*(beta-1)/4))^2
        l1 = 0.0
        for t in ts:
            h0 = (math.sin(0.5 * t) / (0.5 * t)) ** 2
            u = 0.25 * (beta - 1.0) * t
            h1 = -alpha * (beta - 1.0) * math.cos(0.5 * (1.0 + beta) * t) * ((math.sin(u) / u) ** 2 if u != 0 else 1.0)
            l1 += abs(h0 + h1) * dt
        # integral over (-infty, infty) is 2 * l1
        l1_norm_over_2pi = (2.0 * l1) / (2.0 * math.pi)
        # Asymptotic Cramér constant C = 2 * L_crit / (sqrt(x) log x)
        # Main term = L * main. Zero sum ~ (1/2) * sqrt(x) * log(x) * (l1_norm_over_2pi).
        # Wait: for positive tent (alpha=0): main=1, l1_norm_over_2pi = 1.0, so L_crit = 0.5 * sqrt(x) log x, C = 2*L_crit = 1.0!
        cramer_c = (l1_norm_over_2pi / main) if main > 0 else float("inf")
        return main, neg_mass, l1_norm_over_2pi, cramer_c

    for alpha, beta in [(0.0, 2.0), (0.1, 2.0), (0.2, 2.0), (0.3, 2.0), (0.2, 3.0), (0.4, 2.0), (0.5, 1.8)]:
        main, neg_mass, l1n, cc = eval_family(alpha, beta)
        print(f"  {alpha:6.2f} {beta:6.2f} | {main:10.4f} {neg_mass:8.4f} {0.0:9.4f} {main:9.4f} {l1n:16.4f} {cc:9.4f}")

    # Now test Case 2 (CMS trick!): W(u) = (1 - |u|/beta)_+ is POSITIVE on (-beta, beta) (beta > 1),
    # so ||hat(W)||_1 / (2pi) = 1 (unchanged!), main term = beta * L,
    # and we SUBTRACT the primes in (-beta*L, -L) U (L, beta*L) using Brun-Titchmarsh!
    # Wait: on (L, beta*L), weight is (1 - u/beta), whose integral is (beta - 1)^2 / (2*beta) * L.
    # For TWO sides, total outer weight integral is ((beta - 1)^2 / beta) * L.
    # Brun-Titchmarsh bounds sum_{outer} Lambda(n) W(n) <= B_BT * ((beta - 1)^2 / beta) * L,
    # where B_BT = 2 * (log x / log((beta-1)*L)) -> 4 at L ~ sqrt(x) (WAIT: 4 * ((beta-1)^2/beta)!)
    # Let's optimize over beta > 1!
    print("\n  === 3. CMS Extended-Positive-Support + Brun-Titchmarsh Optimization ===")
    print("  Using W(u) = (1 - |u|/beta)_+ on [-beta*L, beta*L] (so ||hat(W)||_1/(2pi) = 1/beta!):")
    print("    Main term on [-beta*L, beta*L] = beta * L")
    print("    Zero sum on [-beta*L, beta*L]  ~ (1/2) * sqrt(x) * log(x)  (scaled by 1/beta relative to L!)")
    print("    Outer-lobe BT upper bound      = B_BT * ((beta - 1)^2 / beta) * L  (with B_BT = 4 at sqrt(x) scale)")
    print("    Net main term                  = L * (beta - B_BT * (beta - 1)^2 / beta)")
    print("    => Cramér constant C = 2 * L_crit / (sqrt(x) log x) = 1 / (beta - B_BT * (beta - 1)^2 / beta)")
    for b_bt in [4.0, 2.0]:
        best_c = 1e9
        best_beta = 1.0
        for k in range(100, 300):
            beta = k / 100.0
            net = beta - b_bt * ((beta - 1.0) ** 2) / beta
            if net > 0:
                c = 1.0 / net
                if c < best_c:
                    best_c = c
                    best_beta = beta
        print(f"    B_BT = {b_bt:.1f}: optimal beta = {best_beta:.2f} -> Cramér C = {best_c:.4f} (vs 1.0000 for beta=1)")

    # Check actual maximal-gap primes in [7, 10^7] for signed-weight margin at Andrica scale H = 2*sqrt(p) + 1
    print("\n  === 4. Empirical Prime-Sum Ratios on Maximal-Gap Primes at Andrica Scale H = 2*sqrt(p)+1 ===")
    p_idx = {p: i for i, p in enumerate(primes)}
    for p in max_gap_primes:
        i = p_idx[p]
        gap = primes[i + 1] - p
        H = int(2 * math.isqrt(p) + 1)
        # Count primes in (p, p + H] and in outer lobes [p - H/2, p) U (p + H, p + 3H/2]
        inner = sum(math.log(q) for q in range(p + 1, min(p + H + 1, LIMIT)) if q in prime_set)
        outer = sum(math.log(q) for q in range(max(2, p - H // 2), p) if q in prime_set) + \
                sum(math.log(q) for q in range(p + H + 1, min(p + H + H // 2 + 1, LIMIT)) if q in prime_set)
        bt_ratio = outer / (H * (4.0 * math.log(p) / math.log(max(3, H)))) if H > 2 else 0.0
        print(f"    p={p:>9d} gap={gap:>3d} H={H:>4d} | theta(inner)/H={inner/H:6.3f}  theta(outer)/H={outer/H:6.3f}  outer/BT_bound={outer/(4*H):6.3f}")

if __name__ == "__main__":
    cms_constant_analysis()
    test_signed_weights_on_primes()
