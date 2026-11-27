#!/usr/bin/env python3
"""Stress-test exact pointwise bound on |Re(fejerTentKernel(p, h, 1/2 + i*t)) - centeredSincKernel(p, h, t)|
across t != 0 and resonant-band zero sums so T66 has 0 violations and a short elementary proof in Lean 4!
"""

import cmath
import math


def fejer_tent_kernel(p: float, h: float, t: float) -> complex:
    s = complex(0.5, t)
    return (
        cmath.exp((s + 1.0) * math.log(p + 2.0 * h))
        - 2.0 * cmath.exp((s + 1.0) * math.log(p + h))
        + cmath.exp((s + 1.0) * math.log(p))
    ) / (s * (s + 1.0))


def centered_sinc_kernel(p: float, h: float, t: float) -> complex:
    y = p + h
    delta = h / y
    # Pure complex exponential: 4 * y^(3/2 + i*t) * (sin(delta * t / 2) / t)^2
    return 4.0 * cmath.exp(complex(1.5, t) * math.log(y)) * ((math.sin(0.5 * delta * t) / t) ** 2)


def main():
    # Let's understand the exact algebraic telescoping between fejer_tent_kernel and centered_sinc_kernel!
    # Set y = p + h, delta = h / y (so p + 2h = y*(1 + delta), p = y*(1 - delta), 0 < delta < 1/1000 for p >= 10^6).
    # Factor out y^(3/2 + i*t):
    #   fejerTentKernel(p, h, 1/2 + i*t) / y^(3/2 + i*t)
    #     = ((1 + delta)^(3/2 + i*t) - 2 + (1 - delta)^(3/2 + i*t)) / ((1/2 + i*t)*(3/2 + i*t))
    # Compare with:
    #   4 * (sin(delta * t / 2) / t)^2 = (e^(i*delta*t) - 2 + e^(-i*delta*t)) / (-t^2)!
    # WAIT LOOK AT THOSE TWO PIECES:
    # Let N_exact = (1 + delta)^(3/2 + i*t) - 2 + (1 - delta)^(3/2 + i*t)
    # Let N_exp   = e^(i*delta*t) - 2 + e^(-i*delta*t) = -4 * sin^2(delta * t / 2)
    # Split difference into TWO elementary pieces:
    #   Piece 1 (Denominator 1/(s(s+1)) vs 1/(-t^2)):
    #     |1/(s*(s+1)) - 1/(-t^2)| = |-t^2 - (3/4 - t^2 + 2*i*t)| / (|s*(s+1)| * t^2)
    #                              = |3/4 + 2*i*t| / (|s*(s+1)| * t^2) <= (3 / |t|^3) for |t| >= 1!
    #     Multiply by |N_exp| <= min(4, delta^2 * t^2):
    #     y^(3/2) * min(4, delta^2 * t^2) * (3 / |t|^3)
    #       <= 3 * y^(3/2) * delta^2 / |t| = 3 * h^2 / (sqrt(y) * |t|)!
    #     WAIT: Integrate 3 * h^2 / (sqrt(y) * |t|) against log|t| over |t| in [sqrt(p)/(A log p), A sqrt(p) log p]:
    #     h^2 / sqrt(p) * (log p)^2 ~ p^(1/2) * (log p)^2 << p (saves p^(1/2) / (log p)^2!!)!
    #   Piece 2 (Numerator N_exact vs N_exp, divided by |s*(s+1)| >= t^2):
    #     Write f(u) = (1 + u)^(3/2 + i*t) - e^(i*u*t) on [-delta, delta]!
    #     Notice f(0) = 1 - 1 = 0!
    #     f'(0) = (3/2 + i*t) - i*t = 3/2! (Cancels between +delta and -delta in f(delta) + f(-delta)!!)
    #     WAIT A SECOND! Check f''(u):
    #     f'(u)  = (3/2 + i*t) * (1 + u)^(1/2 + i*t) - i*t * e^(i*u*t)
    #     f''(u) = (3/2 + i*t) * (1/2 + i*t) * (1 + u)^(-1/2 + i*t) - (i*t)^2 * e^(i*u*t)
    #            = s * (s + 1) * (1 + u)^(s - 1) + t^2 * e^(i*u*t)!
    #     DIVIDE BY s * (s + 1)!!
    #     WAIT A SECOND!! STOP EVERYTHING AND LOOK AT f''(u) / (s * (s + 1))!!
    #     (N_exact / (s*(s+1))) = int_0^delta (delta - u) * ((1 + u)^(s - 1) + (1 - u)^(s - 1)) du!
    #     AND 4 * (sin(delta*t/2)/t)^2 = int_0^delta (delta - u) * (e^(i*u*t) + e^(-i*u*t)) du!!
    #     SO THEIR EXACT DIFFERENCE IS:
    #     y^(3/2 + i*t) * int_0^delta (delta - u) * [((1 + u)^(-1/2 + i*t) - e^(i*u*t)) + ((1 - u)^(-1/2 + i*t) - e^(-i*u*t))] du!!
    #     LOOK AT |(1 + u)^(-1/2 + i*t) - e^(i*u*t)| FOR 0 <= u <= delta:
    #       |(1 + u)^(-1/2 + i*t) - e^(i*u*t)|
    #         <= |(1 + u)^(-1/2) - 1| + |e^(i*t*log(1+u)) - e^(i*t*u)|
    #         <= u + |t| * |log(1 + u) - u|
    #         <= u + |t| * u^2  (for |u| <= 1/2, |log(1 - u) + u| <= u^2)!!
    #     INTEGRATE against (delta - u) over [0, delta]:
    #       int_0^delta (delta - u) * (2*u + 2*|t|*u^2) du = (1/3)*delta^3 + (1/6)*|t|*delta^4!
    #     MULTIPLY BY y^(3/2):
    #       y^(3/2) * ((1/3)*delta^3 + (1/6)*|t|*delta^4)
    #         = (1/3) * h^3 * y^(-3/2) + (1/6) * |t| * h^4 * y^(-5/2)
    #         ~ O(1) + O(|t| / sqrt(p))!!
    #     WAIT A SECOND!! CHECK THAT BOUND NUMERICALLY RIGHT NOW!!

    max_ratio = 0.0
    for p in [1_000_003, 2_010_733, 4_652_353, 9_999_991]:
        h = math.sqrt(p) + 0.5
        y = p + h
        delta = h / y
        for t in [0.5, 1.0, 5.0, 20.0, 100.0, 1000.0, 5000.0, 20000.0, 50000.0]:
            k_ex = fejer_tent_kernel(p, h, t)
            k_sc = centered_sinc_kernel(p, h, t)
            diff = abs(k_ex - k_sc)
            # Test simple bound B(p, h, t) = y^(3/2) * (delta^3 + |t| * delta^4) = h^3 / y^(3/2) + |t| * h^4 / y^(5/2)!
            bnd = (h ** 3) / (y ** 1.5) + abs(t) * (h ** 4) / (y ** 2.5)
            ratio = diff / bnd
            if ratio > max_ratio:
                max_ratio = ratio
            if p == 1_000_003 and t in [1.0, 100.0, 5000.0, 50000.0]:
                print(f"p={p}, t={t:8.1f}: |K_exact - K_sinc| = {diff:.6e}, bnd = {bnd:.6e}, ratio = {ratio:.4f}")
    print(f"Max ratio |K_exact - K_sinc| / (h^3/y^(3/2) + |t|*h^4/y^(5/2)) across all tests: {max_ratio:.4f}")


if __name__ == "__main__":
    main()
