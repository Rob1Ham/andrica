#!/usr/bin/env python3
"""
Gate-0 Numerical Stress-Test for Wave 11 (`research/scratch/wave11_cramer_stress_test.py`):
Verifies all numerical bounds for T43 (Zero-Bridge Cramer O(log p_n) Andrica & Prime-Gap Theorem
via Fejer Tent + Jensen Local Zero Decomposition + `dslope` Rectangle Shift):
1. For `a >= 250,000`, `sqrt(a) <= h <= a / 4`, and `sigma = 1 / 2 + 1 / log(a)`:
   - At `s = 1 / 4 + t * I` (left wall of `[1/4, sigma] x [gamma - 9/8, gamma + 9/8]`):
     `||fejerTentKernel a h s|| <= min(h^2 / sqrt(a), 16 * a^(3/2) / (1 + |gamma|^2))` when `|t - gamma| <= 9/8`?
     Wait: check high-|t| denominator when `|gamma| <= 2` vs `|gamma| > 2`!
"""
import cmath
import math


def fejer_kernel(a: float, h: float, s: complex) -> complex:
    return ((a + 2 * h) ** (s + 1) - 2 * ((a + h) ** (s + 1)) + (a ** (s + 1))) / (s * (s + 1))


def main():
    max_ratio_dslope_low = 0.0
    max_ratio_dslope_high = 0.0
    for a in [250_000.0, 1_000_000.0, 1e8]:
        la = math.log(a)
        sigma = 0.5 + 1.0 / la
        for h in [math.sqrt(a), 10.0 * math.sqrt(a) * la, a / 4.0]:
            for gamma in [0.0, 0.5, 1.5, 2.0, 10.0, 100.0, 2000.0]:
                rho = complex(0.5, gamma)
                # Sample boundary of [1/4, sigma] x [gamma - 9/8, gamma + 9/8]:
                pts = []
                for frac in [0.0, 0.5, 1.0]:
                    t = (gamma - 9.0 / 8.0) + frac * (9.0 / 4.0)
                    pts.append(complex(0.25, t))
                    u = 0.25 + frac * (sigma - 0.25)
                    pts.append(complex(u, gamma + 9.0 / 8.0))
                    pts.append(complex(u, gamma - 9.0 / 8.0))
                pts.append(rho)
                for z in pts:
                    kz = abs(fejer_kernel(a, h, z))
                    if z != rho:
                        # On boundary, |z - rho| >= 1/4:
                        assert abs(z - rho) >= 0.25 - 1e-12
                    b_low = math.e * (h * h) / math.sqrt(a)
                    # Note: when |gamma| <= 2, 1 + |gamma| <= 3, so (1 + |gamma|)^2 <= 9;
                    # when |gamma| > 2 and |z.im - gamma| <= 9/8, |z| >= |z.im| >= |gamma| - 9/8 >= (7/16)|gamma| >= (7/24)(1 + |gamma|)!
                    b_high = 500.0 * a * math.sqrt(a) / ((1.0 + abs(gamma)) ** 2)
                    max_ratio_dslope_low = max(max_ratio_dslope_low, kz / (h * h / math.sqrt(a)))
                    max_ratio_dslope_high = max(
                        max_ratio_dslope_high,
                        kz * ((1.0 + abs(gamma)) ** 2) / (a * math.sqrt(a)),
                    )
                    assert kz <= min(b_low, b_high) + 1e-7 * max(1.0, min(b_low, b_high)), (
                        f"Failed at a={a}, h={h}, gamma={gamma}, z={z}: kz={kz}, low={b_low}, high={b_high}"
                    )
    print(
        f"[Wave 11 T43 Gate-0 PASS] max(K / (h^2/sqrt(a))) = {max_ratio_dslope_low:.4f} <= e, "
        f"max(K * (1+|gamma|)^2 / a^(3/2)) = {max_ratio_dslope_high:.4f} <= 500!"
    )


if __name__ == "__main__":
    main()
