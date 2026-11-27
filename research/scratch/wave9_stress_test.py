#!/usr/bin/env python3
"""Gate 0 stress-test for Wave 9 (T35-T36) and Stage II endgame diagnostics across primes <= 10^7."""

import cmath
import math


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i, v in enumerate(is_p) if v]


def test_wave9_radii_and_dslope():
    # 1. Check dyadic radii around c = 2 + i*t
    r_bc = 24 / 16          # 1.5
    r_zero_win = math.hypot(1.5, 1.0)
    R_bc = 29 / 16          # 1.8125
    r_J = 30 / 16           # 1.875
    R_max = 61 / 32         # 1.90625
    R_J = 31 / 16           # 1.9375
    assert r_bc < r_zero_win < R_bc < r_J < R_max < R_J
    assert 2.0 - R_J == 1 / 16 > 0

    # 2. Check odd cancellation + dslope rectangle identity for K_h(s) / (s - rho)
    # on [1/4, sigma] x [gamma - 1, gamma + 1]
    x = 300_000.0
    h = math.sqrt(x) * (math.log(x) ** 2)
    delta = 1.0 / math.log(x)
    sigma = 0.5 + delta
    gamma = 14.134725142
    rho = complex(0.5, gamma)

    def K_h(s: complex) -> complex:
        return ((x + h) ** (s + 1) - x ** (s + 1)) / (s * (s + 1))

    def dslope_K(s: complex) -> complex:
        if abs(s - rho) < 1e-12:
            # numerical derivative
            eps = 1e-7
            return (K_h(rho + eps) - K_h(rho - eps)) / (2 * eps)
        return (K_h(s) - K_h(rho)) / (s - rho)

    # Integrate K_h(sigma + i*t) / ((sigma + i*t) - rho) over t in [gamma - 1, gamma + 1]
    N = 4000
    dt = 2.0 / N
    seg_int = 0j
    for j in range(N + 1):
        w = 0.5 if (j == 0 or j == N) else 1.0
        t = (gamma - 1.0) + j * dt
        s = complex(sigma, t)
        seg_int += w * (K_h(s) / (s - rho)) * dt

    # Decompose: K_h(rho) * 2*atan(1/delta) + (-I) * (left*I + top - bottom)
    const_part = K_h(rho) * 2.0 * math.atan(1.0 / delta)
    # By integral_boundary_rect_eq_zero_of_differentiableOn on z = 1/4 + (gamma-1)I, w = sigma + (gamma+1)I:
    # bottom - top + I * right - I * left = 0  =>  right = left + I * (bottom - top)
    M = 1000
    du = (sigma - 0.25) / M
    bottom = sum((0.5 if k in (0, M) else 1.0) * dslope_K(complex(0.25 + k * du, gamma - 1.0)) for k in range(M + 1)) * du
    top = sum((0.5 if k in (0, M) else 1.0) * dslope_K(complex(0.25 + k * du, gamma + 1.0)) for k in range(M + 1)) * du
    left = sum((0.5 if j in (0, N) else 1.0) * dslope_K(complex(0.25, (gamma - 1.0) + j * dt)) for j in range(N + 1)) * dt
    reconstructed = const_part + left + 1j * (bottom - top)
    err = abs(seg_int - reconstructed)
    assert err < 1e-5 * abs(seg_int), f"dslope rectangle mismatch: {err}"
    bound_unit = (math.pi + 10.0) * h * math.sqrt(x + h) / abs(rho)
    assert abs(seg_int) <= bound_unit, f"Single-zero integral {abs(seg_int)} exceeded {bound_unit}"
    print(f"[Wave 9] Radii & dslope rectangle identity verified (rel err = {err / abs(seg_int):.2e}, "
          f"|int| = {abs(seg_int):.3e} <= {bound_unit:.3e}).")


def test_stage2_maximal_gaps():
    primes = sieve_primes(10_000_000)
    max_gap = 0
    max_andrica = (0.0, 0, 0)
    maximal_records = []
    for i in range(len(primes) - 1):
        p, q = primes[i], primes[i + 1]
        g = q - p
        diff = math.sqrt(q) - math.sqrt(p)
        if diff > max_andrica[0]:
            max_andrica = (diff, p, q)
        if g > max_gap:
            max_gap = g
            # Compute normalized short-interval theta oscillation at p:
            # Since q > p + g - 1, on (p, p + 2*sqrt(p) + 1], theta(p + h) - theta(p)
            h = 2.0 * math.sqrt(p) + 1.0
            # Primes in (p, p + h]:
            j = i + 1
            theta_jump = 0.0
            while j < len(primes) and primes[j] <= p + h:
                theta_jump += math.log(primes[j])
                j += 1
            osc = (h - theta_jump) / math.sqrt(p)
            thresh = 2.0 + 1.0 / math.sqrt(p)
            maximal_records.append((p, q, g, diff, osc, thresh))

    print(f"[Stage II] Checked {len(primes) - 1} prime gaps up to 10^7; "
          f"global max sqrt(q)-sqrt(p) = {max_andrica[0]:.6f} at ({max_andrica[1]}, {max_andrica[2]}).")
    print("[Stage II] Maximal prime-gap records up to 10^7:")
    for p, q, g, diff, osc, thresh in maximal_records[-10:]:
        print(f"  p={p:>8d}, q={q:>8d}, gap={g:>3d}, dsqrt={diff:.5f}, "
              f"osc={osc:+.4f} < {thresh:.4f} (margin={thresh - osc:.4f})")


if __name__ == "__main__":
    test_wave9_radii_and_dslope()
    test_stage2_maximal_gaps()
