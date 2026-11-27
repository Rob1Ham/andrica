#!/usr/bin/env python3
"""Gate-0 check for T102: Single-piece Kusmin-Landau for y <= D^2 / 4 and O(X^{11/24}) Type-I discrepancy up to M <= X^{2/3}."""
import math
import cmath

viol_kl = 0
for D in [5, 10, 27, 100, 350]:
    for B in [D + 1, int(1.4 * D), 2 * D]:
        for y in [0.1, 1.0, 0.05 * D * D, 0.25 * D * D]:
            z = sum(cmath.exp(2j * math.pi * y / d) for d in range(D, B))
            rhs = 8.0 * (D * D) / y
            if abs(z) > rhs + 1e-9:
                viol_kl += 1
                print(f"KL VIOL D={D} B={B} y={y}: |z|={abs(z)} rhs={rhs}")

max_ratio = 0.0
for X in [100, 1000, 10000, 100000, 500000]:
    M = int(round(X ** (2.0 / 3.0)))
    s = abs(sum((X / d - math.floor(X / d)) - 0.5 for d in range(2, M + 1)))
    r = s / (X ** (11.0 / 24.0))
    if r > max_ratio:
        max_ratio = r

print(f"[Gate-0 T102] Single-piece KL viol = {viol_kl}; max |S_saw(X, X^(2/3))| / X^(11/24) = {max_ratio:.6f}")
assert viol_kl == 0 and max_ratio < 2.0
print("ALL T102 GATE-0 CHECKS PASSED (0 VIOLATIONS)!")
