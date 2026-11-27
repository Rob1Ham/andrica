#!/usr/bin/env python3
"""Gate-0 check for T100 (All-n Oppermann Quadratic-Norm Dichotomy & Brahmagupta-Gauss Identity)."""
import math

def sieve(N):
    isp = bytearray([1]) * (N + 1)
    isp[0] = isp[1] = 0
    for i in range(2, int(N**0.5) + 1):
        if isp[i]:
            isp[i*i:N+1:i] = bytearray(len(isp[i*i:N+1:i]))
    return [i for i, v in enumerate(isp) if v]

primes = sieve(500000)
viol_block = 0
viol_bg = 0
for n, p in enumerate(primes):
    s = math.isqrt(p)
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    if p <= s * (s + 1):
        A = s
        rs = list(range(p - s * s + 1, 2 * s + 1))
        assert len(rs) >= s
    else:
        A = s + 1
        rs = list(range(1, s + 3))
        assert len(rs) == s + 2
    for r in rs:
        m = A * A + r
        if not (p < m <= U):
            viol_block += 1
            print(f"BLOCK VIOL n={n} p={p} A={A} r={r} m={m} U={U}")
    # Also test Brahmagupta-Gauss on first 300 primes
    if n < 300:
        for r in rs:
            m = A * A + r
            for d in range(2, A + 2):
                if m % d == 0:
                    # centered remainder u in (-d/2, d/2]
                    rem = A % d
                    if 2 * rem <= d:
                        k = A // d
                        u = rem
                    else:
                        k = A // d + 1
                        u = rem - d
                    assert A == k * d + u and 2 * abs(u) <= d
                    assert (u * u + r) % d == 0
                    assert (A * u + r) % d == 0
                    c = (u * u + r) // d
                    q = m // d
                    v = (A * u + r) // d
                    if c * q != v * v + r * k * k or c < 1 or 4 * d * c > d * d + 4 * r:
                        viol_bg += 1
                        print(f"BG VIOL p={p} d={d} c={c} q={q} v={v} k={k}")

print(f"[Gate-0 T100] Tested {len(primes)} primes (n=0..{len(primes)-1}): viol_block={viol_block}, viol_bg={viol_bg}")
assert viol_block == 0 and viol_bg == 0
print("ALL T100 GATE-0 CHECKS PASSED (0 VIOLATIONS, INCLUDING n=0 p=2 AND n=1 p=3)!")
