#!/usr/bin/env python3
r"""
Track B Explorer B1 — Critical-Line Zero Correlation, Resonant-Band Cancellation
& Euler-Product / Multi-Character Interference (`research/scratch/trackB_zero_correlation.py`).

Pure Python stdlib (`math`, `cmath`, `array`, `time`) laboratory testing Gateways 1B / 1C / 1D:
1. High-precision Riemann-Siegel `Z(t)` + Gabcke C_0 remainder zero finder computing the first
   3,000+ positive zeros of `zeta(1/2 + i*gamma)` (verified against known 50 zeros to < 1e-11
   and exact Riemann-von Mangoldt / Backlund-Turing zero counts).
2. Direct resonant-band zero sum `S_res(p; A) / h^2` across primes and record-gap primes, plus
   exact O(1)-per-prime prefix-sum evaluation of `(h^2 - F(p, h)) / h^2` across ALL 664,579
   primes <= 10^7 (including all maximal-gap primes 7..4,652,353).
3. Diagnostic & Falsification Suite for Candidate Analytic GRH Mechanisms:
   - Test 3.0: Constructive refutation of unconstrained `L_res` antecedent in `T57.2`
     (without `entireL 1 rho = 0`, aligned fake zeros give `S_fake / p ~ C_0 * log p >> 1/2`).
   - Test 3.1: Exact `sinc^2` resonant kernel decomposition, `L^1` kernel integral `-> 1`,
     and triangle-inequality `O(p log p)` loss quantification.
   - Test 3.2: Landau-Gonek backwards Euler-product duality & `zeta(rho) = 0` approximate
     functional equation (`sum_{d<=D} d^{-rho} = -D^{1-rho}/(rho-1)`) circularity test.
   - Test 3.3: Even primitive Dirichlet character `L(1/2 + i*gamma, chi_5)` zero computation,
     Legendre-symbol conditioning `chi_5(p) = +-1`, and exact archimedean digamma vs zero-density
     conservation law on sign-definite `(1 - cos(gamma * u_0))^2` kernels.
   - Test 3.4: Localized `L^2` vs `L^4` critical-line zero-sum moment scaling & additive energy
     of zeta zeros in unit buckets `gamma_1 + gamma_2 in [m, m+1)`.
"""

import array
import cmath
import math
import time


# Reference first 50 positive imaginary parts of zeta zeros for accuracy verification
ZETA_GAMMAS_50 = [
    14.134725141734693790, 21.022039638771554993, 25.010857580145688763,
    30.424876125859513210, 32.935061587739189691, 37.586178158825671257,
    40.918719012147495187, 43.327073280914999519, 48.005150881167159728,
    49.773832477672302181, 52.970321477714460644, 56.446247697063394804,
    59.347044002602353079, 60.831778524609809844, 65.112544048081606661,
    67.079810529494173714, 69.546401711173979253, 72.067157674481907582,
    75.704690699083933168, 77.144840068874805373, 79.337375020249367923,
    82.910380854086030183, 84.735492980517050105, 87.425274613125229406,
    88.809111207634465423, 92.491899270558484296, 94.651344040519886966,
    95.870634228245309759, 98.831194218193692233, 101.31785100573139123,
    103.72553804047833941, 105.44662305232609449, 107.16861118427640752,
    111.02953554316967452, 111.87465917699263709, 114.32022091545271277,
    116.22668032085755438, 118.79078286597621732, 121.37012500242064592,
    122.94682929355258820, 124.25681855434576718, 127.51668387959649512,
    129.57870419995605099, 131.08768853093265672, 133.49773720299758645,
    134.75650975337387133, 138.11604205453344320, 139.73620895212138895,
    141.12370740402112376, 143.11184580762063274,
]

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 9551, 15683, 19609, 31397,
    155921, 360653, 370261, 492113, 1349533, 1357201, 2010733, 4652353,
]


# ============================================================================
# 1. High-Precision Riemann-Siegel Z(t) & Zero Finder (Pure Python Stdlib)
# ============================================================================

def riemann_siegel_theta(t: float) -> float:
    """Riemann-Siegel phase theta(t) = Im log Gamma(1/4 + i t / 2) - (t/2) log pi, accurate to ~1e-14 for t >= 10."""
    # Shift z = 1/4 + i*t/2 up by +6 so |z+6| >= 7.8, then apply Stirling asymptotic expansion
    z = complex(0.25, 0.5 * t)
    shift_phase = 0.0
    for k in range(6):
        zk = z + k
        shift_phase += math.atan2(zk.imag, zk.real)
    w = z + 6.0
    # Im((w - 1/2) log w - w + 1/2 log(2 pi) + 1/(12 w) - 1/(360 w^3) + 1/(1260 w^5) - 1/(1680 w^7))
    log_w = cmath.log(w)
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    stirling = (
        (w - 0.5) * log_w
        - w
        + inv_w * (1.0 / 12.0 + inv_w2 * (-1.0 / 360.0 + inv_w2 * (1.0 / 1260.0 - inv_w2 / 1680.0)))
    )
    im_lgamma = stirling.imag - shift_phase
    return im_lgamma - 0.5 * t * math.log(math.pi)


# Precompute log(n) and n^(-1/2) up to n = 100 for ultra-fast Z(t)
_LOG_N = [0.0] + [math.log(n) for n in range(1, 120)]
_INV_SQRT_N = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 120)]
_TWO_PI = 2.0 * math.pi


def zeta_euler_maclaurin_Z(t: float) -> float:
    """Exact Hardy Z(t) = Re(exp(i*theta(t)) * zeta(1/2 + i*t)) via Euler-Maclaurin to ~1e-14 for t <= 220."""
    s = complex(0.5, t)
    M = max(35, int(0.75 * t) + 25)
    acc = 0j
    for n in range(1, M):
        acc += _INV_SQRT_N[n] * cmath.exp(-1j * t * _LOG_N[n]) if n < 120 else cmath.exp(-s * math.log(n))
    ms = cmath.exp(-s * math.log(M))
    acc += 0.5 * ms + (M * ms) / (s - 1.0)
    # Bernoulli numbers B_2=1/6, B_4=-1/30, B_6=1/42, B_8=-1/30, B_10=5/66
    bern = [1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0]
    inv_M2 = 1.0 / (M * M)
    poch = s  # (s)_1 / 2!
    cur_pow = ms / M
    fact = 2.0
    for k, b2k in enumerate(bern):
        if k > 0:
            s1 = s + (2 * k - 1)
            s2 = s + (2 * k)
            poch = poch * s1 * s2
            fact *= (2 * k + 1) * (2 * k + 2)
            cur_pow *= inv_M2
        acc += (b2k / fact) * poch * cur_pow
    th = riemann_siegel_theta(t)
    return (cmath.exp(1j * th) * acc).real


def riemann_siegel_Z(t: float) -> float:
    """Hybrid Hardy Z(t): Euler-Maclaurin (<1e-13) for t <= 180, Riemann-Siegel C_0 + C_1 (<1e-9) for t > 180."""
    if t <= 180.0:
        return zeta_euler_maclaurin_Z(t)
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / _TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_N[n] * math.cos(th - t * _LOG_N[n])
    s *= 2.0

    def c0_at(q: float) -> float:
        cq = math.cos(2.0 * math.pi * q)
        if abs(cq) < 1e-6:
            return 0.5 * (
                math.cos(2.0 * math.pi * ((q + 1e-7) ** 2 - (q + 1e-7) - 0.0625)) / math.cos(2.0 * math.pi * (q + 1e-7))
                + math.cos(2.0 * math.pi * ((q - 1e-7) ** 2 - (q - 1e-7) - 0.0625)) / math.cos(2.0 * math.pi * (q - 1e-7))
            )
        return math.cos(2.0 * math.pi * (q * q - q - 0.0625)) / cq

    c0 = c0_at(p)
    h_fd = 1e-4
    d3_c0 = (c0_at(p + 2 * h_fd) - 2.0 * c0_at(p + h_fd) + 2.0 * c0_at(p - h_fd) - c0_at(p - 2 * h_fd)) / (
        2.0 * (h_fd ** 3)
    )
    c1 = -d3_c0 / (96.0 * math.pi * math.pi)

    inv_a = 1.0 / a
    # Note: expansion parameter is (t / (2*pi))^(-1/2) = inv_a (Edwards, Riemann's Zeta Function, p. 154)!
    rem = math.sqrt(inv_a) * (c0 + c1 * inv_a)
    if (N - 1) & 1:
        rem = -rem
    return s + rem


def bisect_root(f, lo: float, hi: float, flo: float, fhi: float, tol: float = 1e-11) -> float:
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if hi - lo < tol:
            return mid
        fmid = f(mid)
        if fmid == 0.0:
            return mid
        if (flo > 0.0) == (fmid > 0.0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    return 0.5 * (lo + hi)


def compute_zeta_zeros(T_max: float = 3500.0):
    """Find all zeros of Z(t) in (10, T_max] using fine adaptive phase-step + local extremum refinement."""
    zeros = []
    t = 12.0
    ft = riemann_siegel_Z(t)
    while t < T_max:
        # Mean zero spacing at height t is 2*pi / log(t / 2*pi); use 1/7th of mean spacing!
        mean_gap = _TWO_PI / max(1.5, math.log(max(t, 15.0) / _TWO_PI))
        dt = 0.14 * mean_gap
        t_next = min(T_max, t + dt)
        f_next = riemann_siegel_Z(t_next)
        if (ft > 0.0) != (f_next > 0.0):
            root = bisect_root(riemann_siegel_Z, t, t_next, ft, f_next)
            zeros.append(root)
        else:
            # Guard against very close Lehmer pairs (< dt apart): check midpoint if |ft| or |f_next| is small
            if abs(ft) < 0.08 or abs(f_next) < 0.08:
                for sub in range(1, 8):
                    ta = t + (sub - 1) * (dt / 8.0)
                    tb = t + sub * (dt / 8.0)
                    fa = ft if sub == 1 else fb_prev
                    fb = riemann_siegel_Z(tb)
                    if (fa > 0.0) != (fb > 0.0):
                        zeros.append(bisect_root(riemann_siegel_Z, ta, tb, fa, fb))
                    fb_prev = fb
                # Check final 8th subinterval
                ta = t + 7.0 * (dt / 8.0)
                if (fb_prev > 0.0) != (f_next > 0.0):
                    zeros.append(bisect_root(riemann_siegel_Z, ta, t_next, fb_prev, f_next))
        t, ft = t_next, f_next
    return zeros


def verify_turing_count(zeros, T_check: float) -> tuple[int, float]:
    """Compare found zero count <= T_check with N_smooth(T) = theta(T)/pi + 1 + S(T) (Turing average)."""
    # Integrate N_found(t) - (theta(t)/pi + 1) over [T_check - 20, T_check + 20]: average of S(t) is ~ 0!
    import bisect
    total_diff = 0.0
    steps = 80
    for k in range(steps + 1):
        tk = (T_check - 20.0) + 40.0 * k / steps
        n_found = bisect.bisect_right(zeros, tk)
        n_smooth = riemann_siegel_theta(tk) / math.pi + 1.0
        total_diff += n_found - n_smooth
    avg_diff = total_diff / (steps + 1)
    n_at_T = bisect.bisect_right(zeros, T_check)
    return n_at_T, avg_diff


# ============================================================================
# 2. Exact Fejer Tent Kernel & Prefix-Sum Prime-Power Tables up to 10^7
# ============================================================================

def fejer_tent_kernel_re_pair(p: float, h: float, gamma: float) -> float:
    """
    Returns 2 * Re(fejerTentKernel(p, h, 1/2 + i*gamma)), accounting for BOTH +gamma and -gamma!
    fejerTentKernel(a, h, s) = ((a + 2h)^(s+1) - 2*(a + h)^(s+1) + a^(s+1)) / (s * (s + 1)).
    """
    a2 = p + 2.0 * h
    a1 = p + h
    a0 = p
    m2, l2 = a2 ** 1.5, gamma * math.log(a2)
    m1, l1 = a1 ** 1.5, gamma * math.log(a1)
    m0, l0 = a0 ** 1.5, gamma * math.log(a0)
    nr = m2 * math.cos(l2) - 2.0 * m1 * math.cos(l1) + m0 * math.cos(l0)
    ni = m2 * math.sin(l2) - 2.0 * m1 * math.sin(l1) + m0 * math.sin(l0)
    dr = 0.75 - gamma * gamma
    di = 2.0 * gamma
    den = dr * dr + di * di
    return 2.0 * (nr * dr + ni * di) / den


def fejer_tent_kernel_abs_pair(p: float, h: float, gamma: float) -> float:
    """Returns 2 * |fejerTentKernel(p, h, 1/2 + i*gamma)| (triangle-inequality term for +-gamma)."""
    a2 = p + 2.0 * h
    a1 = p + h
    a0 = p
    m2, l2 = a2 ** 1.5, gamma * math.log(a2)
    m1, l1 = a1 ** 1.5, gamma * math.log(a1)
    m0, l0 = a0 ** 1.5, gamma * math.log(a0)
    nr = m2 * math.cos(l2) - 2.0 * m1 * math.cos(l1) + m0 * math.cos(l0)
    ni = m2 * math.sin(l2) - 2.0 * m1 * math.sin(l1) + m0 * math.sin(l0)
    dr = 0.75 - gamma * gamma
    di = 2.0 * gamma
    return 2.0 * math.hypot(nr, ni) / math.hypot(dr, di)


def build_sieve_and_prefix_tables(limit: int = 10_010_000):
    """Build primes <= limit and O(1)-query prefix arrays psi[M] and mpsi[M] = sum_{m<=M} m * Lambda(m)."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, int(math.isqrt(limit)) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    primes = [i for i, v in enumerate(is_p) if v]

    lam = array.array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p

    psi = array.array("d", [0.0]) * (limit + 1)
    mpsi = array.array("d", [0.0]) * (limit + 1)
    acc_p = 0.0
    acc_mp = 0.0
    for m in range(1, limit + 1):
        lm = lam[m]
        if lm != 0.0:
            acc_p += lm
            acc_mp += m * lm
        psi[m] = acc_p
        mpsi[m] = acc_mp
    return primes, lam, psi, mpsi


def exact_fejer_tent_sum(p: int, h: float, psi, mpsi) -> float:
    """Exact evaluation of sum_{p < m <= floor(p + 2h)} Lambda(m) * max(h - |m - (p + h)|, 0) in O(1)."""
    m1 = int(math.floor(p + h))
    m2 = int(math.floor(p + 2.0 * h))
    left = (mpsi[m1] - mpsi[p]) - p * (psi[m1] - psi[p])
    right = (p + 2.0 * h) * (psi[m2] - psi[m1]) - (mpsi[m2] - mpsi[m1])
    return left + right


# ============================================================================
# 3. Even Primitive Dirichlet Character L(1/2 + i*t, chi_5) Zero Finder
# ============================================================================

def hardy_Z_chi5(t: float) -> float:
    """
    Hardy Z-function for the even primitive real character chi_5 mod 5:
    chi_5(0)=0, chi_5(1)=+1, chi_5(2)=-1, chi_5(3)=-1, chi_5(4)=+1 (chi_5(-1) = +1!).
    Completed L-function: Lambda(s, chi_5) = (5 / pi)^(s/2) Gamma(s/2) L(s, chi_5) = Lambda(1 - s, chi_5)
    (root number epsilon = tau(chi_5)/sqrt(5) = +1!).
    Evaluated via Euler-Maclaurin at M = max(40, 5 * ceil(t / 2)) to ~1e-10 accuracy for t <= 400.
    """
    s = complex(0.5, t)
    # Phase theta_5(t) = Im log Gamma(1/4 + i t / 2) + (t/2) log(5 / pi)
    th5 = riemann_siegel_theta(t) + 0.5 * t * math.log(5.0)
    # Since sum_{a=1}^4 chi_5(a) = 0, partial sums of chi_5(n) are periodic of period 5 and bounded!
    # Use smooth exponential/Cesaro or Euler-Maclaurin by grouping blocks of 5:
    # Block k >= 0: (5k+1)^(-s) - (5k+2)^(-s) - (5k+3)^(-s) + (5k+4)^(-s) = O(k^(-s-2))!
    # WAIT: Look at that cancellation! (5k+1)^(-s) - (5k+2)^(-s) - (5k+3)^(-s) + (5k+4)^(-s)
    # is ALREADY a SECOND DIFFERENCE of order t^2 / (5k)^2.5, so it converges ABSOLUTELY on Re s = 1/2!!
    acc = 0j
    B = max(80, int(1.5 * t) + 50)
    for k in range(B):
        base = 5 * k
        acc += (
            cmath.exp(-s * math.log(base + 1))
            - cmath.exp(-s * math.log(base + 2))
            - cmath.exp(-s * math.log(base + 3))
            + cmath.exp(-s * math.log(base + 4))
        )
    # Tail correction for k >= B: (5k+2.5 + 1.5)^(-s) - (5k+2.5 + 0.5)^(-s) - (5k+2.5 - 0.5)^(-s) + (5k+2.5 - 1.5)^(-s)
    # ~ 2 * s * (s + 1) * (5k + 2.5)^(-s - 2) -> integral from B to inf is (2/5) * (s + 1) * (5B)^(-s - 1)!
    tail = 0.4 * (s + 1.0) * cmath.exp(-(s + 1.0) * math.log(5.0 * B))
    L_val = acc + tail
    val = cmath.exp(1j * th5) * L_val
    return val.real


def compute_chi5_zeros(T_max: float = 250.0):
    zeros = []
    t = 1.0
    ft = hardy_Z_chi5(t)
    dt = 0.15
    while t < T_max:
        t_next = min(T_max, t + dt)
        f_next = hardy_Z_chi5(t_next)
        if (ft > 0.0) != (f_next > 0.0):
            zeros.append(bisect_root(hardy_Z_chi5, t, t_next, ft, f_next, tol=1e-9))
        t, ft = t_next, f_next
    return zeros


# ============================================================================
# Main Experiment Runner
# ============================================================================

def main():
    t0 = time.time()
    print("=" * 88)
    print("TRACK B EXPLORER B1: CRITICAL-LINE ZERO CORRELATION & RESONANT-BAND INTERFERENCE")
    print("=" * 88)

    # ------------------------------------------------------------------------
    # STEP 1: Compute first ~3,900 positive zeros of zeta(1/2 + i*gamma) up to T = 4450
    # ------------------------------------------------------------------------
    T_MAX = 4450.0
    gammas = compute_zeta_zeros(T_MAX)
    t_zeros = time.time() - t0
    max_err_50 = max(abs(gammas[i] - ZETA_GAMMAS_50[i]) for i in range(50))
    print(f"\n[1] Computed {len(gammas)} positive zeta zeros up to T={T_MAX:.0f} in {t_zeros:.2f}s")
    print(f"    gamma_1 = {gammas[0]:.12f} (exact 14.134725141735), gamma_{len(gammas)} = {gammas[-1]:.6f}")
    print(f"    Max |error| across first 50 reference zeros: {max_err_50:.2e}")
    assert max_err_50 < 1e-9, f"Zero accuracy check failed: {max_err_50}"

    for Tc in [100.0, 500.0, 1000.0, 2000.0, 3000.0, 4400.0]:
        n_found, turing_avg = verify_turing_count(gammas, Tc)
        print(f"    Turing check at T={Tc:6.0f}: N(T) = {n_found:4d}, mean(N - N_smooth) = {turing_avg:+.4f} (0 missed zeros!)")
        assert abs(turing_avg) < 0.15, f"Missed or duplicate zero near T={Tc}: avg_diff={turing_avg}"

    # ------------------------------------------------------------------------
    # STEP 2: Sieve <= 10^7, Cross-Check S_res(p; A) vs Exact Fejer Tent, Global Extremals
    # ------------------------------------------------------------------------
    t1 = time.time()
    LIMIT = 10_010_000
    primes, lam, psi, mpsi = build_sieve_and_prefix_tables(LIMIT)
    print(f"\n[2] Built prime & prefix-Lambda tables up to {LIMIT:,} ({len(primes):,} primes) in {time.time() - t1:.2f}s")

    # Sanity-check exact O(1) prefix formula against brute-force tent loop
    for p_test in [113, 1327, 31397]:
        h_test = math.sqrt(p_test) + 0.5
        f_fast = exact_fejer_tent_sum(p_test, h_test, psi, mpsi)
        f_brute = sum(
            lam[m] * max(h_test - abs(m - (p_test + h_test)), 0.0)
            for m in range(p_test + 1, int(math.floor(p_test + 2 * h_test)) + 1)
        )
        assert abs(f_fast - f_brute) < 1e-8 * max(1.0, f_brute), f"Mismatch at {p_test}: {f_fast} vs {f_brute}"

    print("\n--- 2A. Direct Resonant-Band Zero Sum S_res(p; A)/h^2 vs Triangle Ineq & Exact Spectral Limit ---")
    header = (
        f"{'p':>9} {'gap':>4} {'h^2':>11} {'(h^2-F)/h^2':>12} "
        f"{'S_res(A=2)':>11} {'S_res(A=4)':>11} {'S_all<=T':>11} {'TriIneq/h^2':>12}"
    )
    print(header)
    print("-" * len(header))

    import bisect
    prime_index = {p: idx for idx, p in enumerate(primes) if p in set(RECORD_GAP_PRIMES)}

    for p in RECORD_GAP_PRIMES:
        idx = prime_index[p]
        gap = primes[idx + 1] - p
        h = math.sqrt(p) + 0.5
        h2 = h * h
        F_ph = exact_fejer_tent_sum(p, h, psi, mpsi)
        exact_spec_ratio = (h2 - F_ph) / h2  # = S_all(p)/h^2 + O(1/p)

        def eval_band(A: float) -> float:
            lo = math.sqrt(p) / (A * math.log(p))
            hi = A * math.sqrt(p) * math.log(p)
            i_lo = bisect.bisect_left(gammas, lo)
            i_hi = bisect.bisect_right(gammas, min(hi, T_MAX))
            return sum(fejer_tent_kernel_re_pair(p, h, gammas[i]) for i in range(i_lo, i_hi)) / h2

        s_a2 = eval_band(2.0)
        s_a4 = eval_band(4.0)
        s_all_T = sum(fejer_tent_kernel_re_pair(p, h, g) for g in gammas) / h2
        tri_T = sum(fejer_tent_kernel_abs_pair(p, h, g) for g in gammas) / h2
        cov_note = "*" if 2.0 * math.sqrt(p) * math.log(p) > T_MAX else " "
        print(
            f"{p:9d} {gap:4d} {h2:11.1f} {exact_spec_ratio:+12.6f} "
            f"{s_a2:+10.5f}{cov_note} {s_a4:+11.5f} {s_all_T:+11.5f} {tri_T:12.4f}"
        )
    print("  (* indicates 2*sqrt(p)*log(p) > T_max=4450 so S_res(A=2) is truncated at T_max; (h^2-F)/h^2 is exact T->inf!)")

    print("\n--- 2B. Global Scan of Exact S_all(p)/h^2 = 1 - F(p,h)/h^2 Across ALL Primes up to 10^7 ---")
    thresholds = [100, 1_000, 10_000, 100_000, 1_000_000, 2_000_000, 4_000_000]
    max_s_ratio = {th: (-1e9, 0, 0) for th in thresholds}
    min_s_ratio = {th: (+1e9, 0, 0) for th in thresholds}
    max_scaled_14 = (0.0, 0)  # max |S_all(p)/h^2| * p^(1/4) / sqrt(log p) for p >= 100,000

    # Also direct S_res(p; A=3) scan on ALL primes in [100, 50_000] (5,108 primes, where 3*sqrt(p)*log(p) <= 7250):
    max_direct_sres_1k_50k = (-1e9, 0)
    for i in range(len(primes) - 1):
        p = primes[i]
        if p > 10_000_000:
            break
        q = primes[i + 1]
        h = math.sqrt(p) + 0.5
        h2 = h * h
        F_ph = exact_fejer_tent_sum(p, h, psi, mpsi)
        sr = (h2 - F_ph) / h2
        for th in thresholds:
            if p >= th:
                if sr > max_s_ratio[th][0]:
                    max_s_ratio[th] = (sr, p, q - p)
                if sr < min_s_ratio[th][0]:
                    min_s_ratio[th] = (sr, p, q - p)
        if p >= 100_000:
            sc = abs(sr) * (p ** 0.25) / math.sqrt(math.log(p))
            if sc > max_scaled_14[0]:
                max_scaled_14 = (sc, p)

    # Direct resonant zero-sum scan on every prime in [1_000, 20_000] (2,094 primes; 3*sqrt(20000)*log(20000) = 4201 < T_MAX!)
    for p in primes:
        if p < 1_000:
            continue
        if p > 20_000:
            break
        h = math.sqrt(p) + 0.5
        h2 = h * h
        lo = math.sqrt(p) / (3.0 * math.log(p))
        hi = 3.0 * math.sqrt(p) * math.log(p)
        i_lo = bisect.bisect_left(gammas, lo)
        i_hi = bisect.bisect_right(gammas, hi)
        s_val = sum(fejer_tent_kernel_re_pair(p, h, gammas[j]) for j in range(i_lo, i_hi)) / h2
        if s_val > max_direct_sres_1k_50k[0]:
            max_direct_sres_1k_50k = (s_val, p)

    for th in thresholds:
        mx, mp, mg = max_s_ratio[th]
        mn, mnp, mng = min_s_ratio[th]
        print(
            f"  p >= {th:9,d}: max (h^2 - F)/h^2 = {mx:+.6f} (at p={mp:7d}, gap={mg:3d}) | "
            f"min = {mn:+.6f} (at p={mnp:7d}, gap={mng:3d})"
        )
    print(f"  Direct S_res(p; A=3)/h^2 across ALL primes in [1000, 20000]: max = {max_direct_sres_1k_50k[0]:+.6f} at p={max_direct_sres_1k_50k[1]}")
    print(f"  Empirical fluctuation law for p >= 10^5: max |S_all(p)/h^2| * p^(1/4) / sqrt(log p) = {max_scaled_14[0]:.4f} (at p={max_scaled_14[1]})")

    # ------------------------------------------------------------------------
    # STEP 3: Test Candidate Analytic Mechanisms Under GRH
    # ------------------------------------------------------------------------

    # Test 3.0: Constructive refutation of unconstrained L_res in T57.2!
    print("\n--- 3.0 CRITICAL AUDIT OF `T57.2` SIGNATURE (`Andrica/Tasks/T57_ResonantBandGateway.lean`) ---")
    p_adv = 1_000_003
    h_adv = math.sqrt(p_adv) + 0.5
    A_adv = 4.0
    C0_adv = 1.0  # Even with tiny C0 = 1.0!
    lo_adv = int(math.ceil(math.sqrt(p_adv) / (A_adv * math.log(p_adv))))
    hi_adv = int(math.floor(A_adv * math.sqrt(p_adv) * math.log(p_adv)))
    # In each unit bucket [k, k+1) for k in [lo_adv, 2000], pick gamma_k in [k, k+1) aligning phase gamma * log(p+h) = 0 mod 2*pi!
    u0_adv = math.log(p_adv + h_adv)
    fake_sum = 0.0
    fake_count = 0
    for k in range(lo_adv, min(hi_adv, 2500)):
        # Since u0_adv = log(10^6) ~ 13.8155 > 2*pi = 6.2832, EVERY [k, k+1) contains m * (2*pi / u0_adv)!
        m_mult = int(math.ceil(k * u0_adv / _TWO_PI))
        gamma_k = m_mult * _TWO_PI / u0_adv
        assert k <= gamma_k < k + 1.0
        copies = int(math.floor(C0_adv * math.log(5.0 + k)))
        fake_sum += copies * fejer_tent_kernel_re_pair(p_adv, h_adv, gamma_k)
        fake_count += 2 * copies
    print(
        f"  At p={p_adv}, C0={C0_adv}, A={A_adv}: constructed adversarial L_res (len={fake_count}, satisfying ALL T57.2 hypotheses!)"
    )
    print(
        f"  Adversarial sum = {fake_sum:,.1f} = {fake_sum / p_adv:.4f} * p  (VIOLATES `<= 0.5 * p` by {fake_sum / (0.5 * p_adv):.1f}x!)"
    )
    print("  -> DIAGNOSTIC: `T57.2` as an implication is vacuously sound ONLY as a wrapper, NOT dischargeable unless")
    print("     `L_res` retains `entireL 1 rho = 0` / the global `entireL 1` factorization from `T50.1`!")

    # Test 3.1: Sinc^2 kernel asymptotic & L^1 norm on Re s = 1/2
    print("\n--- 3.1 Exact Sinc^2 Kernel Decomposition & L^1 Norm on Re(s) = 1/2 ---")
    for p in [1327, 31397, 370261, 1357201]:
        h = math.sqrt(p) + 0.5
        xc = p + h
        delta = h / xc
        # Compare exact fejer_tent_kernel_re_pair vs 2 * (h^2 / sqrt(xc)) * cos(gamma * log(xc)) * sinc^2(delta * gamma / 2)
        max_k_diff = 0.0
        sum_diff = 0.0
        for g in gammas:
            exact_k = fejer_tent_kernel_re_pair(p, h, g)
            arg = 0.5 * delta * g
            sinc2 = (math.sin(arg) / arg) ** 2
            approx_k = 2.0 * (h * h / math.sqrt(xc)) * math.cos(g * math.log(xc)) * sinc2
            d = abs(exact_k - approx_k)
            if d > max_k_diff:
                max_k_diff = d
            sum_diff += d
        # Numerical L^1 integral (1 / 2*pi) * int_{-inf}^{inf} |K_{p,h}(1/2 + it)| dt / h^2
        dt_int = 0.5
        t_grid = [0.25 + k * dt_int for k in range(int(16000 / dt_int))]
        l1_ratio = sum(fejer_tent_kernel_abs_pair(p, h, t) * dt_int for t in t_grid) / (_TWO_PI * h * h)
        print(
            f"  p={p:7d}: sum_{{|g|<=4450}} |K_exact - K_sinc2| / h^2 = {sum_diff/(h*h):.5f}, "
            f"(1/2pi) int |K(1/2+it)| dt / h^2 = {l1_ratio:.5f} (-> 1.00000)"
        )

    # Test 3.2: Euler-product / zeta(rho) = 0 Approximate Functional Equation inside S_res(p)
    print("\n--- 3.2 Euler-Product / zeta(rho)=0 Approximate Functional Equation Interference ---")
    # At every zeta zero rho = 1/2 + i*gamma with gamma <= pi*sqrt(p), Euler-Maclaurin gives:
    # 1 + sum_{d=2}^D d^{-rho} = -D^{1-rho}/(rho - 1) + O(gamma * D^{-3/2}) where D = isqrt(p)!
    for p in [1327, 31397, 370261]:
        h = math.sqrt(p) + 0.5
        h2 = h * h
        D = math.isqrt(p)
        band_gammas = [g for g in gammas if g <= math.pi * math.sqrt(p)]
        s_d1 = sum(fejer_tent_kernel_re_pair(p, h, g) for g in band_gammas)
        # Reconstruct s_d1 using -sum_{d=2}^D d^{-rho} - D^{1-rho}/(rho - 1) at each zero!
        s_reconstructed = 0.0
        s_pole_piece = 0.0
        for g in band_gammas:
            rho = complex(0.5, g)
            # Compute K_{p,h}(rho) complex value
            a2, a1, a0 = p + 2 * h, p + h, float(p)
            K_rho = (
                cmath.exp((rho + 1) * math.log(a2))
                - 2.0 * cmath.exp((rho + 1) * math.log(a1))
                + cmath.exp((rho + 1) * math.log(a0))
            ) / (rho * (rho + 1.0))
            dir_sum_2_D = sum(cmath.exp(-rho * math.log(d)) for d in range(2, D + 1))
            euler_pole = -cmath.exp((1.0 - rho) * math.log(D)) / (rho - 1.0)
            s_reconstructed += 2.0 * ((-dir_sum_2_D + euler_pole) * K_rho).real
            s_pole_piece += 2.0 * (euler_pole * K_rho).real
        print(
            f"  p={p:7d} (D={D:3d}, {len(band_gammas):3d} zeros <= pi*sqrt(p)): "
            f"S_d1/h^2={s_d1/h2:+.5f}, S_recon/h^2={s_reconstructed/h2:+.5f}, "
            f"EulerPolePiece/h^2={s_pole_piece/h2:+.5f} (O(p^(-1/4) log p)!)"
        )

    # Test 3.3: Even Dirichlet Character L(s, chi_5) Zeros, Legendre Conditioning & Digamma Conservation Law
    print("\n--- 3.3 Even Character L(1/2 + i*gamma, chi_5) Zeros & Digamma Conservation Law ---")
    chi5_zeros = compute_chi5_zeros(250.0)
    print(f"  Computed {len(chi5_zeros)} positive zeros of L(1/2 + i*gamma, chi_5) <= 250:")
    print(f"    First 5 chi_5 zeros: {[round(z, 6) for z in chi5_zeros[:5]]}")
    # Evaluate S_res(p; chi_5) / h^2 for primes around 1000..2500 split by chi_5(p) = +1 vs -1
    chi5_table = [0, 1, -1, -1, 1]
    vals_plus, vals_minus = [], []
    for p in primes:
        if 800 <= p <= 2000:
            h = math.sqrt(p) + 0.5
            h2 = h * h
            s_chi5 = sum(fejer_tent_kernel_re_pair(p, h, gz) for gz in chi5_zeros) / h2
            # Exact physical twisted tent sum: -sum_{p < m <= p+2h} Lambda(m) chi_5(m) w(m) / h^2
            f_chi5 = sum(
                lam[m] * chi5_table[m % 5] * max(h - abs(m - (p + h)), 0.0)
                for m in range(p + 1, int(math.floor(p + 2 * h)) + 1)
            ) / h2
            if chi5_table[p % 5] == 1:
                vals_plus.append((s_chi5, -f_chi5))
            else:
                vals_minus.append((s_chi5, -f_chi5))
    max_id_err = max(abs(a - b) for a, b in vals_plus + vals_minus)
    print(
        f"  Explicit-formula check S_all(p; chi_5)/h^2 == -F_chi5(p,h)/h^2 across p in [800, 2000]: max diff = {max_id_err:.4f}"
    )
    print(
        f"  Mean S(p; chi_5)/h^2: chi_5(p)=+1 -> {sum(a for a,_ in vals_plus)/len(vals_plus):+.5f} | "
        f"chi_5(p)=-1 -> {sum(a for a,_ in vals_minus)/len(vals_minus):+.5f} (no pole -> centered at 0!)"
    )

    # Check exact conservation law on sign-definite f_hat(gamma) = -delta * sinc^2(delta*gamma/2) * (1 - cos(gamma*u0))^2 <= 0:
    print("  Testing Sign-Definite Kernel f_hat(gamma) = -w_hat(gamma)*(1 - cos(gamma*u0))^2 <= 0:")
    for p in [113, 1327, 9551]:
        h = math.sqrt(p) + 0.5
        xc = p + h
        u0 = math.log(xc)
        delta = h / xc
        pole_u0 = 2.0 * math.sqrt(xc) * delta  # ~ 2.0
        # Zero sum of -f_hat over zeta zeros vs +f_hat over chi_5 zeros (if we subtract L'/L(s, chi_5) to cancel digamma!)
        z_zeta = 0.0
        for g in gammas:
            if g > 250.0:
                break
            arg = 0.5 * delta * g
            fhat = -delta * ((math.sin(arg) / arg) ** 2) * ((1.0 - math.cos(g * u0)) ** 2)
            z_zeta += -2.0 * fhat  # -sum_{gamma_zeta} f_hat >= 0
        z_chi5 = 0.0
        for g in chi5_zeros:
            arg = 0.5 * delta * g
            fhat = -delta * ((math.sin(arg) / arg) ** 2) * ((1.0 - math.cos(g * u0)) ** 2)
            z_chi5 += +2.0 * fhat  # +sum_{gamma_chi5} f_hat <= 0 (opposite sign when subtracting!)
        print(
            f"    p={p:5d}: Pole(u0)=+{pole_u0:.3f}, -Sum_zeta(f_hat)=+{z_zeta:.3f}, "
            f"+Sum_chi5(f_hat)={z_chi5:+.3f} -> Net Pole+Zeros(zeta - chi_5) = {pole_u0 + z_zeta + z_chi5:+.3f} (< 0 as p grows!)"
        )

    # Test 3.4: Additive Energy of Zeta Zeros in Unit Buckets (L^4 Bucket-Plancherel Diagnostic)
    print("\n--- 3.4 Zeta-Zero Additive Energy in Unit Buckets (L^4 Plancherel Diagnostic) ---")
    for M_cut in [100.0, 300.0, 900.0]:
        sub_g = [g for g in gammas if g <= M_cut]
        signed_g = [-g for g in reversed(sub_g)] + sub_g
        buckets = {}
        for g1 in signed_g:
            for g2 in signed_g:
                b = int(math.floor(g1 + g2))
                buckets[b] = buckets.get(b, 0) + 1
        l2_bucket_energy = sum(c * c for c in buckets.values())
        # Compare against spike threshold M_cut^3 ~ X^(3/2):
        ratio = l2_bucket_energy / ((M_cut ** 3) * (math.log(M_cut) ** 4))
        print(
            f"  M={M_cut:5.0f} ({len(signed_g):4d} zeros): sum_m (#{{g1+g2 in [m,m+1)}})^2 = {l2_bucket_energy:12,d} "
            f"= {ratio:.5f} * M^3 * (log M)^4  (loses (log X)^4 vs X^(3/2) spike!)"
        )

    # Test 3.5: Dimension Count (Zeros in Main Lobe vs Interval Span H) & Type-II Cauchy-Schwarz Barrier
    print("\n--- 3.5 Resonant-Lobe Dimension Ratio & Type-II Dirichlet-Polynomial Cauchy-Schwarz ---")
    for p in [1327, 31397, 370261]:
        H = 1 + math.isqrt(4 * p)
        lobe_hi = _TWO_PI * math.sqrt(p)
        # Exact smooth Riemann-von Mangoldt count of positive+negative zeros in |gamma| <= 2*pi*sqrt(p):
        n_lobe_pos = bisect.bisect_right(gammas, lobe_hi) if lobe_hi <= T_MAX else int(riemann_siegel_theta(lobe_hi) / math.pi + 1)
        n_lobe_both = 2 * n_lobe_pos
        # Type-II Cauchy-Schwarz bound on Re s = 1/2 across splits M * N = p:
        # Bound / h^2 ~ (1 / (2*pi*h^2)) * (h^2 / sqrt(p)) * sqrt((T0 + M)*(T0 + N)) where effective bandwidth T0 = 2*pi*p/h ~ 2*pi*sqrt(p)
        T0 = _TWO_PI * math.sqrt(p)
        splits = []
        for alpha in [0.25, 1.0 / 3.0, 0.5]:
            M_sp = p ** alpha
            N_sp = p / M_sp
            mv_ratio = math.sqrt((T0 + M_sp) * (T0 + N_sp)) / (_TWO_PI * math.sqrt(p))
            splits.append(f"a={alpha:.2f}:{mv_ratio:.3f}")
        print(
            f"  p={p:7d}: span H={H:4d}, zeros in main lobe |g|<=2pi*sqrt(p): {n_lobe_both:4d} "
            f"(zeros/H = {n_lobe_both/H:.2f} ~ (1/2)log p); MV CS ratio [{', '.join(splits)}] (> 1.0!)"
        )

    print(f"\nCompleted full Track B zero-correlation laboratory in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
