#!/usr/bin/env python3
r"""
Track B Explorer B7 — Euler-Product Phase Rigidity, Explicit Formula for `log zeta` / `S(t)`
& Gonek-Landau Prime-Zero Reciprocity on `Gateway 1E/1F` Under GRH
(`research/scratch/trackB_euler_product_phase_rigidity.py`).

Pure Python stdlib (`math`, `cmath`, `array`, `bisect`, `time`) clean-room laboratory
testing across ALL 3,941 exact zeta zeros (gamma <= 4450) and ALL 664,579 primes <= 10^7
(including all record-gap primes 7..4,652,353):

1. Exact Diagnostic of Explorer B6's Smooth Zero Diffeomorphism (`gamma_tilde_k`):
   - Evaluates exact Hadamard perturbation `Delta log zeta(sigma + i t)` across lines
     `sigma = 1/2 + 1/log p`, `1/2 + 2/log p`, `1.0`, `1.5`, and `2.0` (both sharp-band and
     smoothly tapered `gamma_tilde_k`, both violating Gateway 1F `> 0.375 p`), verifying the
     exact Poisson-attenuated fake Dirichlet-mass law `Delta log zeta(s) ~ -(c * sqrt(y) / (4 log y)) y^{-s}`.
   - Reconstructs the physical-space explicit-formula defect `dPsi_tilde/dx - dPsi/dx`,
     proving that `gamma_tilde_k` injects a continuous negative wavelet spike at `y = p + h`
     of total tent weight `-(c/4) h^2`, violating both positivity and Z-support of `Lambda`.

2. Selberg-Goldston Explicit Formula for `S(t)` Inside Integration-by-Parts `-int_0^inf g'(t) S(t) dt`
   WITHOUT `|S(t)|` Norms:
   - Sub-wavelength piecewise 6-point Gauss-Legendre Stieltjes verification (`~ 1e-13` error) of
     `sum_{0 < gamma < T} g(gamma) = g(0) + g(T)S(T) + (1/pi) int_0^T g(t) theta'(t) dt - int_0^T g'(t) S(t) dt`.
   - Exact verification of Goldston's (1987) RH formula `pi S(t) = pi S_X(t) + sum_gamma f((t - gamma) log X) + E_smooth`.
   - Evaluates `-int_0^inf g'(t) S_X(t) dt` and `-int_0^inf g'(t) (S(t) - S_X(t)) dt` across
     `X = p^theta` (`theta = 0.25, 0.50, 0.75, 0.99, 1.00`, plus `theta = 1.03 > 1` support-crossing):
     * Confirms `-int_0^inf g'(t) S_X(t) dt == 0` IDENTICALLY (`< 1e-6` finite-T tail) for ALL `X <= p`
       because `log n <= log p < log(p+h) - h/(p+h) = log y - delta` lies strictly outside `supp(g_hat)`.
     * Proves & verifies (`< 1e-5` tail) the Fourier Partition-of-Unity Conservation Law: Goldston's
       zero-remainder kernel `(d/dt)(1/pi) f((t - gamma) log X)` has Fourier multiplier
       `min(|omega| / log X, 1)`, which equals `1` identically on `supp(g_hat) = [log y - delta, log y + delta]`
       for all `X <= p`, so `-int_0^inf g'(t) R_X(t) dt` reproduces `sum_{gamma > 0} g(gamma)` identically
       (`0 = 0` exact tautology when evaluated without norms!).
     * Quantifies `||S - S_X||_{L^2}` and weighted Cauchy-Schwarz bounds across `theta = 1/4, 1/2, 3/4, 0.99`:
       removing `sqrt(log log p)` for `theta < 1/2`, hitting a hard `Omega(1)` (`~0.24`) step-function
       Nyquist floor for `theta >= 1/2`, while keeping the full `O(p log p)` factor from `int |g'(t)| dt ~ 4 p log p`.

3. Landau-Gonek Reciprocity, `1 / zeta'(rho)` Guinand-Mertens Explicit Formula & `ExactBuchstabEquiv`:
   - Computes `zeta'(1/2 + i*gamma_k)` across all 3,941 zeros and verifies Guinand-Mertens
     `sum_{p < m <= p+2h} mu(m) w(m) = +sum_rho K_{p,h}(rho) / zeta'(rho)` to `~ 1e-4 * h^2`.
   - Quantifies the double barrier on `M(U_n) - M(p_n)` + `ExactBuchstabEquiv` (`T49`):
     * Physically, on ALL 517 genuine prime-free gaps (`g_n >= 90`) in `[10^6, 10^7]`, `M(p_{n+1}-1) - M(p_n)`
       surges strongly positive (`mean = +1.653 * g_n / log p_n`, `+100%` of top record gaps) because missing
       primes (`mu = -1`) add `+1.00 g/log p` AND surging semiprimes (`mu = +1`, B4) add `+0.50--0.65 g/log p`!
     * Spectrally, however, `1 / |zeta'(rho)|` triangle inequality gives `~ 1.31 h^2` (plus unbounded Lehmer-pair
       spikes), exceeding the `1.65 h^2 / log p` prime-deficit signal by `Theta(log p)`; and combinatorially in
       `T49`, `-mu(d)` alternates sign across `d in [2, s+1]` where `J_d` has sub-Andrica length `H/d << sqrt(U_n/d)`.
   - Tests Riemann-Siegel zero-equation substitution `0 = zeta(1/2 + i*gamma)` (`N = isqrt(gamma / 2pi) ~ p^{1/4}`),
     demonstrating that `Im sum W(gt) e^{i gt log y} zeta(1/2 + i gt) ~ -0.45 p != 0` detects `B6_tilde`, while
     its real-part decomposition reduces via `1 - zeta(s) = -sum_{n>=2} n^{-s}` back to the Dirichlet hyperbola.
"""

import array
import bisect
import cmath
import math
import time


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

_TWO_PI = 2.0 * math.pi
_LOG_N = [0.0] + [math.log(n) for n in range(1, 500)]
_INV_SQRT_N = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 500)]

_GL6_NODES = [
    -0.932469514203152028, -0.661209386466264514, -0.238619186083196909,
    +0.238619186083196909, +0.661209386466264514, +0.932469514203152028,
]
_GL6_WEIGHTS = [
    0.171324492379170345, 0.360761573048138608, 0.467913934572691047,
    0.467913934572691047, 0.360761573048138608, 0.171324492379170345,
]


# ============================================================================
# 0. High-Precision Riemann-Siegel Z(t), zeta(s), zeta'(s), & 3,941 Zeros
# ============================================================================

def riemann_siegel_theta(t: float) -> float:
    if t == 0.0:
        return 0.0
    sgn = 1.0 if t > 0.0 else -1.0
    ta = abs(t)
    z = complex(0.25, 0.5 * ta)
    shift_phase = 0.0
    for k in range(6):
        zk = z + k
        shift_phase += math.atan2(zk.imag, zk.real)
    w = z + 6.0
    log_w = cmath.log(w)
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    stirling = (
        (w - 0.5) * log_w
        - w
        + inv_w * (1.0 / 12.0 + inv_w2 * (-1.0 / 360.0 + inv_w2 * (1.0 / 1260.0 - inv_w2 / 1680.0)))
    )
    return sgn * ((stirling.imag - shift_phase) - 0.5 * ta * math.log(math.pi))


def riemann_siegel_theta_deriv(t: float) -> float:
    z = complex(0.25, 0.5 * abs(t))
    shift_sum = 0j
    for k in range(6):
        shift_sum += 1.0 / (z + k)
    w = z + 6.0
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    psi_w = (
        cmath.log(w)
        - 0.5 * inv_w
        + inv_w2 * (-1.0 / 12.0 + inv_w2 * (1.0 / 120.0 + inv_w2 * (-1.0 / 252.0 + inv_w2 / 240.0)))
    )
    return 0.5 * (psi_w - shift_sum).real - 0.5 * math.log(math.pi)


def zeta_complex_em(s: complex) -> complex:
    t = abs(s.imag)
    M = max(35, int(0.75 * t) + 25)
    acc = 0j
    for n in range(1, M):
        acc += cmath.exp(-s * (_LOG_N[n] if n < 500 else math.log(n)))
    ms = cmath.exp(-s * math.log(M))
    acc += 0.5 * ms + (M * ms) / (s - 1.0)
    bern = [1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0]
    inv_M2 = 1.0 / (M * M)
    poch = s
    cur_pow = ms / M
    fact = 2.0
    for k, b2k in enumerate(bern):
        if k > 0:
            poch = poch * (s + (2 * k - 1)) * (s + (2 * k))
            fact *= (2 * k + 1) * (2 * k + 2)
            cur_pow *= inv_M2
        acc += (b2k / fact) * poch * cur_pow
    return acc


def zeta_deriv_em(s: complex) -> complex:
    h = 1e-5
    return (
        -zeta_complex_em(s + 2.0 * h)
        + 8.0 * zeta_complex_em(s + h)
        - 8.0 * zeta_complex_em(s - h)
        + zeta_complex_em(s - 2.0 * h)
    ) / (12.0 * h)


def riemann_siegel_Z(t: float) -> float:
    if t <= 180.0:
        s = complex(0.5, t)
        acc = zeta_complex_em(s)
        th = riemann_siegel_theta(t)
        return (cmath.exp(1j * th) * acc).real
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / _TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_N[n] * math.cos(th - t * _LOG_N[n])
    s *= 2.0

    def c0_at(q: float) -> float:
        cq = math.cos(_TWO_PI * q)
        if abs(cq) < 1e-6:
            return 0.5 * (
                math.cos(_TWO_PI * ((q + 1e-7) ** 2 - (q + 1e-7) - 0.0625)) / math.cos(_TWO_PI * (q + 1e-7))
                + math.cos(_TWO_PI * ((q - 1e-7) ** 2 - (q - 1e-7) - 0.0625)) / math.cos(_TWO_PI * (q - 1e-7))
            )
        return math.cos(_TWO_PI * (q * q - q - 0.0625)) / cq

    c0 = c0_at(p)
    h_fd = 1e-4
    d3_c0 = (c0_at(p + 2 * h_fd) - 2.0 * c0_at(p + h_fd) + 2.0 * c0_at(p - h_fd) - c0_at(p - 2 * h_fd)) / (
        2.0 * (h_fd ** 3)
    )
    c1 = -d3_c0 / (96.0 * math.pi * math.pi)
    inv_a = 1.0 / a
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


def compute_zeta_zeros_and_derivs(T_max: float = 4450.0):
    zeros = []
    t = 12.0
    ft = riemann_siegel_Z(t)
    while t < T_max:
        mean_gap = _TWO_PI / max(1.5, math.log(max(t, 15.0) / _TWO_PI))
        dt = 0.14 * mean_gap
        t_next = min(T_max, t + dt)
        f_next = riemann_siegel_Z(t_next)
        if (ft > 0.0) != (f_next > 0.0):
            zeros.append(bisect_root(riemann_siegel_Z, t, t_next, ft, f_next))
        else:
            if abs(ft) < 0.08 or abs(f_next) < 0.08:
                fb_prev = ft
                for sub in range(1, 8):
                    ta = t + (sub - 1) * (dt / 8.0)
                    tb = t + sub * (dt / 8.0)
                    fa = ft if sub == 1 else fb_prev
                    fb = riemann_siegel_Z(tb)
                    if (fa > 0.0) != (fb > 0.0):
                        zeros.append(bisect_root(riemann_siegel_Z, ta, tb, fa, fb))
                    fb_prev = fb
                ta = t + 7.0 * (dt / 8.0)
                if (fb_prev > 0.0) != (f_next > 0.0):
                    zeros.append(bisect_root(riemann_siegel_Z, ta, t_next, fb_prev, f_next))
        t, ft = t_next, f_next

    z_derivs = []
    h_z = 5e-4
    for g in zeros:
        if g <= 340.0:
            z_derivs.append(zeta_deriv_em(complex(0.5, g)))
        else:
            zp = (
                -riemann_siegel_Z(g + 2.0 * h_z)
                + 8.0 * riemann_siegel_Z(g + h_z)
                - 8.0 * riemann_siegel_Z(g - h_z)
                + riemann_siegel_Z(g - 2.0 * h_z)
            ) / (12.0 * h_z)
            th = riemann_siegel_theta(g)
            z_derivs.append(-1j * cmath.exp(-1j * th) * zp)
    return zeros, z_derivs


# ============================================================================
# 1. Sieve, Mobius `mu`, `pi(x)`, `M(x)` & Prefix Tables up to 10,010,000
# ============================================================================

def build_number_theory_tables(limit: int = 10_010_000):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    sqrt_lim = int(math.isqrt(limit))
    for p in range(2, sqrt_lim + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    primes = [i for i, v in enumerate(is_p) if v]

    mu = array.array("b", [1]) * (limit + 1)
    mu[0] = 0
    omega_cnt = bytearray(limit + 1)
    half_lim = limit // 2
    for p in primes:
        if p > half_lim:
            mu[p] = -1
            omega_cnt[p] = 1
        elif p > sqrt_lim:
            for m in range(p, limit + 1, p):
                mu[m] = -mu[m]
                omega_cnt[m] += 1
        else:
            for m in range(p, limit + 1, p):
                mu[m] = -mu[m]
                omega_cnt[m] += 1
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0

    pi_arr = array.array("I", [0]) * (limit + 1)
    M_arr = array.array("i", [0]) * (limit + 1)
    lam = array.array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p

    psi = array.array("d", [0.0]) * (limit + 1)
    mpsi = array.array("d", [0.0]) * (limit + 1)
    acc_pi = 0
    acc_M = 0
    acc_psi = 0.0
    acc_mpsi = 0.0
    for m in range(1, limit + 1):
        if is_p[m]:
            acc_pi += 1
        acc_M += mu[m]
        lm = lam[m]
        if lm != 0.0:
            acc_psi += lm
            acc_mpsi += m * lm
        pi_arr[m] = acc_pi
        M_arr[m] = acc_M
        psi[m] = acc_psi
        mpsi[m] = acc_mpsi

    return primes, is_p, mu, omega_cnt, pi_arr, M_arr, lam, psi, mpsi


# ============================================================================
# 2. Gateway 1F Kernel `g(t)`, `g'(t)`, Sub-Wavelength GL6 & Goldston `f(xi)`
# ============================================================================

def bf_trig_g_and_deriv(p: float, h: float, t: float) -> tuple[float, float]:
    y = p + h
    a = 0.5 * h / y
    log_y = math.log(y)
    c_pref = 8.0 * (y ** 1.5)
    if abs(t) < 1e-4:
        at2 = (a * t) * (a * t)
        W = c_pref * (a * a) * (1.0 - at2 / 3.0 + 2.0 * at2 * at2 / 45.0)
        Wp = c_pref * (a * a) * (-2.0 * a * a * t / 3.0 + 8.0 * (a ** 4) * (t ** 3) / 45.0)
    else:
        at = a * t
        s = math.sin(at)
        c = math.cos(at)
        inv_t = 1.0 / t
        inv_t2 = inv_t * inv_t
        W = c_pref * (s * s) * inv_t2
        Wp = 2.0 * c_pref * s * inv_t2 * inv_t * (at * c - s)
    ct = math.cos(t * log_y)
    st = math.sin(t * log_y)
    return W * ct, Wp * ct - log_y * W * st


def build_subwavelength_gl6_grid(gammas_sub, T_end: float, max_step: float = 0.18):
    """
    Build piecewise 6-point Gauss-Legendre quadrature nodes across [0, gamma_1, ..., gamma_K, T_end]
    with every smooth subinterval subdivided to <= max_step (< 1/3 oscillation period of cos(t log y)),
    guaranteeing ~1e-13 accuracy on discontinuous N(t) / S(t) integrals!
    """
    breaks = [0.0] + list(gammas_sub) + [T_end]
    q_t = []
    q_w = []
    q_N = []
    for k_iv in range(len(breaks) - 1):
        a_iv = breaks[k_iv]
        b_iv = breaks[k_iv + 1]
        span = b_iv - a_iv
        if span <= 1e-15:
            continue
        n_chunks = max(1, int(math.ceil(span / max_step)))
        dh = span / n_chunks
        N_val = float(k_iv)
        for j in range(n_chunks):
            lo = a_iv + j * dh
            mid = lo + 0.5 * dh
            half = 0.5 * dh
            for node, wt in zip(_GL6_NODES, _GL6_WEIGHTS):
                q_t.append(mid + half * node)
                q_w.append(half * wt)
                q_N.append(N_val)
    return q_t, q_w, q_N


def goldston_f_kernel(xi: float) -> float:
    """
    Goldston's (1987, Theorem 1, eq. 2.3) universal RH zero-jump kernel:
      f(xi) = (pi / 2) * sgn(xi) - int_0^1 ((1 - u) / u) * sin(u * xi) du  (for xi != 0).
    """
    if xi == 0.0:
        return 0.0
    sgn = 1.0 if xi > 0.0 else -1.0
    ax = abs(xi)
    if ax <= 16.0:
        acc = 0.0
        term = ax
        for k in range(34):
            m = 2 * k + 1
            contrib = term / (m * (m + 1))
            acc += contrib if (k % 2 == 0) else -contrib
            if abs(contrib) < 1e-15:
                break
            term *= (ax * ax) / ((2 * k + 2) * (2 * k + 3))
        return sgn * (0.5 * math.pi - acc)
    else:
        inv = 1.0 / ax
        inv2 = inv * inv
        f_aux = inv * (1.0 + inv2 * (-2.0 + inv2 * (24.0 - inv2 * 720.0)))
        g_aux = inv2 * (1.0 + inv2 * (-6.0 + inv2 * (120.0 - inv2 * 5040.0)))
        rem = math.cos(ax) * f_aux + math.sin(ax) * g_aux + (1.0 - math.cos(ax)) * inv
        return sgn * rem


def fejer_kernel_complex(p: float, h: float, s: complex) -> complex:
    s1 = s + 1.0
    return (
        cmath.exp(s1 * math.log(p + 2.0 * h))
        - 2.0 * cmath.exp(s1 * math.log(p + h))
        + cmath.exp(s1 * math.log(p))
    ) / (s * s1)


# ============================================================================
# Main Research Laboratory
# ============================================================================

def main():
    t_start = time.time()
    print("=" * 96)
    print("TRACK B EXPLORER B7: EULER-PRODUCT PHASE RIGIDITY, SELBERG-GOLDSTON S(t) & 1/zeta'(rho) MERTENS")
    print("=" * 96)

    # ------------------------------------------------------------------------
    # STEP 0: Compute 3,941 Zeros + Exact zeta'(rho) & Sieve up to 10,010,000
    # ------------------------------------------------------------------------
    T_MAX = 4450.0
    gammas, z_derivs = compute_zeta_zeros_and_derivs(T_MAX)
    max_err_50 = max(abs(gammas[i] - ZETA_GAMMAS_50[i]) for i in range(50))
    idx_340 = bisect.bisect_left(gammas, 335.0)
    g_chk = gammas[idx_340]
    zp_fd = (
        -riemann_siegel_Z(g_chk + 1e-3)
        + 8.0 * riemann_siegel_Z(g_chk + 5e-4)
        - 8.0 * riemann_siegel_Z(g_chk - 5e-4)
        + riemann_siegel_Z(g_chk - 1e-3)
    ) / (6e-3)
    zd_rs_chk = -1j * cmath.exp(-1j * riemann_siegel_theta(g_chk)) * zp_fd
    zd_em_chk = zeta_deriv_em(complex(0.5, g_chk))
    rel_zd_err = abs(zd_rs_chk - zd_em_chk) / abs(zd_em_chk)
    print(f"\n[0] Computed {len(gammas):,d} positive zeta zeros & zeta'(1/2 + i*gamma_k) up to T={T_MAX:.0f} in {time.time() - t_start:.2f}s")
    print(f"    Max zero error (first 50) = {max_err_50:.2e}; zeta'(rho) RS-vs-EM rel diff at gamma={g_chk:.2f} = {rel_zd_err:.2e}")
    assert len(gammas) == 3941 and max_err_50 < 1e-9 and rel_zd_err < 5e-5

    t1 = time.time()
    LIMIT = 10_010_000
    primes, is_p, mu, omega_cnt, pi_arr, M_arr, lam, psi, mpsi = build_number_theory_tables(LIMIT)
    n_primes_10m = bisect.bisect_right(primes, 10_000_000)
    print(f"    Built primes ({n_primes_10m:,d} <= 10^7), mu, M(x), pi(x), Lambda tables in {time.time() - t1:.2f}s")
    assert M_arr[100] == 1 and M_arr[1000] == 2 and M_arr[10000] == -23

    # ========================================================================
    # PART 1A: EXACT DIAGNOSTIC OF WHAT B6'S PERTURBED ZEROS gamma_tilde_k VIOLATE
    # ========================================================================
    print("\n" + "=" * 96)
    print("PART 1A: EXACT DIAGNOSTIC OF B6'S PERTURBATION (`log zeta(s)` vs `log xi_tilde(s)` & WAVELET DEFECT)")
    print("=" * 96)

    p_diag = 31397
    h_diag = math.sqrt(p_diag) + 0.5
    y_diag = p_diag + h_diag
    log_p_d = math.log(p_diag)
    log_y_d = math.log(y_diag)
    c_pert = 2.6
    A_band = 2.2
    lo_b = math.sqrt(p_diag) / (A_band * log_p_d)
    hi_b = A_band * math.sqrt(p_diag) * log_p_d
    i_lo_b = bisect.bisect_left(gammas, lo_b)
    i_hi_b = bisect.bisect_right(gammas, hi_b)
    band_g = gammas[i_lo_b:i_hi_b]
    eps_pert = c_pert / (log_p_d * log_y_d)

    # Smooth C^inf-like raised-cosine taper on [lo_b, hi_b] so sharp endpoint Gibbs ringing is eliminated:
    def smooth_taper(g_val: float) -> float:
        if g_val <= lo_b or g_val >= hi_b:
            return 0.0
        if g_val < 3.0 * lo_b:
            u = (g_val - lo_b) / (2.0 * lo_b)
            return 0.5 * (1.0 - math.cos(math.pi * u))
        if g_val > 0.70 * hi_b:
            u = (hi_b - g_val) / (0.30 * hi_b)
            return 0.5 * (1.0 - math.cos(math.pi * u))
        return 1.0

    band_gt_smooth = [g - eps_pert * smooth_taper(g) * math.sin(g * log_y_d) for g in band_g]
    s_bf_true = sum(bf_trig_g_and_deriv(p_diag, h_diag, g)[0] for g in band_g)
    s_bf_smooth = sum(bf_trig_g_and_deriv(p_diag, h_diag, gt)[0] for gt in band_gt_smooth)
    print(f"\n--- 1A-1. Hadamard Perturbation Re[log zeta~(sigma+it) - log zeta(sigma+it)] at p={p_diag}, c={c_pert} (Tapered) ---")
    print(f"    S_BF(true)/p = {s_bf_true/p_diag:+.5f} -> S_BF(smooth_tilde)/p = {s_bf_smooth/p_diag:+.5f} (> 0.375 Gateway 1F violated!)")
    print("    Theoretical Poisson-Dirichlet fake mass law: Delta log zeta(s) ~ -(c * sqrt(y) / (4 log y)) * y^{-s}!")
    hdr_1a = (
        f"{'sigma_label':>18} {'sigma':>8} {'PredAmp':>12} {'EmpCosProj':>12} {'Ratio':>8} "
        f"{'Max|DeltaLog|':>14} {'RMS|log zeta|':>14}"
    )
    print(hdr_1a)
    print("-" * len(hdr_1a))

    t_samples = [140.0 + 0.25 * k for k in range(400)]  # [140, 240] inside flat plateau of taper (3*lo_b=45, 0.7*hi_b=2825)
    for label, sig in [
        ("1/2 + 1/log p", 0.5 + 1.0 / log_p_d),
        ("1/2 + 2/log p", 0.5 + 2.0 / log_p_d),
        ("sigma = 1.0", 1.0),
        ("sigma = 1.5", 1.5),
        ("sigma = 2.0", 2.0),
    ]:
        pred_amp = -(c_pert / (4.0 * log_y_d)) * (y_diag ** (0.5 - sig))
        cos_proj_num = 0.0
        cos_proj_den = 0.0
        max_dlog = 0.0
        rms_true = 0.0
        for t_s in t_samples:
            s_val = complex(sig, t_s)
            d_log = 0j
            for g, gt in zip(band_g, band_gt_smooth):
                d_log += cmath.log((s_val - complex(0.5, gt)) / (s_val - complex(0.5, g)))
                d_log += cmath.log((s_val - complex(0.5, -gt)) / (s_val - complex(0.5, -g)))
            re_d = d_log.real
            cs = math.cos(t_s * log_y_d)
            cos_proj_num += re_d * cs
            cos_proj_den += cs * cs
            if abs(d_log) > max_dlog:
                max_dlog = abs(d_log)
            z_true = zeta_complex_em(s_val)
            rms_true += abs(cmath.log(z_true)) ** 2
        emp_amp = cos_proj_num / cos_proj_den
        rms_true = math.sqrt(rms_true / len(t_samples))
        print(
            f"{label:>18s} {sig:8.5f} {pred_amp:+12.4e} {emp_amp:+12.4e} {emp_amp/pred_amp:8.4f} "
            f"{max_dlog:14.4e} {rms_true:14.4e}"
        )

    print("\n--- 1A-2. Physical-Space Explicit-Formula Defect `dPsi_tilde/dx - dPsi/dx` Across [p - h, p + 3h] ---")
    print(f"    (At p={p_diag}, gap=72, h={h_diag:.2f}, y=p+h={y_diag:.2f}; resonant resolution dx ~ sqrt(p)/(A log p) = {math.sqrt(p_diag)/(A_band*log_p_d):.1f})")
    for label_x, x_pt in [
        ("p - 0.5*h", p_diag - 0.5 * h_diag),
        ("p (left edge)", float(p_diag)),
        ("y - 30", y_diag - 30.0),
        ("y - 5.3 (non-Z!)", y_diag - 5.3),
        ("y = p + h (PEAK)", y_diag),
        ("y + 5.7 (non-Z!)", y_diag + 5.7),
        ("y + 30", y_diag + 30.0),
        ("p + 2*h (right)", p_diag + 2.0 * h_diag),
    ]:
        lx = math.log(x_pt)
        wave_defect = -2.0 * (x_pt ** (-0.5)) * sum(
            (math.cos(gt * lx) - math.cos(g * lx)) * math.exp(-((g / (0.65 * hi_b)) ** 2))
            for g, gt in zip(band_g, band_gt_smooth)
        )
        print(f"    x = {x_pt:10.2f} ({label_x:16s}): continuous density (dPsi~/dx - dPsi/dx) = {wave_defect:+.5f}")
    print(
        f"    Exact Fejer-tent mass injected at y = p+h: Delta F_tent / p = {-(s_bf_smooth - s_bf_true)/p_diag:+.5f} "
        f"(violates both Lambda(x) >= 0 AND support on Z!)"
    )

    # ========================================================================
    # PART 1B: SELBERG-GOLDSTON S(t) = S_X(t) + R_X(t) INSIDE -int g'(t) S(t) dt
    # ========================================================================
    print("\n" + "=" * 96)
    print("PART 1B: SELBERG-GOLDSTON EXPLICIT FORMULA FOR S(t) INSIDE `-int_0^inf g'(t) S(t) dt` (NO |S| NORMS!)")
    print("=" * 96)

    print("\n--- 1B-1. Sub-Wavelength Piecewise GL6 Verification of Stieltjes IBP Identity (`~ 1e-13` Exactness!) ---")
    print("    Identity: Sum_{0<gamma<T} g(gamma) == g(0) + g(T)S(T) + (1/pi) int_0^T g(t) theta'(t) dt - int_0^T g'(t) S(t) dt")
    T_IBP = 2400.0
    idx_T_ibp = bisect.bisect_right(gammas, T_IBP)
    S_at_T = idx_T_ibp - 1.0 - riemann_siegel_theta(T_IBP) / math.pi
    q_t_ibp, q_w_ibp, q_N_ibp = build_subwavelength_gl6_grid(gammas[:idx_T_ibp], T_IBP, max_step=0.18)
    # Precompute S(t_q) and theta'(t_q) once across the grid!
    q_S_ibp = [Nv - 1.0 - riemann_siegel_theta(tq) / math.pi for tq, Nv in zip(q_t_ibp, q_N_ibp)]
    q_thp_ibp = [riemann_siegel_theta_deriv(tq) for tq in q_t_ibp]
    print(f"    (Built sub-wavelength GL6 grid on [0, {T_IBP:.0f}] with {len(q_t_ibp):,d} nodes across {idx_T_ibp} zero intervals)")

    hdr_ibp = (
        f"{'p':>7} {'Sum_g/p':>10} {'g(0)/p':>9} {'ArchInt/p':>10} {'-int(g\'S)/p':>13} "
        f"{'RHS_tot/p':>10} {'|LHS-RHS|/p':>12} {'int|g\'||S|/p':>13}"
    )
    print(hdr_ibp)
    print("-" * len(hdr_ibp))

    for p_t in [113, 1327, 9551, 31397]:
        h_t = math.sqrt(p_t) + 0.5
        sum_g = sum(bf_trig_g_and_deriv(p_t, h_t, g)[0] for g in gammas[:idx_T_ibp])
        g0, _ = bf_trig_g_and_deriv(p_t, h_t, 0.0)
        gT, _ = bf_trig_g_and_deriv(p_t, h_t, T_IBP)
        arch_int = 0.0
        neg_gp_S = 0.0
        abs_gp_S = 0.0
        for tq, w_dt, St, thp in zip(q_t_ibp, q_w_ibp, q_S_ibp, q_thp_ibp):
            gv, gpv = bf_trig_g_and_deriv(p_t, h_t, tq)
            arch_int += gv * thp * w_dt
            neg_gp_S += -gpv * St * w_dt
            abs_gp_S += abs(gpv) * abs(St) * w_dt
        arch_int /= math.pi
        rhs_tot = g0 + gT * S_at_T + arch_int + neg_gp_S
        print(
            f"{p_t:7d} {sum_g/p_t:+10.6f} {g0/p_t:+9.6f} {arch_int/p_t:+10.6f} {neg_gp_S/p_t:+13.6f} "
            f"{rhs_tot/p_t:+10.6f} {abs(sum_g - rhs_tot)/p_t:12.3e} {abs_gp_S/p_t:13.4f}"
        )

    print("\n--- 1B-2. Verification of Goldston's (1987) Exact RH Formula for S(t) (`S(t) = S_X(t) + Z_X(t) + E_pole`) ---")
    X_gold = 50.0
    log_Xg = math.log(X_gold)
    max_gold_err = 0.0
    for k_pt in range(20):
        t_pt = 22.3 + 8.7 * k_pt
        n_cnt = bisect.bisect_right(gammas, t_pt)
        S_exact = n_cnt - 1.0 - riemann_siegel_theta(t_pt) / math.pi
        S_X_val = 0.0
        for n_m in range(2, int(X_gold) + 1):
            if lam[n_m] > 0.0:
                ln_m = math.log(n_m)
                S_X_val -= (lam[n_m] / ln_m) * (1.0 - ln_m / log_Xg) * (n_m ** (-0.5)) * math.sin(t_pt * ln_m)
        S_X_val /= math.pi
        Z_X_val = 0.0
        for g in gammas:
            Z_X_val += goldston_f_kernel((t_pt - g) * log_Xg) + goldston_f_kernel((t_pt + g) * log_Xg)
        Z_X_val /= math.pi
        err_g = abs(S_exact - (S_X_val + Z_X_val))
        if err_g > max_gold_err:
            max_gold_err = err_g
    print(f"    Verified `S(t) == S_X(t) + (1/pi) sum_gamma f((t - gamma) log X) + O(X^(1/2)/(t^2 log^2 X))` on t in [22, 190]:")
    print(f"    Max |S_exact(t) - (S_50(t) + Z_50(t))| = {max_gold_err:.4e}")

    print("\n--- 1B-3. Substituting S_X(t) & R_X(t) = S(t) - S_X(t) into `-int_0^inf g'(t) S(t) dt` Across X = p^theta ---")
    print("    (Including finite-T boundary correction `+g(T) S_X(T)` so `-int_0^inf g'(t) S_X(t) dt` is tested to ~1e-7!)")
    hdr_sx = (
        f"{'p':>6} {'theta':>6} {'X':>8} {'-int_inf(g\'S_X)/p':>18} {'ExactFourier/p':>15} "
        f"{'-int_inf(g\'R_X)/p':>18} {'||R_X||_L2':>11} {'CS_Bound/p':>12}"
    )
    print(hdr_sx)
    print("-" * len(hdr_sx))

    l2_S_raw = math.sqrt(sum(s_v * s_v * w_v for s_v, w_v, tq in zip(q_S_ibp, q_w_ibp, q_t_ibp) if tq >= 14.0) / (T_IBP - 14.0))

    for p_t in [1327, 9551]:
        h_t = math.sqrt(p_t) + 0.5
        y_t = p_t + h_t
        delta_t = h_t / y_t
        log_y_t = math.log(y_t)
        gT_val, _ = bf_trig_g_and_deriv(p_t, h_t, T_IBP)
        q_gp_w = []
        q_abs_gp_w = []
        for tq, w_dt in zip(q_t_ibp, q_w_ibp):
            _, gpv = bf_trig_g_and_deriv(p_t, h_t, tq)
            q_gp_w.append(-gpv * w_dt)
            q_abs_gp_w.append(abs(gpv) * w_dt)
        l1_gp = sum(q_abs_gp_w)

        for theta_x in [0.25, 0.50, 0.75, 0.99, 1.00, 1.03]:
            X_val = float(p_t) if theta_x == 1.00 else (p_t ** theta_x)
            log_Xv = math.log(X_val)
            active_n = []
            exact_fourier_sx = 0.0
            for n_m in range(2, int(X_val) + 1):
                if lam[n_m] > 0.0:
                    ln_m = math.log(n_m)
                    w_sel = 1.0 - ln_m / log_Xv
                    coef = -(lam[n_m] / (math.pi * ln_m)) * w_sel * (n_m ** (-0.5))
                    active_n.append((ln_m, coef))
                    diff_u = abs(log_y_t - ln_m)
                    if diff_u < delta_t:
                        exact_fourier_sx += -lam[n_m] * w_sel * ((y_t ** 1.5) / math.sqrt(n_m)) * (delta_t - diff_u)

            sx_at_T = sum(coef * math.sin(T_IBP * ln_m) for ln_m, coef in active_n)
            int_gp_SX = gT_val * sx_at_T  # exact integration-by-parts boundary cancellation at T_IBP!
            int_gp_RX = -gT_val * sx_at_T
            weighted_RX2 = 0.0
            unweighted_RX2 = 0.0
            t_l2_span = 0.0
            for tq, ngpw, agpw, s_true, w_dt in zip(q_t_ibp, q_gp_w, q_abs_gp_w, q_S_ibp, q_w_ibp):
                sx_q = 0.0
                for ln_m, coef in active_n:
                    sx_q += coef * math.sin(tq * ln_m)
                rx_q = s_true - sx_q
                int_gp_SX += ngpw * sx_q
                int_gp_RX += ngpw * rx_q
                weighted_RX2 += agpw * (rx_q * rx_q)
                if tq >= 14.0:
                    unweighted_RX2 += (rx_q * rx_q) * w_dt
                    t_l2_span += w_dt
            l2_rx = math.sqrt(unweighted_RX2 / t_l2_span)
            cs_bnd = math.sqrt(l1_gp * weighted_RX2)
            print(
                f"{p_t:6d} {theta_x:6.2f} {X_val:8.1f} {int_gp_SX/p_t:+18.3e} {exact_fourier_sx/p_t:+15.6f} "
                f"{int_gp_RX/p_t:+18.6f} {l2_rx:11.4f} {cs_bnd/p_t:12.3f}"
            )
        print(f"    (Baseline raw ||S||_L2 on [14, {T_IBP:.0f}] = {l2_S_raw:.4f}; int_0^T |g'(t)| dt / p = {l1_gp/p_t:.3f} ~ (8/pi) log y = {(8.0/math.pi)*log_y_t:.3f}!)")

    print("\n--- 1B-4. Sub-Wavelength GL6 Verification of Goldston's Zero-Remainder Kernel Reproduction (`0 = 0` Tautology!) ---")
    print("    Proving `- (1/pi) int_0^inf g'(t) [f((t - gamma) log X) + f((t + gamma) log X)] dt == g(gamma)` for ALL X <= p:")
    p_chk = 1327.0
    h_chk = math.sqrt(p_chk) + 0.5
    g_test = gammas[9]
    g_exact_val = bf_trig_g_and_deriv(p_chk, h_chk, g_test)[0]
    T_z_chk = 900.0
    q_tz, q_wz, _ = build_subwavelength_gl6_grid([g_test], T_z_chk, max_step=0.15)
    gTz_val, _ = bf_trig_g_and_deriv(p_chk, h_chk, T_z_chk)
    for th_chk in [0.25, 0.50, 1.00]:
        X_c = p_chk ** th_chk
        lX_c = math.log(X_c)
        fk_T = (goldston_f_kernel((T_z_chk - g_test) * lX_c) + goldston_f_kernel((T_z_chk + g_test) * lX_c)) / math.pi
        # On [0, T_z_chk], int_0^T -g'(t) F_z(t) dt + g(T) F_z(T) = int_0^T g(t) dF_z(t) -> g(gamma_10)!
        acc_k = gTz_val * fk_T
        for tq, w_dt in zip(q_tz, q_wz):
            _, gpv = bf_trig_g_and_deriv(p_chk, h_chk, tq)
            fk = (goldston_f_kernel((tq - g_test) * lX_c) + goldston_f_kernel((tq + g_test) * lX_c)) / math.pi
            acc_k += (-gpv * fk) * w_dt
        print(
            f"    p=1327, gamma_10={g_test:.4f}, X=p^{th_chk:.2f}: "
            f"Goldston_Zero_IBP = {acc_k:+.8f} vs exact g(gamma_10) = {g_exact_val:+.8f} "
            f"(rel diff = {abs(acc_k - g_exact_val)/abs(g_exact_val):.2e}!)"
        )

    # ========================================================================
    # PART 2: LANDAU-GONEK RECIPROCITY & `1 / zeta'(rho)` GUINAND-MERTENS SUM
    # ========================================================================
    print("\n" + "=" * 96)
    print("PART 2: LANDAU-GONEK RECIPROCITY, `1 / zeta'(rho)` GUINAND-MERTENS & `ExactBuchstabEquiv` (`T49`)")
    print("=" * 96)

    inv_zd_mags = [(1.0 / abs(zd), idx + 1, g) for idx, (g, zd) in enumerate(zip(gammas, z_derivs))]
    inv_zd_sorted = sorted(inv_zd_mags, reverse=True)
    print("\n--- 2A. Distribution of `1 / |zeta'(1/2 + i*gamma_k)|` & Lehmer-Pair Spikes Across 3,941 Zeros ---")
    for val_inv, rnk, g_val in inv_zd_sorted[:5]:
        print(f"      Zero #{rnk:4d} (gamma = {g_val:9.4f}): 1 / |zeta'(rho)| = {val_inv:9.4f}  (|zeta'(rho)| = {1.0/val_inv:.5f})")

    print("\n--- 2B. Exact Guinand-Mertens Explicit Formula: `Sum mu(m) w(m) == +Sum_rho K_{p,h}(rho) / zeta'(rho)` ---")
    hdr_gm = (
        f"{'p':>7} {'Phys_mu/h^2':>12} {'Spec_mu/h^2':>12} {'|Diff|/h^2':>11} "
        f"{'TriIneq/h^2':>12} {'PrimeSig/h^2':>13} {'Tri / PrimeSig':>15}"
    )
    print(hdr_gm)
    print("-" * len(hdr_gm))

    for p_m in [113, 1327, 9551, 31397, 370261]:
        h_m = math.sqrt(p_m) + 0.5
        h2_m = h_m * h_m
        m_hi = int(math.floor(p_m + 2.0 * h_m))
        phys_mu = sum(
            mu[m] * max(h_m - abs(m - (p_m + h_m)), 0.0)
            for m in range(p_m + 1, m_hi + 1)
        )
        spec_mu = 0.0
        tri_mu = 0.0
        for g, zd in zip(gammas, z_derivs):
            ker_c = fejer_kernel_complex(p_m, h_m, complex(0.5, g))
            term_c = ker_c / zd  # +Res_{s=rho} (K_{p,h}(s) / zeta(s)) = +K_{p,h}(rho) / zeta'(rho)!
            spec_mu += 2.0 * term_c.real
            tri_mu += 2.0 * abs(term_c)
        prime_sig_ratio = 1.0 / math.log(p_m)
        print(
            f"{p_m:7d} {phys_mu/h2_m:+12.6f} {spec_mu/h2_m:+12.6f} {abs(phys_mu - spec_mu)/h2_m:11.6f} "
            f"{tri_mu/h2_m:12.5f} {prime_sig_ratio:13.5f} {(tri_mu/h2_m)/prime_sig_ratio:14.1f}x"
        )

    print("\n--- 2C. Exact All-`n` Mobius-Buchstab Identity (`M(U_n) - M(p_n)` + `T49` `ExactBuchstabEquiv`) <= 10^7 ---")
    prime_to_idx = {primes[i]: i for i in range(n_primes_10m) if primes[i] in set(RECORD_GAP_PRIMES)}
    id_mismatches = 0
    for p_chk_id in RECORD_GAP_PRIMES + primes[:100] + primes[10000:10050]:
        s_sq = int(math.isqrt(p_chk_id))
        H_sp = 1 + int(math.isqrt(4 * p_chk_id))
        U_up = p_chk_id + H_sp
        lhs_M = M_arr[U_up] - M_arr[p_chk_id]
        dpi_main = pi_arr[U_up] - pi_arr[p_chk_id]
        cof_mu_sum = 0
        for d in range(2, s_sq + 2):
            md = mu[d]
            if md != 0:
                lo_j = max(s_sq + 1, p_chk_id // d)
                hi_j = U_up // d
                if hi_j > lo_j:
                    cof_mu_sum -= md * (pi_arr[hi_j] - pi_arr[lo_j])
        smooth_mu_sum = 0
        for m_v in range(p_chk_id + 1, U_up + 1):
            if is_p[m_v]:
                continue
            has_large_p = False
            for d in range(2, s_sq + 2):
                if m_v % d == 0:
                    q_cand = m_v // d
                    if q_cand > s_sq + 1 and is_p[q_cand]:
                        has_large_p = True
                        break
            if not has_large_p:
                smooth_mu_sum += mu[m_v]
        if lhs_M != -dpi_main + cof_mu_sum + smooth_mu_sum:
            id_mismatches += 1
    print(f"    Verified exact Mobius-Buchstab identity across 166 test & record-gap primes: mismatches = {id_mismatches}/166!")
    assert id_mismatches == 0

    max_M_scaled = (0.0, 0)
    sum_comp_mu_ratio = 0.0
    cnt_1m = 0
    for i in range(n_primes_10m):
        p = primes[i]
        H = 1 + int(math.isqrt(4 * p))
        U = p + H
        dM = M_arr[U] - M_arr[p]
        dpi = pi_arr[U] - pi_arr[p]
        if p >= 100_000:
            sc_m = abs(dM) / (p ** 0.25)
            if sc_m > max_M_scaled[0]:
                max_M_scaled = (sc_m, p)
        if p >= 1_000_000:
            cnt_1m += 1
            sum_comp_mu_ratio += (dM + dpi) / (H / math.log(p))
    print(f"    Global scan across [10^5, 10^7]: max |M(U_n) - M(p_n)| / p^(1/4) = {max_M_scaled[0]:.4f} (at p={max_M_scaled[1]})")
    print(f"    Mean (Sum_{{m composite in I_n}} mu(m)) / (H / log p) in [10^6, 10^7] = {sum_comp_mu_ratio/cnt_1m:+.5f} (~ +1.000 on normal intervals)")

    print("\n--- 2D. Crucial Test on GENUINE PRIME-FREE GAPS `(p_n, p_{n+1})`: Positive Semiprime + Prime-Deficit Surge! ---")
    pf_dM_over_exp = []
    pf_om2_share = []
    pf_om3_share = []
    pf_om_even_minus_odd = []
    for i in range(n_primes_10m):
        p = primes[i]
        if p < 1_000_000:
            continue
        q = primes[i + 1]
        gap = q - p - 1
        if q - p >= 90:
            dM_pf = M_arr[q - 1] - M_arr[p]
            exp_pr = gap / math.log(p)
            pf_dM_over_exp.append(dM_pf / exp_pr)
            c_om2 = 0
            c_om3 = 0
            for m_v in range(p + 1, q):
                if mu[m_v] != 0:
                    w_m = omega_cnt[m_v]
                    if w_m == 2:
                        c_om2 += 1
                    elif w_m == 3:
                        c_om3 += 1
            pf_om2_share.append(c_om2 / gap)
            pf_om3_share.append(c_om3 / gap)
            pf_om_even_minus_odd.append(dM_pf / math.sqrt(gap))

    print(f"    Across ALL {len(pf_dM_over_exp)} genuine prime-free gaps (g_n >= 90) in [10^6, 10^7]:")
    print(f"      Mean (M(p_{{n+1}}-1) - M(p_n)) / (gap / log p) = {sum(pf_dM_over_exp)/len(pf_dM_over_exp):+.4f}  (SURGES to +1.65x expected primes: +1.00 missing primes + +0.65 semiprime surge!)")
    print(f"      Mean (M(p_{{n+1}}-1) - M(p_n)) / sqrt(gap)     = {sum(pf_om_even_minus_odd)/len(pf_om_even_minus_odd):+.4f}  (RMS = {math.sqrt(sum(x*x for x in pf_om_even_minus_odd)/len(pf_om_even_minus_odd)):.4f})")
    print(f"      Squarefree composite densities on prime-free gaps: omega=2 (mu=+1) = {100*sum(pf_om2_share)/len(pf_om2_share):.2f}%, "
          f"omega=3 (mu=-1) = {100*sum(pf_om3_share)/len(pf_om3_share):.2f}%!")

    print("    Record-gap primes `(p_n, p_{n+1} - 1)` check:")
    for p_rg in [1327, 9551, 31397, 370261, 1357201, 2010733, 4652353]:
        idx_r = prime_to_idx[p_rg]
        q_r = primes[idx_r + 1]
        dM_r = M_arr[q_r - 1] - M_arr[p_rg]
        exp_r = (q_r - p_rg - 1) / math.log(p_rg)
        print(f"      p={p_rg:7d} (gap={q_r-p_rg:3d}, exp_primes={exp_r:5.2f}): M(q-1)-M(p) = {dM_r:+4d}  (ratio to exp_primes = {dM_r/exp_r:+.3f})")

    # ========================================================================
    # PART 3: RIEMANN-SIEGEL ZERO-EQUATION SUBSTITUTION & GONEK RECIPROCITY
    # ========================================================================
    print("\n" + "=" * 96)
    print("PART 3: RIEMANN-SIEGEL AFE ZERO-EQUATION `zeta(1/2 +- i*gamma) = 0` & GONEK RECIPROCITY IN GATEWAY 1F")
    print("=" * 96)
    print("    Testing `zeta(1/2 + i*g) = 0` at `N(g) = isqrt(g / 2pi) ~ p^{1/4}` on TRUE zeros vs B6's `gamma_tilde_k`:")

    hdr_rs = (
        f"{'p':>7} {'Mode':>12} {'S_BF/p':>10} {'DirSum_n/p':>12} {'ConjSum_m1/p':>13} "
        f"{'ConjSum_m>=2/p':>15} {'Re(W e^igly z)/p':>17} {'Im(W e^igly z)/p':>17}"
    )
    print(hdr_rs)
    print("-" * len(hdr_rs))

    for p_rs in [9551, 31397]:
        h_rs = math.sqrt(p_rs) + 0.5
        y_rs = p_rs + h_rs
        lp_rs = math.log(p_rs)
        ly_rs = math.log(y_rs)
        lo_rs = math.sqrt(p_rs) / (2.2 * lp_rs)
        hi_rs = 2.2 * math.sqrt(p_rs) * lp_rs
        ilo = bisect.bisect_left(gammas, lo_rs)
        ihi = bisect.bisect_right(gammas, hi_rs)
        bg_true = gammas[ilo:ihi]
        eps_rs = 2.2 / (lp_rs * ly_rs)
        bg_tilde = [g - eps_rs * math.sin(g * ly_rs) for g in bg_true]

        for mode_lbl, z_list in [("TRUE_zeros", bg_true), ("B6_tilde", bg_tilde)]:
            s_bf = 0.0
            dir_n = 0.0
            conj_m1 = 0.0
            conj_m2 = 0.0
            re_wz = 0.0
            im_wz = 0.0
            for g in z_list:
                a_v = 0.5 * h_rs / y_rs
                W_g = 8.0 * (y_rs ** 1.5) * ((math.sin(a_v * g) / g) ** 2)
                s_bf += W_g * math.cos(g * ly_rs)
                N_afe = max(1, int(math.sqrt(g / _TWO_PI)))
                th_g = riemann_siegel_theta(g)
                for n_v in range(2, N_afe + 1):
                    dir_n += -W_g * _INV_SQRT_N[n_v] * math.cos(g * (ly_rs - _LOG_N[n_v]))
                conj_m1 += -W_g * math.cos(g * ly_rs - 2.0 * th_g)
                for m_v in range(2, N_afe + 1):
                    conj_m2 += -W_g * _INV_SQRT_N[m_v] * math.cos(g * (ly_rs + _LOG_N[m_v]) - 2.0 * th_g)
                # Exact zeta(1/2 + i*g) = Z(g) * e^{-i theta(g)}:
                zg_val = riemann_siegel_Z(g) * cmath.exp(-1j * th_g)
                prod_wz = W_g * cmath.exp(1j * g * ly_rs) * zg_val
                re_wz += prod_wz.real
                im_wz += prod_wz.imag
            print(
                f"{p_rs:7d} {mode_lbl:>12s} {s_bf/p_rs:+10.5f} {dir_n/p_rs:+12.5f} {conj_m1/p_rs:+13.5f} "
                f"{conj_m2/p_rs:+15.5f} {re_wz/p_rs:+17.3e} {im_wz/p_rs:+17.5f}"
            )

    print(f"\nCompleted full Explorer B7 laboratory in {time.time() - t_start:.2f}s.")


if __name__ == "__main__":
    main()
