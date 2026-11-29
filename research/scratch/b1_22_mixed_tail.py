"""A bounded positive-tail test for two disjoint flanks, including a planted rough block."""
from fractions import Fraction
from math import factorial, isqrt

import numpy as np
from sympy import factorint

from b1_12_window_checks import SCALE, log_floor
from b1_17_switching_gate import prime_mask
from b1_19_credit_gate import pair_credits
from b1_20_residual_comparison_gate import factor_orders


def sieve_constants():
    """One-sided certificates for the linear-sieve integral and Euler's constant."""
    def lower(n):
        return Fraction(log_floor(n), SCALE)

    tol = Fraction(1, SCALE)
    n = 2000
    harmonic = sum(Fraction(1, k) for k in range(1, n+1))
    g_lo = harmonic-lower(n+1)-tol
    g_hi = harmonic-lower(2*n+1)+lower(2)+tol
    assert 0 < g_lo < g_hi < 1
    e_lo = sum((-g_hi)**k/factorial(k) for k in range(12))
    e_hi = sum((-g_lo)**k/factorial(k) for k in range(13))
    mesh = 2000
    # log(w-1)/w increases on [2,5/2]. Round each right rectangle up.
    integral_units = 0
    for j in range(1, mesh//2 + 1):
        log_units = log_floor(mesh+j) + 1 - log_floor(mesh)
        integral_units += (log_units+2*mesh+j-1)//(2*mesh+j)
    rough_lo = 4*(lower(5)-lower(2)-tol)-e_hi
    rough_hi = 4*(1+Fraction(integral_units,SCALE))-e_lo
    residual_lo = rough_lo - Fraction('0.0617414961681') - 4*(lower(85)+tol-lower(83)) - Fraction('0.128')
    assert rough_lo > Fraction('3.1035') and rough_hi < Fraction('3.626')
    assert residual_lo > Fraction('2.818')
    print('certified endpoints (rough lower, upper, K_* lower)',
          *(float(v) for v in (rough_lo, rough_hi, residual_lo)), flush=True)


def frozen_weights(x, end):
    primes = np.flatnonzero(prime_mask(end))
    small = primes[:np.searchsorted(primes, isqrt(end), side='right')].tolist()
    rough = np.ones(end+1, dtype=bool)
    for q in small:
        if q**6 > x:
            break
        rough[q::q] = False
    orders = factor_orders(small, end)
    cents = 100*((orders==3) | (orders==4)).astype(np.int32)
    cents -= pair_credits(small, end)
    np.maximum(cents, 0, out=cents)
    lo, hi = x**17, x**499
    for q in small:
        if q**1000 > hi:
            break
        if q**100 <= lo:
            continue
        i = np.searchsorted(primes, q)
        j = np.searchsorted(primes, end//q, side='right')
        cents[q*primes[i:j]] = 100
    cents[~rough] = 0
    assert 0 <= cents.min() and cents.max() <= 100
    anchor = int(primes[np.searchsorted(primes, (3*x+1)//2)])
    return cents, rough, anchor


def trial_cents(n, x):
    factors = factorint(n)
    q = int(min(factors))
    order = sum(factors.values())
    if q**6 <= x or order not in (2,3,4):
        return 0
    if order == 2:
        return 100*int(q**100 > x**17 and q**1000 <= x**499)
    if len(factors) != order:
        return 100
    keys = list(map(int, factors))
    credit = sum((a*b)**1000 <= n**(430-3*j) for i,a in enumerate(keys)
                 for b in keys[i+1:] for j in range(1,33))
    return max(0,100-credit)


def mixed_tail(x, s, h, cents, first, last):
    """Enclose sum of squared positive parts at both flanks, normalized by the forced cost."""
    prefix = np.zeros(len(cents)+1, dtype=np.int64)
    np.cumsum(cents, out=prefix[1:])
    lp = log_floor(x)
    denominator = (100*s*SCALE)**4
    total_lo = total_hi = pairs = 0
    # Group by the two integer counts so only positive terms use Python big integers.
    for start in range(first, last+1, 65536):
        u = np.arange(start, min(last+1,start+65536))
        a = prefix[u+s+1]-prefix[u+1]
        b = prefix[u+h+s+1]-prefix[u+h+1]
        min_cents = (270*s*SCALE)//(lp+1)
        keep = (a >= min_cents) & (b >= min_cents)
        if not np.any(keep):
            continue
        base = 100*s+1
        keys, counts = np.unique(a[keep]*base+b[keep], return_counts=True)
        for key, count in zip(keys.tolist(), counts.tolist()):
            v,w = divmod(key,base)
            # Q is zero unless both flank rates exceed the clipping level 2.7.
            def term(log_units):
                i = max(0, v*log_units-270*s*SCALE)
                j = max(0, w*log_units-270*s*SCALE)
                return (i*j)**2
            total_lo += count*term(lp)
            total_hi += count*term(lp+1)
            smallest = min(v,w)
            passes = 100*smallest*lp >= 281*100*s*SCALE
            assert passes or 100*smallest*(lp+1) < 281*100*s*SCALE
            pairs += count*int(passes)
    cost = (h+1-s)*Fraction(11,100)**4
    lo,hi = (Fraction(v,denominator)/cost for v in (total_lo,total_hi))
    assert hi < 1 or lo >= 1
    return pairs, float(lo), float(hi), hi < 1


def run(x):
    h = isqrt(x)
    s = 3*h//4
    cents, rough, p = frozen_weights(x, 3*x+h)
    for n in list(range(p+1,p+2*h+1, max(1,h//19)))+[x,2*x,3*x]:
        assert cents[n] == trial_cents(n,x)
    real = mixed_tail(x,s,h,cents,x,3*x-h)
    block = slice(p+1,p+2*h+1)
    promoted = 100*rough[block].astype(np.int32)
    changed = np.count_nonzero(cents[block] != promoted)
    cents[block] = promoted
    planted = mixed_tail(x,s,h,cents,p,p+h-s)
    print('X, anchor, forced, real (frozen pairs at 2.81, M/cost lo, hi, passes), '
          'changed integers, planted (same quantities, forced starts only):',
          x,p,h+1-s,real,changed,planted,flush=True)


if __name__ == '__main__':
    sieve_constants()
    for scale in (2**12,2**16,2**20,2**22):
        run(scale)
