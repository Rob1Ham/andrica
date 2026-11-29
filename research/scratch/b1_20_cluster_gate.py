"""Count large B1_19 residuals and their clusters on shorter, fixed-width windows."""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import isqrt

import numpy as np

from b1_12_window_checks import SCALE, log_floor
from b1_17_switching_gate import prime_mask, rough_counts
from b1_19_credit_gate import pair_credits
from b1_20_residual_comparison_gate import direct_cents, factor_orders


def middle_semiprimes(x, h, primes):
    """Add each qr, q <= r, to the eligible integer starts u in [x, 3*x]."""
    starts = range(x, 3*x + 1)
    diff = np.zeros(len(starts) + 1, dtype=np.int32)
    prime_array = np.array(primes, dtype=np.int64)
    for q in primes:
        if q*q > 3*x + h:
            break
        # q^1000 <= u^499, u^17 < q^100, and u+h < q^6.
        first = x + bisect_left(starts, q**1000, key=lambda u: u**499)
        stop = min(q**6 - h, x + bisect_left(starts, q**100, key=lambda u: u**17))
        if first >= stop:
            continue
        r_lo = bisect_left(primes, max(q, first//q + 1))
        r_hi = bisect_right(primes, (stop - 1 + h)//q)
        products = q * prime_array[r_lo:r_hi]
        lo = np.maximum(first, products - h) - x
        hi = np.minimum(stop, products) - x
        np.add.at(diff, lo, 1)
        np.add.at(diff, hi, -1)
    return np.cumsum(diff[:-1], dtype=np.int32)


def threshold_mask(starts, cents, h):
    """For each credit amount certify the first integer passing using logarithm enclosures."""
    x, last = int(starts[0]), int(starts[-1])
    domain = range(x, last + 1)
    target = 239*h*SCALE
    logarithm = lru_cache(maxsize=None)(log_floor)
    amounts, inverse = np.unique(cents, return_inverse=True)
    first = []
    for value in amounts.tolist():
        # Normalized residual >= 2.39 iff cents * log(u) >= 239*h.
        cut = x + bisect_left(domain, target, key=lambda u: value * logarithm(u))
        if cut > x:
            assert value * (logarithm(cut - 1) + 1) < target
        if cut <= last:
            assert value * logarithm(cut) >= target
        first.append(cut)
    return starts >= np.array(first)[inverse]


def summarize(x, h, mask):
    edges = np.flatnonzero(np.diff(np.r_[False, mask, False]))
    lengths = edges[1::2] - edges[::2]
    shift = 3*h//4
    paired = np.count_nonzero(mask[:-shift] & mask[shift:])
    print(f"X={x} h={h} domain=[{x},{x+len(mask)-1}] starts={len(mask)}"
          f" exceedances={np.count_nonzero(mask)} longest_run={lengths.max(initial=0)}"
          f" shift={shift} pairs={paired}", flush=True)


def evaluate(x):
    h = isqrt(x)
    end = 3*x + h
    starts = np.arange(x, 3*x + 1, dtype=np.int64)
    ends = starts + h
    primes = np.flatnonzero(prime_mask(end)).tolist()
    orders = factor_orders(primes, end)
    triple_quartet_cents = 100 * ((orders == 3) | (orders == 4)).astype(np.int32)
    triple_quartet_cents -= pair_credits(primes, end)
    assert np.abs(triple_quartet_cents).sum(dtype=np.int64) < np.iinfo(np.int32).max
    cents = 100 * middle_semiprimes(x, h, primes)
    cents += rough_counts(6, primes, starts, ends, end, triple_quartet_cents)
    for u in (x, 2*x, 3*x):
        assert cents[u-x] == direct_cents(u, u, u+h)
    assert np.min(cents) >= 0
    high = threshold_mask(starts, cents, h)
    summarize(x, h, high[:x+1])
    summarize(x, h, high)


if __name__ == "__main__":
    # The last block crosses the roughness threshold 13^6 after the initial pilot.
    for scale in (10**4, 10**5, 10**6, 13**6 // 2):
        evaluate(scale)
