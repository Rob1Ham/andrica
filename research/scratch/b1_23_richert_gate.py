"""Finite gate for the positive Richert support and its semiprime contribution.

Run python3 -B research/scratch/b1_23_richert_gate.py (standard library).
The two intervals are (p, p + 1 + isqrt(4*p)] and (p, next_prime(p)).
In each, count distinct products q*r of primes q <= r, q > p^(8307/54800).
Report all primes in [1000, 10^7] and the three earlier designated anchors.
The holdout covers every prime start in [10^7+1, 11*10^6]. Weighted tests use
the original Richert semiprime weight, including its restriction to smaller
factors in (p^(1/6), p^(499999/1000000)].
"""
from array import array
from bisect import bisect_right
from functools import lru_cache
from decimal import Decimal, localcontext
from math import isqrt

LIMIT = 10**7
RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
SCALE = 10**18


def primes_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\0\0"
    for q in range(2, isqrt(limit) + 1):
        if sieve[q]:
            sieve[q*q::q] = bytes((limit - q*q)//q + 1)
    return [q for q in range(2, limit + 1) if sieve[q]]


def exclusion_onset(q, largest_start):
    """First positive integer p for which q^54800 <= p^8307, capped at limit+1."""
    power = q**54800
    if power > largest_start**8307:
        return largest_start + 1
    lo, hi = 0, largest_start
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if mid**8307 < power:
            lo = mid
        else:
            hi = mid
    return hi


class Semiprimes:
    """Store all products whose smaller factor clears the cutoff at every start."""

    def __init__(self, primes, end, largest_start):
        self.primes = primes
        self.exceptional = []
        self.universal = []
        first_universal = False
        for i, q in enumerate(primes):
            if q*q > end:
                break
            if not first_universal:
                onset = exclusion_onset(q, largest_start)
                if onset <= largest_start:
                    self.exceptional.append((q, onset))
                    continue
                first_universal = True
            stop = bisect_right(primes, end//q)
            self.universal.extend(q*r for r in primes[i:stop])
        self.universal.sort()
        assert all(a < b for a, b in zip(self.universal, self.universal[1:]))

    def count(self, p, end):
        total = bisect_right(self.universal, end) - bisect_right(self.universal, p)
        for q, onset in self.exceptional:
            if p < onset and q*q <= end:
                total += (bisect_right(self.primes, end//q)
                          - bisect_right(self.primes, max(q-1, p//q)))
        return total


def root_floor(p, num, den):
    """Independent exact cutoff implementation. The float only seeds the search."""
    target = p**num
    x = int(p**(num/den))
    while x**den > target:
        x -= 1
    while (x+1)**den <= target:
        x += 1
    return x


def trial_factors(n):
    factors = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def direct_counts(p, end, next_p):
    """Trial division and literal support predicates for records and early starts."""
    z = root_floor(p, 117, 800)
    y_floor = root_floor(p, 117, 274)
    # For k distinct weighted prime divisors and Lambda=129/200, the weight is
    # positive iff their product exceeds p^(117*(200*k-129)/(274*200)).
    # Only k=0,1 can occur for a semiprime above p, since y^2<p.
    positive_threshold = root_floor(p, 117*(200-129), 274*200)
    full_primes = full_semis = gap_semis = included_squares = 0
    # Independently evaluate the literal Richert weights at higher precision.
    # Compare below to the fixed-point enclosures used for all test decisions.
    full_mass = gap_mass = band_mass = Decimal(0)
    lp = Decimal(p).ln()
    log_y = lp*117/274

    @lru_cache(maxsize=None)
    def literal_weight(q):
        return 1 - Decimal(200)/129*(1-Decimal(q).ln()/log_y)


    for n in range(p+1, end+1):
        factors = trial_factors(n)
        if len(factors) > 2:
            continue
        rough = factors[0] >= z
        penalized = {q for q in factors if z <= q <= y_floor}
        square_clean = all(n % (q*q) != 0 for q in penalized)
        assert len(penalized) <= 1
        positive = not penalized or min(penalized) > positive_threshold
        member = rough and square_clean and positive
        if len(factors) == 1:
            assert member and n >= next_p
            full_primes += 1
        else:
            assert member == (factors[0] > positive_threshold)
            if member:
                weight = Decimal(1) if not penalized else literal_weight(min(penalized))
                assert 0 < weight <= 1
                full_mass += weight
                if factors[0]**6 > p and Decimal(factors[0]).ln()*1000000 <= lp*499999:
                    band_mass += weight
                if n < next_p:
                    gap_mass += weight
                full_semis += 1
                gap_semis += n < next_p
                included_squares += factors[0] == factors[1]
    return full_primes, full_semis, gap_semis, included_squares, full_mass, gap_mass, band_mass


def scaled_log(p):
    """Certified adjacent multiples of 10^-18 bounding log(p)."""
    with localcontext() as ctx:
        ctx.prec = 32
        value = Decimal(p).ln()
        floor = int(value.next_minus()*SCALE)
        assert floor == int(value.next_plus()*SCALE)
    return floor


class WeightedPairs:
    """Range sums of N_high, N_mid and floor-log mass using ordered prime pairs."""

    def __init__(self, primes, end, starts_limit, excluded):
        self.factors = array("H", [0])*(end+1)
        assert isqrt(end) < 65536
        self.log_q = [0]*(isqrt(end)+1)
        self.lower = [(onset, q) for q, onset in excluded]
        self.upper = []
        self.sixth = []
        self.top_band = []
        for i, q in enumerate(primes):
            if q*q > end:
                break
            self.log_q[q] = scaled_log(q)
            if q**6 <= starts_limit:
                self.sixth.append((q**6, q))
            # First start whose p^(499999/1000000) permits this q. Verify
            # both adjacent integers with log enclosures; use powers if ambiguous.
            def top_passes(x):
                lp = scaled_log(x)
                if 1000000*(self.log_q[q]+1) <= 499999*lp:
                    return True
                if 1000000*self.log_q[q] > 499999*(lp+1):
                    return False
                return q**1000000 <= x**499999

            onset = int(q**(1000000/499999))
            while not top_passes(onset):
                onset += 1
            while top_passes(onset-1):
                onset -= 1
            self.top_band.append((onset, q))
            # First p for which y=p^(117/274) reaches q. All operations
            # deciding the inclusion of p in a stratum are integer comparisons.
            floor = root_floor(q, 274, 117)
            onset = floor if floor**117 == q**274 else floor+1
            if onset <= starts_limit:
                self.upper.append((onset, q))
            for j in range(i, bisect_right(primes, end//q)):
                n = q*primes[j]
                assert self.factors[n] == 0
                self.factors[n] = q
        self.previous_windows = {}
        self.max_factor = isqrt(end)

    def raw_sum(self, left, right, low_cut, high_cut, ceiling):
        high = middle = log_sum = 0
        for n in range(left+1, right+1):
            q = self.factors[n]
            if q > ceiling:
                continue
            if q > high_cut:
                high += 1
            elif q > low_cut:
                middle += 1
                log_sum += self.log_q[q]
        return high, middle, log_sum

    def advance(self, name, p, end, cuts):
        prev = self.previous_windows.get(name)
        if prev is None or prev[0] != cuts or p >= prev[2]:
            terms = self.raw_sum(p, end, *cuts)
        else:
            _, left, right, old = prev
            enter = self.raw_sum(right, end, *cuts)
            leave = self.raw_sum(left, p, *cuts)
            terms = tuple(x+y-z for x, y, z in zip(old, enter, leave))
        self.previous_windows[name] = (cuts, p, end, terms)
        return terms

    def windows(self, p, end, next_p):
        def cut(events):
            i = bisect_right(events, (p, end))
            return events[i-1][1] if i else 0

        cutoff = cut(self.upper)
        full_cuts = (cut(self.lower), cutoff, self.max_factor)
        middle_cuts = (cut(self.sixth), cutoff, cut(self.top_band))
        return (self.advance("full", p, end, full_cuts),
                self.raw_sum(p, next_p-1, *full_cuts),
                self.advance("band", p, end, middle_cuts))


def weight_bounds(terms, pi, k, log_p_floor, width):
    """Enclose (W-k*pi)*log(p)/width with integer numerators, common denominator."""
    high, mid, sum_logs = terms
    # (a-b)=15093/54800, b=8307/54800. Each true scaled log lies
    # between its stored integer and that integer plus one.
    a = 15093*(high-k*pi)-8307*mid
    low = 54800*sum_logs + a*log_p_floor + min(0, a)
    upper = 54800*(sum_logs+mid) + a*log_p_floor + max(0, a)
    return low, upper, 15093*width*SCALE


class WeightGate:
    def __init__(self, threshold_units):
        self.units = threshold_units  # in ten-thousandths
        self.starts = self.failures = 0
        self.minimum = self.maximum = None
        self.rare_failures = []

    def observe(self, p, width, terms, pi, k, log_p):
        low, high, den = weight_bounds(terms, pi, k, log_p, width)
        self.starts += 1
        fails = 10000*low > self.units*den
        assert fails or 10000*high <= self.units*den
        if fails and len(self.rare_failures) < 10:
            self.rare_failures.append(p)
        self.failures += fails
        row = (low, high, den, p, width, pi, terms)
        if self.minimum is None or high*self.minimum[2] < self.minimum[0]*den:
            self.minimum = row
        else:
            assert low*self.minimum[2] >= self.minimum[1]*den
        if self.maximum is None or low*self.maximum[2] > self.maximum[1]*den:
            self.maximum = row
        else:
            assert high*self.maximum[2] <= self.maximum[0]*den
        return low/den

    def show(self, name):
        print(name, "above", self.units/10000, self.failures, "at_or_below",
              self.starts-self.failures, "first above", self.rare_failures)
        for label, (low, high, den, p, width, pi, terms) in (
                ("min", self.minimum), ("max", self.maximum)):
            print(name, label, round(low/den, 9), "enclosed by numerators", (low, high),
                  "over", den, "at p,width,pi,N_high,N_middle", (p, width, pi, *terms[:2]))


class Observations:
    def __init__(self):
        self.starts = self.with_semis = self.with_primes = 0
        self.min_rate = self.max_rate = None

    def observe(self, p, width, semis, count_primes, lp):
        self.starts += 1
        self.with_semis += semis > 0
        self.with_primes += count_primes > 0
        # gamma>0, lp/SCALE<=log p: even (1/4000)*width/log p is <1.
        # For every 0<c<=exp(-gamma)/4000 the absolute cap thus passes iff S=0.
        assert width > 0 and width*SCALE < 4000*lp
        rate = (semis*lp, semis*(lp+1), width, p, semis)
        lo, hi = rate[:2]
        if self.min_rate is None or hi*self.min_rate[2] < self.min_rate[0]*width:
            self.min_rate = rate
        else:
            assert lo*self.min_rate[2] >= self.min_rate[1]*width
        if self.max_rate is None or lo*self.max_rate[2] > self.max_rate[1]*width:
            self.max_rate = rate
        else:
            assert hi*self.max_rate[2] <= self.max_rate[0]*width

    def show(self, name):
        print(name, "starts", self.starts, "with_prime", self.with_primes,
              "with_semiprime=absolute_cap_failures", self.with_semis)
        for label, (lo, hi, width, p, semis) in (("min", self.min_rate), ("max", self.max_rate)):
            print(name, label, "S log(p)/width", round(lo/(SCALE*width), 9),
                  "enclosed by numerators", (lo, hi), "over", SCALE*width,
                  "at p, width, S", (p, width, semis))


def diagnose(name, primes, table, pairs, first, stop, required):
    print("sample", name)
    full, gap = Observations(), Observations()
    weighted = {k: WeightGate(144) for k in (0, 1, 2, 3, 4)}
    weighted_band = {k: WeightGate(20) for k in (0, 1, 2, 3, 4)}
    weighted_gap = WeightGate(19)
    max_ratio = None
    ratio_failures = {k: 0 for k in (2, 3, 4)}
    min_primes = None
    min_gap_width, max_gap_width = primes[-1], 0
    direct_starts = direct_integers = direct_squares = 0
    for i in range(first, stop):
        p = primes[i]
        if p < 1000 and p not in RECORDS:
            continue
        next_p = primes[i+1]
        h = 1 + isqrt(4*p)
        upper = p+h
        width = next_p-p-1
        pi = bisect_right(primes, upper)-i-1
        s = table.count(p, upper)
        sg = table.count(p, next_p-1)
        assert 0 < width < h and pi > 0
        terms, gap_terms, band_terms = pairs.windows(p, upper, next_p)
        assert sum(terms[:2]) == s and sum(gap_terms[:2]) == sg
        lp = scaled_log(p)
        if p in RECORDS or p <= 2000 or i == stop-1:
            with localcontext() as ctx:
                ctx.prec = 45
                dp, ds, dg, squares, w, wg, wb = direct_counts(p, upper, next_p)
                for literal, t, length in ((w, terms, h), (wg, gap_terms, width),
                                           (wb, band_terms, h)):
                    a, b, den = weight_bounds(t, 0, 0, lp, length)
                    scaled = literal*Decimal(p).ln()*den/length
                    assert a <= scaled <= b
            assert (dp, ds, dg) == (pi, s, sg)
            direct_starts += 1
            direct_integers += h
            direct_squares += squares
        full.observe(p, h, s, pi, lp)
        gap.observe(p, width, sg, 0, lp)
        if max_ratio is None or s*max_ratio[2] > pi*max_ratio[1]:
            max_ratio = (p, s, pi)
        for k in ratio_failures:
            ratio_failures[k] += s > k*pi
        if min_primes is None or pi < min_primes[1]:
            min_primes = (p, pi)
        min_gap_width = min(min_gap_width, width)
        max_gap_width = max(max_gap_width, width)
        rates = [gate.observe(p, h, terms, pi, k, lp) for k, gate in weighted.items()]
        band_rates = [gate.observe(p, h, band_terms, pi, k, lp) for k, gate in weighted_band.items()]
        gap_rate = weighted_gap.observe(p, width, gap_terms, 0, 0, lp)
        if p in RECORDS or i == stop-1:
            print("p,H,primes,S,Slogp/H,gap_width,gap_S,gap_Slogp/width",
                  p, h, pi, s, round(s*lp/(SCALE*h), 9),
                  width, sg, round(sg*lp/(SCALE*width), 9))
            print("p, (W-k*pi)*log(p)/H for k=0..4, gap_Wlogp/width", p,
                  [round(v, 9) for v in rates], round(gap_rate, 9))
            print("p, (W_band-k*pi)*log(p)/H for k=0..4", p,
                  [round(v, 9) for v in band_rates])
    if required:
        assert direct_squares > 0 and full.starts == 664414
    else:
        assert full.starts == stop-first
    full.show("full window")
    gap.show("open consecutive-prime gap")
    for k, gate in weighted.items():
        gate.show(f"full weighted k={k}")
    for k, gate in weighted_band.items():
        gate.show(f"band weighted k={k}")
    weighted_gap.show("gap weighted k=0")
    print("gap width range", (min_gap_width, max_gap_width))
    print("max S/pi (first p, S, pi)", max_ratio, "S>K*pi failures", ratio_failures,
          "minimum pi (first p,pi)", min_primes)
    print("independent trial-factor checks (starts, integers with multiplicity across windows,",
          "eligible square occurrences)", (direct_starts, direct_integers, direct_squares))
    print("Normalized rate displays rounded to 9 decimals. Count decisions and extremum",
          "comparisons certified by integer arithmetic and log enclosures.")


if __name__ == "__main__":
    last = 11*10**6
    end = last + 1 + isqrt(4*last)
    primes = primes_to(end)
    assert primes[-1] > last
    table = Semiprimes(primes, end, last)
    pairs = WeightedPairs(primes, end, last, table.exceptional)
    print("Exceptional smaller primes and their exact first excluded starts", table.exceptional)
    split = bisect_right(primes, LIMIT)
    diagnose("required", primes, table, pairs, 0, split, True)
    diagnose("holdout", primes, table, pairs, split, bisect_right(primes, last), False)
