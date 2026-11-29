"""Exact shorter-window B1_19 cluster tests with independently frozen cutoffs.

Run: python3.14 -uB research/scratch/b1_22_cluster_gate.py
Every dyadic X=2^2,...,2^23, then the prespecified holdout X=2^24.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import exp, isqrt

import numpy as np

from b1_12_window_checks import LIMIT, RECORDS, SCALE, log_floor
from b1_17_switching_gate import prime_mask

CHUNK = 262144
THRESHOLDS = (2390, 2748, 2818)  # thousandths on the normalized K_* scale
log_bound = lru_cache(maxsize=40000)(log_floor)


def first_power(base, exponent, root, ceiling):
    """First integer v <= ceiling with v^root >= base^exponent; else ceiling+1."""
    power = base**exponent
    if power > ceiling**root:
        return ceiling + 1
    v = max(1, int(base**(exponent/root)))
    while v**root < power:
        v += 1
    while (v-1)**root >= power:
        v -= 1
    return v


class FactorTables:
    def __init__(self, end):
        # SPF=0 for a prime. A composite has a prime divisor <= sqrt(end).
        assert isqrt(end) < 65536 and end < 2**31-1
        self.spf = np.zeros(end+1, dtype=np.uint16)
        primes = np.flatnonzero(prime_mask(isqrt(end))).tolist()
        for q in reversed(primes):
            self.spf[q*q::q] = q
        self.first = np.zeros(isqrt(end)+1, dtype=np.int32)
        self.last = np.zeros_like(self.first)
        self.q6 = np.zeros_like(self.first)
        for q in primes:
            self.first[q] = first_power(q, 1000, 499, end)
            self.last[q] = first_power(q, 100, 17, end)-1
            self.q6[q] = min(q**6, end+1)
        largest_pair = 1
        while (largest_pair+1)**1000 <= end**427:
            largest_pair += 1
        self.cut = np.zeros((largest_pair+1, 33), dtype=np.int32)
        for d in range(2, largest_pair+1):
            for j in range(1, 33):
                self.cut[d, j] = first_power(d, 1000, 430-3*j, end)

    def packet(self, lo, last, longest, shortest):
        """Return n, q=P^-(n), semiprime flags and exact residual cents per n."""
        n = np.arange(lo+1, last+longest+1, dtype=np.int32)
        q = self.spf[n].astype(np.int32)
        use = self.q6[q] > lo+shortest  # discards only candidates impossible at both widths
        n, q = n[use], q[use]
        rem = n//q
        fs = [q]
        for _ in range(3):
            f = self.spf[rem].astype(np.int32)
            f = np.where(f > 0, f, rem)
            fs.append(f)
            rem = rem//f
        use = rem == 1
        n, q = n[use], q[use]
        fs = [f[use] for f in fs]
        semi = fs[2] == 1
        # For squarefree triples/quartets apply B1_19 credit by factor positions.
        distinct = (~semi) & (fs[0] != fs[1]) & (fs[1] != fs[2]) & (fs[2] != fs[3])
        cents = np.full(len(n), 100, dtype=np.int32)
        for i, j in combinations(range(4), 2):
            prod = fs[i]*fs[j]
            ix = np.flatnonzero(distinct & (fs[j] > 1) & (prod < len(self.cut)))
            if not ix.size:
                continue
            nums, d = n[ix], prod[ix]
            # The 32 exact onsets are nondecreasing. Bit lifting finds the largest passing cent.
            credit = np.zeros(len(ix), dtype=np.int32)
            for step in (32, 16, 8, 4, 2, 1):
                trial = credit+step
                take = (trial <= 32) & (self.cut[d, np.minimum(trial,32)] <= nums)
                credit[take] = trial[take]
            cents[ix] -= credit
        return n, q, semi, cents

    def window_cents(self, packet, width, lo, last):
        n, q, semi, cents = packet
        # Integer starts u admitting n satisfy n-width <= u < n and u+width < q^6.
        first = np.maximum(lo, n-width)
        stop = np.minimum(last+1, np.minimum(n, self.q6[q]-width))
        first[semi] = np.maximum(first[semi], self.first[q[semi]])
        stop[semi] = np.minimum(stop[semi], self.last[q[semi]]+1)
        ok = first < stop
        delta = np.zeros(last-lo+2, dtype=np.int32)
        np.add.at(delta, first[ok]-lo, cents[ok])
        np.add.at(delta, stop[ok]-lo, -cents[ok])
        values = np.cumsum(delta[:-1], dtype=np.int32)
        assert np.all((0 <= values) & (values <= 100*width))
        return values


def first_high(x, width, milli):
    """Map each possible cent count to its first passing start in [X,3X]."""
    target = milli*width*SCALE  # 10*cents*log(u) >= milli*width
    cuts = np.full(100*width+1, 3*x+1, dtype=np.int32)
    small = target//(10*(log_bound(3*x)+1))
    large = target//(10*log_bound(x))+1
    cuts[large:] = x
    for c in range(max(1, small), min(large, len(cuts))):
        if 10*c*(log_bound(3*x)+1) < target:
            continue
        p = min(max(x, int(exp(milli*width/(10*c)))),3*x+1)
        while p <= 3*x and 10*c*log_bound(p) < target:
            p += 1
        while p > x and 10*c*log_bound(p-1) >= target:
            p -= 1
        assert p == x or 10*c*(log_bound(p-1)+1) < target
        cuts[c] = p
    return cuts


def direct_split(start, h, s):
    """Independent trial division, including two versions of a shared integer's weight."""
    @lru_cache(maxsize=None)
    def factor(n):
        fs = []
        d = 2
        while d*d <= n:
            while n%d == 0:
                fs.append(d)
                n //= d
            d += 1
        if n > 1:
            fs.append(n)
        return fs

    def sum_part(left, right, base, width):
        total = 0
        for n in range(left+1, right+1):
            fs = factor(n)
            if len(fs) not in (2,3,4) or fs[0]**6 <= base+width:
                continue
            if len(fs) == 2 and (fs[0]**100 <= base**17 or fs[0]**1000 > base**499):
                continue
            total += 100
            if len(fs) >= 3 and len(set(fs)) == len(fs):
                for a, b in combinations(fs,2):
                    power = (a*b)**1000
                    for j in range(1,33):
                        if power > n**(430-3*j):
                            break
                        total -= 1
        return total
    u = start
    return (sum_part(u,u+s,u,h), sum_part(u+s,u+h,u,h),
            sum_part(u+s,u+h,u+s,h), sum_part(u+h,u+h+s,u+s,h),
            sum_part(u,u+s,u,s), sum_part(u+h,u+h+s,u+h,s))


def summarize(high, x, h, separation, anchors):
    pairs = np.intersect1d(high, high-separation, assume_unique=True)
    pieces = np.flatnonzero(np.diff(high) != 1)+1
    longest = int(np.diff(np.r_[0,pieces,len(high)]).max())
    length = h+1-3*h//4
    def local(starts):
        return np.searchsorted(pairs,starts+length) - np.searchsorted(pairs,starts)
    # Moving a block forward up to its first pair (or the last allowed anchor) preserves that pair.
    candidates = np.r_[x, pairs[(x <= pairs) & (pairs < 2*x)], 2*x-1]
    peak = int(local(candidates).max())
    found = local(anchors)
    return (len(high),longest,len(pairs),peak,int(found.max(initial=0)),int(np.sum(found >= length)))


def lag_band(high, h, s):
    """Count ordered increasing pairs of width-s high starts with h <= v-u <= floor(9h/8)."""
    last = min(9*h//8, 2*h-s)
    forced = sum(2*h-s-d+1 for d in range(h,last+1))
    stops = np.searchsorted(high,high+last,side='right')
    starts = np.searchsorted(high,high+h)
    return int((stops-starts).sum()),forced


def evaluate(x, tables):
    h = isqrt(x)
    s = 3*h//4
    probes = [p for p in RECORDS if x <= p < 2*x]
    boundary_q = {2**22: 13, 2**24: 19}.get(x)
    if boundary_q:
        probes.append(boundary_q**6-h-1)
    targets = {u for p in probes for u in (p,p+s,p+h)}
    masks = defaultdict(list)
    recorded = {}
    cuts = {(width,t): first_high(x,width,t) for width in (h,s) for t in THRESHOLDS}
    for lo in range(x, 3*x+1, CHUNK):
        last = min(lo+CHUNK-1,3*x)
        packet = tables.packet(lo,last,h,s)
        if x <= 64:
            direct = [direct_split(u,h,s) for u in range(lo,last+1)]
        for width in (h,s):
            values = tables.window_cents(packet,width,lo,last)
            if x <= 64:
                expected = [r[0]+r[1] if width == h else r[4] for r in direct]
                assert np.array_equal(values,expected)
            starts = np.arange(lo,last+1,dtype=np.int32)
            for t in THRESHOLDS:
                masks[width,t].append(starts[starts >= cuts[width,t][values]])
            for u in targets:
                if lo <= u <= last:
                    recorded[width,u] = int(values[u-lo])
    anchors = x+np.flatnonzero(tables.spf[x:min(2*x,LIMIT+1)] == 0).astype(np.int32)
    anchors = anchors[(anchors >= 1000) | np.isin(anchors,RECORDS)]
    data = []
    for width, gap in ((h,s),(s,h)):
        for t in THRESHOLDS:
            high = np.concatenate(masks[width,t])
            data.append(summarize(high,x,h,gap,anchors))
            if width == s and t == 2818:
                multi = lag_band(high,h,s)
                if x <= 64:
                    hi = min(9*h//8,2*h-s)
                    assert multi[0] == sum(h <= b-a <= hi for a,b in combinations(high.tolist(),2))
                    assert multi[1] == sum(h <= b-a <= hi for a,b in combinations(range(2*h-s+1),2))
            if x in (4096,524288) and width == h and t == 2390:
                pairs = np.intersect1d(high,high-gap,assume_unique=True)
                if len(pairs):
                    u = int(pairs[0])
                    split = direct_split(u,h,s)
                    a,b,c,d,_,_ = split
                    assert 10*(a+b)*log_bound(u) >= t*h*SCALE
                    assert 10*(c+d)*log_bound(u+s) >= t*h*SCALE
                    print('first overlap pair, four decomposed and two standalone weights', x,u,split)
    print('scale',x,'h,s,forced',h,s,h+1-s,'nprime',len(anchors),'rows',*data,flush=True)
    print('disjoint multi-lag 2.818 X, pairs, forced',x,*multi,flush=True)
    for p in probes:
        split = direct_split(p,h,s)
        a,b,c,d,e,f = split
        assert (a+b,c+d,e,f) == (recorded[h,p],recorded[h,p+s],recorded[s,p],recorded[s,p+h])
        kind = 'record' if p in RECORDS else 'sixth-power boundary'
        print(kind,'left,common1,common2,right,own-left,own-right cents',p,split,flush=True)
    return len(anchors),data,multi


def main():
    top = 2**24
    tables = FactorTables(3*top+isqrt(top))
    print('row order: overlap 2.39, 2.748, 2.818, then disjoint 2.39, 2.748, 2.818')
    print('each row: high starts, longest run, pairs, max local pairs (any anchor, required primes), number of failing required primes')
    total = 0
    ledger = []
    lag_rows = []
    for k in range(2,25):
        x = 2**k
        n, rows, multi = evaluate(x,tables)
        total += n
        ledger.append((x, isqrt(x)+1-3*isqrt(x)//4, rows))
        lag_rows.append((x,*multi))
    assert total == 664414
    print('all scale/start cases',sum(2*x+1 for x,_,_ in ledger),'required prime anchors',total)
    for j in range(2*len(THRESHOLDS)):
        high, pairs, prime_failures = (sum(rows[j][i] for _,_,rows in ledger) for i in (0,2,5))
        global_failures = [x for x,forced,rows in ledger if rows[j][2] >= forced]
        local_failures = [x for x,forced,rows in ledger if rows[j][3] >= forced]
        print('row',j,'high, pairs, failing prime anchors',high,pairs,prime_failures,
              'global failing scales',global_failures,'all-anchor local failing scales',local_failures)
    print('disjoint multi-lag 2.818 total pairs',sum(pairs for _,pairs,_ in lag_rows),
          'global failing scales',[x for x,pairs,forced in lag_rows if pairs >= forced])


if __name__ == '__main__':
    main()
