"""Test a specified positive-composite pocket, Hasse counts, Ross coverage and Vega's ratio."""
from bisect import bisect_right
from decimal import Decimal, localcontext
from itertools import product
from pathlib import Path
from math import isqrt

LIMIT = 10**7
END = LIMIT + isqrt(4 * LIMIT) + 1
RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
SCALE = 10**18


def primes_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def in_cell(p, n, j):
    return n**(2*j-1) < p**180 < n**(2*j+1)


def pocket(primes):
    """All triples in cells (11,30,48) with a valid split of the last coordinate."""
    def factors(j):
        ceiling = END**(2*j+1)
        return [p for p in primes[:bisect_right(primes, 7000)] if p**180 < ceiling]

    assert 7000**180 > END**97
    result = []
    for q, r, t in product(factors(11), factors(30), factors(48)):
        n = q*r*t
        if n > END or not all(in_cell(p,n,j) for p,j in zip((q,r,t),(11,30,48))):
            continue
        # Exponents for q,r,sqrt(t),sqrt(t) are all < 10/23.
        if q**23 >= n**10 or r**23 >= n**10 or t**23 >= n**20:
            continue
        if all(not n**14 <= (q**(2*a)*r**(2*b)*t**c)**15 <= n**16
               for a,b,c in product(range(2),range(2),range(3))):
            result.append(n)
    assert len(set(result)) == len(result)
    return sorted(result)


def log_floor(n):
    # Decimal.ln is correctly rounded. Both enclosure endpoints must give the same integer.
    with localcontext() as ctx:
        ctx.prec = 32
        v = Decimal(n).ln()
        lo, hi = int(v.next_minus()*SCALE), int(v.next_plus()*SCALE)
        assert lo == hi
        return lo


def main():
    weights = {}
    for line in Path(__file__).with_name("b1_11_weight.tsv").read_text().splitlines()[1:]:
        key, value = line.split()
        weights[tuple(map(int, key.split(",")))] = int(value)
    assert [weights.get(k,0) for k in ((11,), (30,), (48,), (11,30))] == [-22620,-22620,0,67860]
    primes = primes_to(END)
    hits = pocket(primes)
    print('integers in the sign-failure pocket',len(hits),hits[:3])
    total = [0]*5
    earliest = [None]*5
    tested = 0
    theta = 0
    lp = log_floor(primes[0])
    for i, p in enumerate(primes):
        if p > LIMIT:
            break
        q = primes[i+1]
        lq = log_floor(q)
        theta += lp
        if p >= 1000 or p in RECORDS:
            tested += 1
            end = p+1+isqrt(4*p)
            nhit = bisect_right(hits,end)-bisect_right(hits,p)
            count = bisect_right(primes,p+isqrt(p))-i-1
            hasse = 4*(count*lp)**2 >= p*SCALE**2
            assert hasse == (4*(count*(lp+1))**2 >= p*SCALE**2)
            # First complete Ross interval whose left endpoint is strictly above p.
            n = isqrt(p)//2
            while 4*n*n-n <= p:
                n += 1
            covered = 4*n*n+n <= end
            # Original ratio is monotone in log(q)/theta(p). Widen both separately.
            lo, hi = theta, theta+i+1
            vega = p*(hi+lq)**2 >= q*hi**2
            assert vega == (p*(lo+lq+1)**2 >= q*lo**2)
            flags = (nhit>0, not hasse, not covered, not vega, count==0)
            for j,flag in enumerate(flags):
                if flag:
                    total[j]+=1
                    if earliest[j] is None:
                        earliest[j] = p
            if p in RECORDS:
                print('record',p,'pocket',nhit,'upward count',count,'half-main',hasse,
                      'contains Ross interval',covered,'theta-ratio',vega)
        lp=lq
    print('starts',tested,'counts',total,'first',earliest)
    assert tested == 664414


if __name__ == '__main__':
    main()
