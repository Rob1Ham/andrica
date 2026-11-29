"""B1_47. Residue-specific rough balances and signed coprime products at real prime starts.

Run python3 -B research/scratch/b1_47_residue_cells.py. I=(p+lo,p+hi] uses
unconditional geometric length hi-lo, also when it contains no unit-residue site.
The pair statistic omits the terminal row j=1 in each half. For each residue a
the row is phi(Q)*T_j^a/len(I)-1/j. The product uses the true signed rows
on both sides, even if a row has no hits. "no_terminal" in the pair table
means each designated residue has no terminal prime in its corresponding cell.

There are forty starts: the nine records, all 28 primes from 1000 to 1200,
and 10,000,019, 1,300,000,003, 9,000,000,001. Across Q=3,6,10 the finite
0.25 linear test passes on 213/320 full classes and 26/320 interior classes.
The 0.8 signed product test passes on 7/960 ordered classes on full halves
and 105/816 on equal halves of the true gap interior. These finite comparisons
use the specified exponent 0.05, with no eventual-onset or failed-window claim.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, prod

from b1_23_richert_gate import primes_to
from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import hit_rows, primes_in_row

GRID = 10**27
MODULI = (3, 6, 10)


def mobius_values(J):
    mu = [1]*(J+1)
    for q in primes_to(J):
        for j in range(q,J+1,q):
            mu[j] = -mu[j]
        for j in range(q*q,J+1,q*q):
            mu[j] = 0
    return mu


def regions_and_cells(p,h,gap):
    # Equal halves are taken from opposite ends; an odd middle site is omitted.
    K = p.bit_length()
    eight = [(i*h//8,(i+1)*h//8) for i in range(8)]
    mesh = [(i*h//K,(i+1)*h//K) for i in range(K)]
    cells = [('full',0,h),('interior',0,gap)]
    for name,partition in [('eighth',eight),('mesocell',mesh)]:
        cells.extend((name,l,r) for l,r in partition if l<r)
        assert sum(r-l for l,r in partition)==h
    pairs=[('full_halves',(0,h//2),(h-h//2,h))]
    if gap>=2:
        pairs.append(('gap_halves',(0,gap//2),(gap-gap//2,gap)))
    w=h//K
    if w>0:
        pairs.append(('mesocells',(0,w),(h-w,h)))
    assert all(r-l==s-t and 0<=l<r<=t<s<=h for _,(l,r),(t,s) in pairs)
    return cells,pairs


def prefix(events):
    ids=[]
    sums=[0]
    for i,q,j in sorted(events):
        ids.append(i)
        sums.append(sums[-1]+lg(q))
    return ids,sums


def measure(pre,interval):
    l,r=interval
    ids,ss=pre
    u,v=bisect_right(ids,l),bisect_right(ids,r)
    return ss[v]-ss[u],v-u


def interval_product(x,y):
    lo,hi=x
    ll,uu=y
    vals=(lo*ll,lo*uu,hi*ll,hi*uu)
    return min(vals),max(vals)


def linear_gate(keep, events, residues, phi, cells, table, cohort, Q):
    # All sums use outward intervals on GRID. Rounding a harmonic term individually
    # keeps the width below 10^-14 even in the largest window.
    harmlo=sum(GRID//j for j in keep)
    harmhi=sum(-(-GRID//j) for j in keep)
    full = {a:prefix(events[a]) for a in residues}
    term = {a:prefix(e for e in events[a] if e[2]==1) for a in residues}
    detail={}
    for kind,l,r in cells:
        width=r-l
        for a in residues:
            val,num=measure(full[a],(l,r))
            _,nt=measure(term[a],(l,r))
            lo=phi*GRID*val//(S*width)-harmhi
            hi=-(-phi*GRID*(val+num)//(S*width))-harmlo
            assert 0<=hi-lo<GRID//10**14
            if lo*4>=3*GRID and hi*4<=5*GRID:
                passed=True
            elif hi*4<3*GRID or lo*4>5*GRID:
                passed=False
            else:
                # A threshold equality with no log terms has an exact rational decision.
                assert num==0
                value=-sum((F(1,j) for j in keep),F(0))
                passed=abs(value-1)<=F(1,4)
            row=table[cohort,Q,kind]
            row['cases']+=1
            row['pass']+=passed
            row['no_terminal']+=nt==0
            row['no_terminal_pass']+=nt==0 and passed
            if kind in ('full','interior'):
                detail[kind,a]=(lo,hi)
    return term,detail


def rows_by_half(events, keep, residue, bounds, phi):
    lo,hi=bounds
    width=hi-lo
    logs=Counter()
    counts=Counter()
    for i,q,j in events[residue]:
        if j>1 and lo<i<=hi:
            logs[j]+=lg(q)
            counts[j]+=1
    rows={}
    for j in keep:
        value=phi*GRID*logs[j]
        harmonic_upper = -(-GRID//j)
        rows[j]=(value//(S*width)-harmonic_upper,
                 -(-(value+phi*GRID*counts[j])//(S*width))-GRID//j)
    return rows


def pair_scores(J,rows_l,rows_r,units,mu,keep):
    # Sum the signed masses of rows divisible by each squarefree d before multiplying.
    allowed=set(keep)
    product={(a,b):[0,0] for a in units for b in units}
    point=Counter()
    for d in range(1,J+1):
        sign=mu[d]
        if not sign:
            continue
        js=[j for j in range(d,J+1,d) if j in allowed]
        if not js:
            continue
        ls={a:(sum(rows_l[a][j][0] for j in js),sum(rows_l[a][j][1] for j in js))
            for a in units}
        rs={b:(sum(rows_r[b][j][0] for j in js),sum(rows_r[b][j][1] for j in js))
            for b in units}
        for a in units:
            for b in units:
                lo,hi=interval_product(ls[a],rs[b])
                dst=product[a,b]
                dst[0]+=lo if sign==1 else -hi
                dst[1]+=hi if sign==1 else -lo
                point[a,b]+=sign*ls[a][0]*rs[b][0]
    for a,b in product:
        lo,hi=product[a,b]
        assert lo<=point[a,b]<=hi and hi-lo<GRID**2//10**12
        if J<=85:
            direct=sum(rows_l[a][j][0]*rows_r[b][k][0]
                       for j in keep for k in keep if gcd(j,k)==1)
            assert direct==point[a,b]
    return product


def evaluate(p,flags,base,cohort,table,pair_table):
    h=1+isqrt(4*p)
    fs=factor_interval(p,h)
    z=power(p,59,100)
    J=p//z
    assert z**100<p**59<(z+1)**100
    cut=power(p,1,20)
    assert cut**20<p<(cut+1)**20
    small_product=prod(primes_to(cut))
    rows=hit_rows(p,fs,J,flags,base)
    rows[1]=[(i,p+i) for i,f in enumerate(fs,1) if len(f)==1]
    assert rows[1]==[(q-p,q) for q in primes_in_row(p+1,p+h,flags,base)]
    gap=rows[1][0][0]-1
    cells,pairs=regions_and_cells(p,h,gap)
    mu=mobius_values(J)
    for Q in MODULI:
        units=tuple(a for a in range(Q) if gcd(a,Q)==1)
        phi=len(units)
        keep=[j for j in range(2,J+1) if gcd(j,Q*small_product)==1]
        events={a:[] for a in units}
        for j in [1,*keep]:
            inverse=pow(j,-1,Q)
            for i,q in rows[j]:
                a=(p+i)%Q
                if a in events:
                    assert q>z and q%Q==(a*inverse)%Q
                    events[a].append((i,q,j))
        term,detail=linear_gate(keep,events,units,phi,cells,table,cohort,Q)
        for kind,left,right in pairs:
            rl={a:rows_by_half(events,keep,a,left,phi) for a in units}
            rr={b:rows_by_half(events,keep,b,right,phi) for b in units}
            scores=pair_scores(J,rl,rr,units,mu,keep)
            for (a,b),(lo,hi) in scores.items():
                assert hi*5<4*GRID**2 or lo*5>=4*GRID**2
                passed=lo*5>=4*GRID**2
                no_term=measure(term[a],left)[1]==0 and measure(term[b],right)[1]==0
                row=pair_table[cohort,Q,kind]
                row['cases']+=1
                row['pass']+=passed
                row['no_terminal']+=no_term
                row['no_terminal_pass']+=no_term and passed
                row['direct']+=J<=85
            if p==LARGE:
                print('large',Q,kind,'ordered successes',
                      [(a,b) for (a,b),iv in scores.items() if 5*iv[0]>=4*GRID**2],
                      'range',round(min(v[0] for v in scores.values())/GRID**2,5),
                      round(max(v[1] for v in scores.values())/GRID**2,5))
        if p==LARGE:
            for name in ('full','interior'):
                print('large',Q,name,[round(detail[name,a][0]/GRID,5) for a in units])


def main():
    flags,_=mangoldt_sieve(300_000)
    base=[q for q in range(2,isqrt(LARGE+1+isqrt(4*LARGE))+1) if flags[q]]
    dense=[p for p in primes_to(1200) if p>=1000]
    groups={'records':RECORDS,'dense':dense,'scale':(10_000_019,1_300_000_003,LARGE)}
    assert len(set(p for group in groups.values() for p in group))==sum(map(len,groups.values()))
    assert all(all(p%q for q in base if q*q<=p) for group in groups.values() for p in group)
    linear=defaultdict(Counter)
    pairs=defaultdict(Counter)
    for cohort,starts in groups.items():
        for p in starts:
            evaluate(p,flags,base,cohort,linear,pairs)
    print('starts', {k:len(v) for k,v in groups.items()})
    # Gate -1. Positive signed proper-row excesses in both given residues can sit
    # on the same rough j, making all their coprime products vanish.
    # Pooled totals cannot impose residue balances. Both nonnegative rows for
    # Q=3 can be concentrated in its first residue while retaining the exact
    # pooled terminal 1 and proper j=2 reference 1/2. The second residue fails.
    terminal=(F(1),F(0))
    proper=(F(1,2),F(0))
    assert sum(terminal)+sum(proper)-F(1,2)==1
    assert [2*(v+w)-F(1,2) for v,w in zip(terminal,proper)]==[F(5,2),-F(1,2)]
    x={17:1,19:0}
    assert sum(x.values())==1 and sum(a*b for j,a in x.items() for k,b in x.items() if gcd(j,k)==1)==0
    keys=('cases','pass','no_terminal','no_terminal_pass','direct')
    print('table columns',*keys)
    for label,tab in [('linear',linear),('pair',pairs)]:
        for key,row in sorted(tab.items()):
            print(label,*key,*(row[k] for k in keys))
        for Q in MODULI:
            for kind in sorted({key[2] for key in tab}):
                row=sum((tab[cohort,Q,kind] for cohort in groups),Counter())
                print(label,'all',Q,kind,*(row[k] for k in keys))


if __name__=='__main__':
    main()
