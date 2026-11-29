"""B1_47: signed coprime products in physical crops, split at jk=left width.

Run python3 -B research/scratch/b1_47_pair_regimes.py. Coordinates TT,TB,BT,BB
are all nonnegative, signed as +,-,-,+. T denotes genuine log prime mass,
B is the uniform 1/j reference. Product classes refer to integer row indices.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, prod

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS,LARGE,S,lg,power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import hit_rows
from b1_46_rough_excess import p_product

Q=10**27
UNIT=Q*Q
NAMES=('small_PP','small_other','large_PP','large_other')


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def signed(v):
    return v[0]-v[1]-v[2]+v[3]


def add_product(v,m,b,n,c,sign=1):
    v[0]+=sign*m*n
    v[1]+=sign*m*c
    v[2]+=sign*b*n
    v[3]+=sign*b*c


def mobius_groups(J,keep):
    mu=[0]*(J+1)
    mu[1]=1
    for d in range(1,J+1):
        for m in range(2*d,J+1,d):
            mu[m]-=mu[d]
    have=set(keep)
    groups=[]
    for d in range(1,J+1):
        if mu[d]:
            multiples=[j for j in range(d,J+1,d) if j in have]
            if multiples:
                groups.append((mu[d],multiples))
    return groups


def vector(arc,rows,keep,B,groups):
    a,b=arc
    L=b-a
    mass=[0]*len(rows)
    error=0
    for j in keep:
        points,sums=rows[j]
        x,y=bisect_right(points,a),bisect_right(points,b)
        mass[j]=(sums[y]-sums[x])*Q//(L*S)
        error+=-(-((y-x)*Q)//(L*S))+1
    norm=sum(abs(mass[j]-B[j]) for j in keep)
    projected=[sum(mass[j] for j in cols) for _,cols in groups]
    return mass,error,norm,projected


def product_cells(left,right,B,bgroups,groups,keep,prime_indices,prime,L,brute):
    m,e1,norm1,proj1=left
    n,e2,norm2,proj2=right
    unrestricted=[0]*4
    for (sign,_),x,y,base in zip(groups,proj1,proj2,bgroups):
        add_product(unrestricted,x,base,y,base,sign)
    bothprime=[0]*4
    bm=sum(B[j] for j in prime_indices)
    add_product(bothprime,sum(m[j] for j in prime_indices),bm,sum(n[j] for j in prime_indices),bm)
    for j in prime_indices:
        add_product(bothprime,m[j],B[j],n[j],B[j],-1)
    small=[0]*4
    smallprime=[0]*4
    for j in keep:
        last=bisect_right(keep,L//j)
        if not last:
            break
        for pos in range(last):
            k=keep[pos]
            if gcd(j,k)!=1:
                continue
            add_product(small,m[j],B[j],n[k],B[k])
            if prime[j] and prime[k]:
                add_product(smallprime,m[j],B[j],n[k],B[k])
    so=minus(small,smallprime)
    lp=minus(bothprime,smallprime)
    result=(tuple(smallprime),so,lp,minus(minus(unrestricted,bothprime),so))
    assert all(x>=0 for row in result for x in row)
    assert plus(plus(result[0],result[1]),plus(result[2],result[3]))==tuple(unrestricted)
    if brute:
        direct=[[0]*4 for _ in NAMES]
        for j in keep:
            for k in keep:
                if gcd(j,k)==1:
                    code=2*int(j*k>L)+int(not(prime[j] and prime[k]))
                    add_product(direct[code],m[j],B[j],n[k],B[k])
        assert all(tuple(d)==r for d,r in zip(direct,result))
    # The sum of all absolute coordinate errors bounds the error of every
    # bilinear subfamily, even with all signs varying across coordinates.
    ex=e1+len(keep)
    ey=e2+len(keep)
    err=ex*(norm2+ey)+norm1*ey
    assert 2*err*10**13<UNIT
    # Separate positive four-term diagnostics have similarly certified error.
    rawerr=(e1+len(keep))*(sum(n)+sum(B)+e2+len(keep))+(sum(m)+sum(B))*(e2+len(keep))
    assert rawerr*10**13<UNIT
    return result,err


def lag_check(p,left,right,factor_sites,index_hits,keep,prime,J,cells):
    a,b=left
    c,d=right
    h=c-a
    L=b-a
    matched=min(L,d-c)
    assert 0<h and matched>0
    seen=Counter()
    tt=[0]*4
    tt_upper=[0]*4
    for i in range(a+1,a+matched+1):
        for j,q in factor_sites[i]:
            for k,r in factor_sites[i+h]:
                if gcd(j,k)!=1:
                    continue
                assert k*r-j*q==h
                if min(q,r)>J:
                    assert gcd(h,j*k)==1
                if min(q,r)>2:
                    assert (h-k+j)%2==0
                code=2*int(j*k>L)+int(not(prime[j] and prime[k]))
                v,w=lg(q),lg(r)
                tt[code]+=v*w
                tt_upper[code]+=(v+1)*(w+1)
                seen[j,k]+=1
    # Independently solve the two congruences. Verify all positive pairs,
    # exhaustive zero pairs when J<=35, deterministic additional misses otherwise.
    check=set(seen)
    sample=keep if J<=35 else sorted(set(keep[:4]+keep[len(keep)//2:len(keep)//2+3]+keep[-4:]))
    check.update((j,k) for j in sample for k in sample if gcd(j,k)==1)
    for j,k in check:
        period=j*k
        rem=j*((-h*pow(j,-1,k))%k)
        first=p+a+1+(rem-p-a-1)%period
        sols=range(first,p+a+matched+1,period)
        if period>L:
            assert len(sols)<=1
        hits=sum(n-p in index_hits[j] and n-p+h in index_hits[k] for n in sols)
        assert hits==seen[j,k]
    big=sum(v for (j,k),v in seen.items() if j*k>L)
    assert all(v==1 for (j,k),v in seen.items() if j*k>L)
    # Averages over the matched support, not the rectangle. The three separable
    # reference terms agree only when both complete crops are fully matched.
    same_width=(L==d-c)
    lag_signed=[]
    for code in range(4):
        lo=F(tt[code],matched*S*S)
        hi=F(tt_upper[code],matched*S*S)
        assert hi-lo<F(1,10**13)
        if same_width:
            lag_signed.append(lo+F(signed(cells[code])-cells[code][0],UNIT))
    return len(check),sum(seen.values()),big,matched,h,lag_signed,[F(t,matched*S*S) for t in tt]


def holdout_lags(p,left,right,sites,keep,B,prime,cells,cellerr):
    """Independently expand all 400 site pairs, with both reference measures."""
    a,b=left
    c,d=right
    L=b-a
    assert d-c==L==20 and all(j%2 for j in keep)
    log_error=Q//S
    def observed(i):
        assert all((p+i)%2==1 and q%2 for j,q in sites[i])
        return [(j,lg(q)*log_error) for j,q in sites[i]]
    def classify(j,k):
        return 2*int(j*k>L)+int(not(prime[j] and prime[k]))
    obs={i:observed(i) for i in [*range(a+1,b+1),*range(c+1,d+1)]}
    targets={j for group in obs.values() for j,x in group}
    rowref={}
    for j in targets:
        sub=[[0,0] for _ in NAMES]
        for k in keep:
            if gcd(j,k)==1:
                i=classify(j,k)
                sub[i][0]+=B[k]
                sub[i][1]+=1
        rowref[j]=sub
    linear={}
    for i,events in obs.items():
        v=[[0,0] for _ in NAMES]
        for j,x in events:
            for code,(y,size) in enumerate(rowref[j]):
                v[code][0]+=x*y
                v[code][1]+=(x+log_error)*(y+size)
        linear[i]=v
    # Below this cutoff all proper indices exceed sqrt(L), so the first two
    # class masses are identically zero even before extracting genuine primes.
    assert min(keep)**2>L
    bb=[(v[3],v[3]+(2*len(keep)*sum(B)+len(keep)**2 if k>=2 else 0))
        for k,v in enumerate(cells)]
    buckets=defaultdict(lambda:[[0,0] for _ in NAMES])
    labelled=Counter()
    overlaps=Counter()
    odd_matches=Counter()
    for n in range(a+1,b+1):
        for m in range(c+1,d+1):
            h=m-n
            overlaps[h]+=1
            odd_matches[h]+=int((p+n)%2 and (p+m)%2)
            raw=[[0,0] for _ in NAMES]
            for j,x in obs[n]:
                for k,y in obs[m]:
                    if gcd(j,k)==1:
                        code=classify(j,k)
                        raw[code][0]+=x*y
                        raw[code][1]+=(x+log_error)*(y+log_error)
                        labelled[h,j,k]+=1
                        assert (p+n)%(j*k)==j*((-h*pow(j,-1,k))%k)
            for variant,wn,wm in [('uniform',1,1),('odd',2*((p+n)%2),2*((p+m)%2))]:
                for t,(ttlo,tthi) in enumerate(raw):
                    tblo,tbhi=linear[n][t]
                    btlo,bthi=linear[m][t]
                    bblo,bbhi=bb[t]
                    # Observations are identically zero on even sites. Each
                    # mixed term needs the reference multiplier at the other site.
                    target=buckets[variant,h][t]
                    target[0]+=ttlo-wm*tbhi-wn*bthi+wn*wm*bblo
                    target[1]+=tthi-wm*tblo-wn*btlo+wn*wm*bbhi
    assert all(z==1 for z in labelled.values())
    assert sum(overlaps.values())==L**2 and sum(odd_matches.values())==L**2//4
    for mode in ('uniform','odd'):
        for code,v in enumerate(cells):
            lo=sum(buckets[mode,h][code][0] for h in overlaps)
            hi=sum(buckets[mode,h][code][1] for h in overlaps)
            assert lo<=hi and (hi-lo)*10**13<L**2*UNIT
            # Both even-length crops contain exactly half odd sites, so for BOTH
            # measures the 400 ordered pairs average to the same signed class sum.
            assert lo<=L**2*(signed(v)+cellerr) and hi>=L**2*(signed(v)-cellerr)
    eligible=[]
    for h in sorted(overlaps):
        lo=sum(v[0] for v in buckets['odd',h])
        hi=sum(v[1] for v in buckets['odd',h])
        assert 0<=hi-lo<UNIT//10**12
        if not odd_matches[h]:
            assert lo==hi==0
        if h%2==0:
            assert lo>0 or hi<=0
            assert 10*lo>=L*UNIT or 10*hi<L*UNIT
            eligible.append((lo,hi,h,odd_matches[h]))
    ranking=sorted(eligible,reverse=True)
    assert ranking[0][0]>ranking[1][1] and ranking[1][0]>ranking[2][1]
    sumlo=sum(v[0] for v in eligible)
    sumhi=sum(v[1] for v in eligible)
    print('holdout 400: geometric lags',len(overlaps),'even',len(eligible),
          'with odd/odd sites',sum(n>0 for lo,hi,h,n in eligible),
          'positive/nonpositive',sum(lo>0 for lo,hi,h,n in eligible),
          sum(hi<=0 for lo,hi,h,n in eligible),
          'C_h/20 >= .1',sum(10*lo>=L*UNIT for lo,hi,h,n in eligible),
          'sum C_h',round(sumlo/UNIT,9),'mean',round(sumlo/(L*L*UNIT),9))
    for lo,hi,h,n in sorted(eligible,key=lambda x:x[2]):
        print('holdout centered lag',h,'matched/odd',overlaps[h],n,
              'C_h',round(lo/UNIT,9),'C_h/20',round(lo/(L*UNIT),9))
    print('two largest h and C_h/20',[(h,round(lo/(L*UNIT),9)) for lo,hi,h,n in ranking[:2]],
          'sum width',float(F(sumhi-sumlo,UNIT)))


def experiment(p,prime,base):
    h=1+isqrt(4*p)
    factors=factor_interval(p,h)
    Z=power(p,59,100)
    J=p//Z
    assert Z**100<p**59<(Z+1)**100
    rows=hit_rows(p,factors,J,prime,base)
    terminal=[i for i,f in enumerate(factors,1) if len(f)==1]
    gap=terminal[0]-1
    parts=[(i*h//8,(i+1)*h//8) for i in range(8)]
    pairs=[('neighbor',l,r) for l,r in zip(parts,parts[1:]) if l[0]<l[1] and r[0]<r[1]]
    if gap>=2:
        pairs.append(('gap_halves',(0,gap//2),(gap-gap//2,gap)))
    modulus=prod(p_product(p,'p^.05'))
    keep=[j for j in range(2,J+1) if gcd(j,modulus)==1]
    have=set(keep)
    B=[(Q//j if j in have else 0) for j in range(J+1)]
    groups=mobius_groups(J,keep)
    bgroups=[sum(B[j] for j in cols) for _,cols in groups]
    prime_indices=[j for j in keep if prime[j]]
    events=[]
    for row in rows:
        points=[]
        sums=[0]
        for i,q in row:
            points.append(i)
            sums.append(sums[-1]+lg(q))
        events.append((points,sums))
    physical={arc for tag,l,r in pairs for arc in (l,r)}
    vectors={arc:vector(arc,events,keep,B,groups) for arc in physical}
    # A site-oriented representation from genuine prime factors is independent
    # of the reciprocal rows used for the congruence progression check.
    factor_sites=[[] for _ in range(h+1)]
    for i,fs in enumerate(factors,1):
        n=p+i
        factor_sites[i]=[(n//q,q) for q in set(fs) if n//q in have]
    index_hits=[set(ps) for ps,ss in events]
    ans=[]
    for name,l,r in pairs:
        L=l[1]-l[0]
        cells,error=product_cells(vectors[l],vectors[r],B,bgroups,groups,keep,prime_indices,prime,L,J<=35)
        lag=lag_check(p,l,r,factor_sites,index_hits,keep,prime,J,cells)
        isc=sum(signed(v) for v in cells)
        assert isc-error>=4*UNIT//5 or isc+error<4*UNIT//5
        both_empty=all(bisect_right(terminal,b)==bisect_right(terminal,a) for a,b in (l,r))
        if p==LARGE and name=='gap_halves':
            holdout_lags(p,l,r,factor_sites,keep,B,prime,cells,error)
        ans.append((name,l,r,cells,error,lag,both_empty,J<=35))
    return ans


def main():
    prime,_=mangoldt_sieve(10_000_000)
    base=[q for q in range(2,isqrt(LARGE+1+isqrt(4*LARGE))+1) if prime[q]]
    distributed={prime.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    distributed.add(prime.rfind(b'\x01',0,10_000_001))
    assert len(distributed)==129
    starts=sorted(set(RECORDS)|distributed|{LARGE})
    counts=defaultdict(Counter)
    values=defaultdict(list)
    for p in starts:
        assert all(p%q for q in base if q*q<=p)
        for kind,l,r,cells,err,lag,empty,brute in experiment(p,prime,base):
            val=[signed(v) for v in cells]
            total=sum(val)
            certified=total-err>=4*UNIT//5
            large=val[2]+val[3]
            small=total-large
            tests={'C>=.8':certified,'both_empty':empty,
                   'large>small':large-small>2*err,'positive large negative small':large>2*err and small< -2*err,
                   'cancellation':sum(abs(x) for x in val)-2*abs(total)>6*err}
            tests['opposite regimes']=((large>2*err and small< -2*err) or
                                        (large< -2*err and small>2*err))
            for group in ('all','records' if p in RECORDS else 'holdout' if p==LARGE else 'distributed'):
                out=counts[group,kind]
                out.update(pairs=1,brute=int(brute),crt_checks=lag[0],fixed_lag_hits=lag[1],
                           fixed_lag_large=lag[2])
                out.update({k:int(x) for k,x in tests.items()})
                if certified:
                    out['C>=.8 and large>small']+=large-small>2*err
                if not empty:
                    out['with terminal primes']+=1
                    out['with terminal primes and opposite regimes']+=tests['opposite regimes']
                    out['with terminal primes and cancellation']+=tests['cancellation']
                values[group,kind].append((total,p))
            if p==LARGE or (p in RECORDS and kind=='gap_halves'):
                print('regime',p,kind,l,r,'scores',*[round(x/UNIT,8) for x in val],
                      'total',round(total/UNIT,8),'lag/overlap/hits/large',lag[4],lag[3],lag[1],lag[2],flush=True)
                if p==LARGE and kind=='gap_halves':
                    for name,row in zip(NAMES,cells):
                        print('raw terms',name,*(round(x/UNIT,8) for x in row))
                    print('fixed-lag TT by class',*[round(float(x),8) for x in lag[6]])
                    print('fixed-lag signed by class',*[round(float(x),8) for x in lag[5]])
                elif p==LARGE and l[0]==0:
                    print('ordinary first-neighbor four terms',*(round(sum(row[i] for row in cells)/UNIT,8)
                                                                  for i in range(4)))
    for key,c in counts.items():
        a,p=min(values[key]); b,q=max(values[key])
        print('summary',key,dict(c),'total range',round(a/UNIT,8),p,round(b/UNIT,8),q)
    print('Class signed interval widths <1e-13. Fixed-lag averages use the exact intersection width.')


if __name__=='__main__':
    main()
