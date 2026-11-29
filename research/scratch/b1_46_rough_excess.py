"""B1_46 genuine prime-row excess, with independently verified prime incidences.

Run python3 -B research/scratch/b1_46_rough_excess.py. The primary convention
P(z)=product(primes < z) is supplemented with inclusive prime-cutoff controls.
All filters, endpoint tests and classifications use integers/directed intervals.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, prod

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import hit_rows, primes_in_row

GRID = 10**30
CUTS = ('1','<3','<7','<13','p^.05','<=3','<=7','<=13')
SMALL_PRIMES = (2,3,5,7,11,13)
TOL = F(1,4)


def p_product(p, tag):
    if tag == '1':
        bound = 1
    elif tag == 'p^.05':
        bound = power(p,1,20)
        assert bound**20 < p < (bound+1)**20
    else:
        inclusive = tag.startswith('<=')
        bound = int(tag[2:] if inclusive else tag[1:]) - int(not inclusive)
    assert bound <= SMALL_PRIMES[-1]
    return tuple(q for q in SMALL_PRIMES if q<=bound)


def crops(p,h,terminal):
    output = [('full',0,h),('interior',0,terminal[0]-1)]
    blanks = 0
    for k in range(8):
        a,b = k*h//8,(k+1)*h//8
        if a==b:
            blanks += 1
        else:
            output.append(('eighth',a,b))
    assert sum(b-a for tag,a,b in output if tag=='eighth') == h
    if p in RECORDS or p==LARGE:
        for site in sorted({1,terminal[0],h}):
            output.append(('one',site-1,site))
    assert all(0<=a<b<=h for _,a,b in output)
    return output, blanks


def class_at_one(iv, rational_fallback=None):
    a,b = iv
    if a>=1-TOL and b<=1+TOL:
        return True
    if b<1-TOL or a>1+TOL:
        return False
    assert rational_fallback is not None
    x = rational_fallback()
    assert a <= x <= b
    return abs(x-1)<=TOL


def pair_gate(p,logs,h,terminal):
    """Ordered pairs of proper cofactors with one index in each physical crop."""
    J = len(logs)-1
    # An odd interior loses its middle site in the two equal, disjoint halves.
    gap = terminal[0]-1
    length = gap//2
    cells = [(k*h//8,(k+1)*h//8) for k in range(8)]
    pairs = [('neighbor',left,right) for left,right in zip(cells,cells[1:])
             if left[0]<left[1] and right[0]<right[1]]
    if length:
        pairs.append(('gap_halves',(0,length),(gap-length,gap)))
    physical = sorted({arc for name,l,r in pairs for arc in (l,r)})
    index = {arc:i for i,arc in enumerate(physical)}
    mu=[0]*(J+1)
    mu[1]=1
    for d in range(1,J+1):
        for m in range(2*d,J+1,d):
            mu[m]-=mu[d]
    sa=[]
    for events in logs:
        places=[i for i,value in events]
        sums=[0]
        for _,v in events:
            sums.append(sums[-1]+v)
        sa.append((places,sums))
    answers=[]
    for tag in ('<=3','p^.05'):
        primes=p_product(p,tag)
        mod=prod(primes)
        keep=[j for j in range(2,J+1) if gcd(j,mod)==1]
        active=set(keep)
        lower=[]
        upper=[]
        for a,b in physical:
            width=b-a
            ll=[0]*(J+1)
            uu=[0]*(J+1)
            for j in keep:
                ps,ss=sa[j]
                first,last=bisect_right(ps,a),bisect_right(ps,b)
                val=ss[last]-ss[first]
                hits=last-first
                ll[j]=(GRID*val)//(S*width)-(GRID+j-1)//j
                uu[j]=-(-(GRID*(val+hits))//(S*width))-GRID//j
            lower.append(ll)
            upper.append(uu)
        ref=[(index[left],index[right]) for _,left,right in pairs]
        accum=[[0,0,0] for _ in pairs]
        all_pairs=[]
        for d in range(1,J+1):
            if not mu[d] or gcd(d,mod)!=1:
                continue
            multiples=[j for j in range(d,J+1,d) if j in active]
            if not multiples and d!=1:
                continue
            lsum=[sum(ll[j] for j in multiples) for ll in lower]
            usum=[sum(uu[j] for j in multiples) for uu in upper]
            for t,(i,k) in enumerate(ref):
                products=[v*w for v in (lsum[i],usum[i]) for w in (lsum[k],usum[k])]
                lo,hi=min(products),max(products)
                if d==1:
                    all_pairs.append((lo,hi))
                if mu[d]<0:
                    lo,hi=-hi,-lo
                accum[t][0]+=lo
                accum[t][1]+=hi
                accum[t][2]+=mu[d]*lsum[i]*lsum[k]
        assert len(all_pairs)==len(pairs)
        unit=GRID**2
        for t,(kind,left,right) in enumerate(pairs):
            i,k=ref[t]
            lo,hi,point=accum[t]
            assert lo<=point<=hi
            brute=J<=32
            if brute:
                direct=sum(lower[i][j]*lower[k][m] for j in keep for m in keep if gcd(j,m)==1)
                assert point==direct
                assert sum(lower[i][j]*lower[k][m] for j in keep for m in keep)==sum(lower[i])*sum(lower[k])
            ca=F(lo,unit),F(hi,unit)
            al=tuple(F(v,unit) for v in all_pairs[t])
            for u,v in (ca,al):
                assert u<=v and v-u<F(1,10**13)
                assert u>=F(4,5) or v<F(4,5)
            hasprime=any(bisect_right(terminal,b)>bisect_right(terminal,a) for a,b in (left,right))
            answers.append((tag,kind,left,right,ca,al,not hasprime,brute))
    return answers


def aggregate(p,flags,base):
    h = 1+isqrt(4*p)
    fs = factor_interval(p,h)
    z = power(p,59,100)
    J = p//z
    assert z**100 < p**59 < (z+1)**100
    R = hit_rows(p,fs,J,flags,base)
    R[1] = [(i,p+i) for i,f in enumerate(fs,1) if len(f)==1]
    assert R[1] == [(q-p,q) for q in primes_in_row(p+1,p+h,flags,base)]
    assert all(q>z for row in R[1:] for _,q in row)
    terminal = [i for i,q in R[1]]
    regions,blanks = crops(p,h,terminal)
    # A prefix is required only at one of the physical crop endpoints.
    ends = sorted({x for _,a,b in regions for x in (a,b)})
    def endpoints(lows,counts):
        out = {}
        lo = hits = t = 0
        for end in ends:
            while t<end:
                t+=1
                lo+=lows[t]
                hits+=counts[t]
            out[end] = lo,hits
        return out
    def diff(prefix,a,b):
        return tuple(y-x for x,y in zip(prefix[a],prefix[b]))
    logs = [[(i,lg(q)) for i,q in row] for row in R]
    term_log,term_hit = [0]*(h+1),[0]*(h+1)
    for i,lq in logs[1]:
        term_log[i]=lq
        term_hit[i]=1
    term = endpoints(term_log,term_hit)
    filtered = {}
    report = defaultdict(dict)
    for tag in CUTS:
        primes = p_product(p,tag)
        if primes not in filtered:
            mod = prod(primes)
            keep = [j for j in range(2,J+1) if gcd(j,mod)==1]
            assert keep == [j for j in range(2,J+1) if all(j%q for q in primes)]
            harm = (F(sum(GRID//j for j in keep),GRID),F(sum((GRID+j-1)//j for j in keep),GRID))
            proper_log,proper_hit = [0]*(h+1),[0]*(h+1)
            for j in keep:
                for i,lq in logs[j]:
                    proper_log[i]+=lq
                    proper_hit[i]+=1
            filtered[primes]=(endpoints(proper_log,proper_hit),harm,keep)
        pre,harm,keep = filtered[primes]
        for reg,a,b in regions:
            width = b-a
            val,hits = diff(pre,a,b)
            termval,nt = diff(term,a,b)
            proper = (F(val,width*S)-harm[1], F(val+hits,width*S)-harm[0])
            T1 = (F(termval,width*S), F(termval+nt,width*S))
            total = (proper[0]+T1[0],proper[1]+T1[1])
            assert total[1]-total[0] < F(1,10**15)
            def exact_if_empty():
                assert hits+nt==0
                return -sum((F(1,j) for j in keep),F(0))
            passed = class_at_one(total,exact_if_empty)
            if nt==0:
                assert T1==(0,0) and total==proper
            report[reg,a,b][tag]=(passed,proper,T1,nt,hits,len(keep))
    return J,z,report,blanks,pair_gate(p,logs,h,terminal)


def main():
    # Abstract measures with both proper excesses exactly one can put the
    # entire excess of both crops at j=17. Positive marginals by themselves
    # do not force positive coprime product. This does not model divisor budgets.
    residual={j:F(j==17) for j in (17,19,23)}
    assert sum(residual.values())**2==1
    assert sum(x*y for j,x in residual.items() for k,y in residual.items() if gcd(j,k)==1)==0
    prime,_ = mangoldt_sieve(10_000_000)
    base = [q for q in range(2,isqrt(LARGE+1+isqrt(4*LARGE))+1) if prime[q]]
    distributed={prime.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    distributed.add(prime.rfind(b'\x01',0,10_000_001))
    assert len(distributed)==129
    groups = {'records':set(RECORDS),'distributed':distributed,'holdout':{LARGE}}
    groups['all']=set.union(*groups.values())
    totals=defaultdict(Counter)
    empty_excess=defaultdict(list)
    empty_means=defaultdict(list)
    blanks=0
    pair_totals=defaultdict(Counter)
    pair_values=defaultdict(list)
    for p in sorted(groups['all']):
        assert all(p%q for q in base if q*q<=p)
        J,z,data,absent,pairs = aggregate(p,prime,base)
        for tag,kind,left,right,ca,al,empty,brute in pairs:
            for group,starts in groups.items():
                if p not in starts:
                    continue
                key=(group,tag,kind)
                c=pair_totals[key]
                cp=int(ca[0]>=F(4,5))
                ap=int(al[0]>=F(4,5))
                c.update(pairs=1,coprime_pass=cp,all_pass=ap,both_empty=int(empty),
                         empty_coprime_pass=cp*int(empty),empty_all_pass=ap*int(empty),
                         brute=int(brute),different=int(cp!=ap))
                pair_values[key].append(((ca[0]+ca[1])/2,(al[0]+al[1])/2,p,left,right,empty))
            if p==LARGE:
                print('holdout pair',tag,kind,left,right,'coprime',round(float(ca[0]),8),
                      'all',round(float(al[0]),8),'both_empty',empty)
        blanks+=absent
        for (reg,a,b),result in data.items():
            unsifted=result['1'][1]
            for tag,(passed,pr,t1,nt,hits,nj) in result.items():
                for group,starts in groups.items():
                    if p not in starts:
                        continue
                    key=group,reg,tag
                    count=totals[key]
                    count.update(crops=1,passed=int(passed),empty=int(not nt),hits=hits,terminal=nt)
                    if not nt:
                        count['empty_pass']+=int(passed)
                        count['empty_rough_lower']+=int(pr[1]<unsifted[0])
                        count['empty_rough_higher']+=int(pr[0]>unsifted[1])
                        empty_excess[key].append(((pr[0]+pr[1])/2,p,a,b))
                        empty_means[key].append(pr)
            if (p==LARGE and reg in ('full','interior','eighth')) or (p in RECORDS and reg=='interior'):
                print('crop',p,reg,(a,b),'J',J,'Z',z,'terminal/h',float(result['1'][2][0]),
                      'proper excess/h',[(tag,round(float(result[tag][1][0]),8)) for tag in CUTS],flush=True)
    print('omitted zero-width eighths',blanks)
    for group in groups:
        for reg in ('full','interior','eighth','one'):
            if (group,reg,'1') not in totals:
                continue
            counts=[totals[group,reg,tag] for tag in CUTS]
            print('passes',group,reg,'cases',counts[0]['crops'],'empty',counts[0]['empty'],
                  'tags',CUTS,'all',[d['passed'] for d in counts],
                  'empty only',[d['empty_pass'] for d in counts])
            if group=='all' and counts[0]['empty']:
                for tag,d in zip(CUTS,counts):
                    vals=sorted(empty_excess[group,reg,tag])
                    mean=empty_means[group,reg,tag]
                    meanlo=sum(z[0] for z in mean)/len(mean)
                    meanhi=sum(z[1] for z in mean)/len(mean)
                    assert meanhi-meanlo<F(1,10**15)
                    n=len(vals)
                    med=(vals[(n-1)//2][0]+vals[n//2][0])/2
                    print('prime-empty proper',group,reg,tag,'range/median/mean',
                          *(round(float(x),8) for x in [vals[0][0],vals[-1][0],med,meanlo]),
                          'strictly lower/higher than unsifted',
                          d['empty_rough_lower'],d['empty_rough_higher'])
    for key,c in pair_totals.items():
        vals=pair_values[key]
        print('pair summary',key,dict(c),'C range',round(float(min(x[0] for x in vals)),8),
              round(float(max(x[0] for x in vals)),8))
    print('Linear enclosures <1e-15 and pair enclosures <1e-13. Prime incidence checked by two methods.')


if __name__=='__main__':
    main()
