"""B1_73. Bounded transfers on genuine sites in a specified exponent box.

Run python3 -B research/scratch/b1_73_rough_packet.py [--details]. Each width
and partition gets its own model. Multiply all original site masses by one,
except for unit deletions from donor triples and at most three EXTRA units on
each recipient. Sites within each cell are selected in increasing physical
order. "Restricted T" is the full B1_64 single-mark triple credit with the
middle prime at most p^.39, not just the donor box.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE,RECORDS,S,lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G,add,flip,overlap
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify
from b1_68_partner_powers import LIMIT,actual_weight,at_most,start as previous,times_ratio
from b1_69_complementary_rows import normalize

ZERO=(0,0)
TRIAL=F(3,100)


def sub(x,y):
    return add(x,flip(y))


def mul_int(x,c):
    return x[0]*c,x[1]*c


def at_least(x,t):
    return at_most(flip(x),-t)


def display(x):
    return round(float((x[0]+x[1])/2),10)


@dataclass(frozen=True)
class Site:
    n: int
    q: int
    b: int
    cell: tuple
    credit: tuple


def cutoffs(p):
    def cut(a,b):
        return integer_root(p**a,b)
    return dict(q0=cut(1,6),q1=cut(19,100),b0=cut(33,100),b1=cut(365,1000),
                all_b=cut(39,100),d0=cut(391,1000),d1=cut(402,1000),high=cut(403,1000),
                m=cut(3,1000),D=cut(2,100),inner_q=cut(178,1000),inner_b=cut(348,1000))


def packet_sites(p,flags):
    H=1+isqrt(4*p)
    fs=factor_interval(p,H)
    gap=next(i for i,v in enumerate(fs) if len(v)==1)
    cut=cutoffs(p)
    assert cut['D']==cut['m']==1
    data={kind:{'donors':[],'recipients':[],'T':ZERO,'T_all':ZERO,'J':ZERO}
          for kind in ('full','gap')}
    for i,f in enumerate(fs,1):
        n=p+i
        kinds=('full','gap') if i<=gap else ('full',)
        if len(f)!=len(set(f)):
            continue
        marks=[a for a in f if a<=cut['q1']]
        credit=ZERO
        rough=f[0]>cut['q0']
        if rough:
            high=classify(n,f,marks)
            for kind in kinds:
                data[kind]['J']=add(data[kind]['J'],high)
            if len(f)==3 and len(marks)==1:
                credit=flip(high)
                assert credit[0]>0
                for kind in kinds:
                    data[kind]['T_all']=add(data[kind]['T_all'],credit)
                    if f[1]<=cut['all_b']:
                        data[kind]['T']=add(data[kind]['T'],credit)
        if len(f)==3 and rough:
            q,b,c=f
            if c<=cut['high']:
                continue
            label='donors'
        elif len(f)==4 and not rough:
            r,q,b,d=f
            if not (r>cut['m'] and r**6<p and cut['d0']<d<=cut['d1']):
                continue
            label='recipients'
            c=r*d
        else:
            continue
        if not (cut['q0']<q<=cut['q1'] and cut['b0']<b<=cut['b1']):
            continue
        assert all(a<len(flags) and flags[a] for a in (q,b))
        assert [a for a in f if cut['q0']<a<=cut['q1']]==[q]
        assert [a for a in f if cut['q1']<a<=cut['all_b']]==[b]
        A,w=actual_weight(n,q,b,c)
        if label=='donors':
            assert flags[c] and c>cut['D'] and c*q*b==n and overlap(A,credit)
            assert overlap(add(high,credit),ZERO)  # a donor contributes zero to J+T
        else:
            assert flags[r] and flags[d] and r<d and min(r,d)>max(cut['m'],cut['D'])
            assert max(r,d)<=cut['high'] and d>cut['all_b']
            # The only complementary j for d'>D on this composite c are d and r.
            # Neither has a nonunit divisor <=p^.003 or reaches ceil(p^.403).
            assert c*q*b==n and all(j%m for j in (r,d) for m in range(2,cut['m']+1))
            assert all(c%e for e in range(2,cut['D']+1))
            # Its local U is w(log r+log d)=A; it vanishes in J and T.
            contrib=times_ratio(w,(lg(r)+lg(d),lg(r)+lg(d)+2),S,S)
            assert overlap(contrib,A) and not rough and credit==ZERO
            credit=A
        record=Site(n,q,b,(q>cut['inner_q'],b>cut['inner_b']),credit)
        for kind in kinds:
            data[kind][label].append(record)
    return data,{'full':H,'gap':gap},cut


def collect(model,kind,p,h,base):
    donors=kind['donors']
    recipients=kind['recipients']
    cells=sorted({v.cell for v in donors+recipients}) if model=='2x2' else [None]
    change=Counter()
    delta_per_exact_row=Counter()
    lost=gain=ZERO
    touched_rec=units=net_cells=0
    for cell in cells:
        da=[a for a in donors if cell is None or a.cell==cell]
        re=[a for a in recipients if cell is None or a.cell==cell]
        use=min(len(da),3*len(re))
        net_cells+=int(use>0)
        removed=added=0
        for a in da[:use]:
            change[a.n]-=1
            delta_per_exact_row[a.q,a.b]-=1
            lost=add(lost,a.credit)
            removed+=1
        for i,a in enumerate(re[:(use+2)//3]):
            extra=min(3,use-3*i)
            assert 1<=extra<=3
            change[a.n]+=extra
            delta_per_exact_row[a.q,a.b]+=extra
            gain=add(gain,mul_int(a.credit,extra))
            added+=extra
            touched_rec+=1
        assert removed==added==use
        units+=use
    assert sum(change.values())==0 and len(change)==units+touched_rec
    assert all(-1<=n<=3 for n in change.values())
    L1=sum(abs(n) for n in delta_per_exact_row.values())
    assert L1<=2*units
    t0=normalize(kind['T'],p,h)
    t1=normalize(sub(kind['T'],lost),p,h)
    t_all=normalize(kind['T_all'],p,h)
    entire0=normalize(add(kind['J'],kind['T_all']),p,h)
    entire1=normalize(add(add(kind['J'],lost),sub(kind['T_all'],lost)),p,h)
    assert overlap(entire0,entire1)
    du=normalize(gain,p,h)
    trial0=base['upper_error']
    trial1=add(trial0,du)
    return dict(donors=len(donors),recipients=len(recipients),units=units,
                distinct_changed=len(change),recipients_used=touched_rec,active_cells=net_cells,
                row_L1=L1,changed_exact_rows=sum(v!=0 for v in delta_per_exact_row.values())), {
                'T_before':t0,'T_after':t1,'T_all_before':t_all,'T_all_after':normalize(sub(kind['T_all'],lost),p,h),
                'T_loss':normalize(lost,p,h),'U_gain':du,'excess_before':trial0,'excess_after':trial1,
                'U_before':base['U'],'U_after':add(base['U'],du),'J_plus_T':entire0}


def main():
    opts=ArgumentParser(description=__doc__)
    opts.add_argument('--details',action='store_true')
    detail=opts.parse_args().details
    flags,higher=mangoldt_sieve(10_000_000)
    grid={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    grid.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':grid,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    counts=defaultdict(Counter)
    for p in sorted(groups['all']):
        packets,widths,cut=packet_sites(p,flags)
        ref,_,_,_=previous(p,flags,higher)
        for kind,h in widths.items():
            for model in ('broad','2x2'):
                amounts,v=collect(model,packets[kind],p,h,ref[kind,'all'])
                assert all(hi-lo<F(1,10**15) for lo,hi in v.values())
                ub=at_most(v['excess_before'],LIMIT)
                ua=at_most(v['excess_after'],LIMIT)
                tb=at_least(v['T_before'],TRIAL)
                ta=at_least(v['T_after'],TRIAL)
                tests=dict(no_donors=not amounts['donors'],no_recipients=not amounts['recipients'],
                           both_absent=not amounts['donors'] and not amounts['recipients'],
                           moves=bool(amounts['units']),both_unpooled=bool(amounts['donors'] and amounts['recipients']),
                           nonzero_exact_row_change=bool(amounts['row_L1']),
                           gain_above_tol=not at_most(v['U_gain'],LIMIT),upper_before=ub,upper_after=ua,
                           induced_upper_failure=ub and not ua,restricted_T_before=tb,restricted_T_after=ta,
                           induced_T_failure=tb and not ta,upper_J_plus_T=at_most(v['J_plus_T'],F(2826,1000)))
                for name,ps in groups.items():
                    if p in ps:
                        tally=counts[name,kind,model]
                        tally.update(cases=1)
                        tally.update(amounts)
                        tally.update({k:int(ok) for k,ok in tests.items()})
                if p in groups['records']|groups['large'] or (detail and amounts['units']):
                    print('model',p,kind,model,'h',h,'D',cut['D'],'m',cut['m'],'high_j',cut['high']+1,
                          amounts,{k:display(iv) for k,iv in v.items()})
    for key,c in sorted(counts.items()):
        print('summary',key,dict(c))
    for model in ('broad','2x2'):
        assert counts['all','full',model]['restricted_T_before']==34
        assert counts['all','full',model]['upper_before']==94
        assert counts['all','gap',model]['restricted_T_before']==15
        assert counts['all','gap',model]['upper_before']==101
    print('Mass weights in [0,4]; exact per-cell conservation. Local D and multiple cutoff both 1 throughout.')
    print('All normalized log enclosures have width less than 1e-15. Separate models for each window and fit.')


if __name__=='__main__':
    main()
