"""B1_73. Direct complementary upper score versus the restricted-credit switch.

Run python3 -B research/scratch/b1_73_switch_check.py [--details] [--exact].
p-height cutoffs define each exterior box. Increasing physical site is the
tie-break. Each transfer conserves unit counts inside its stated cells. All
score and threshold decisions use rational outward bounds for actual logs.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from dataclasses import replace
from fractions import Fraction as F

from b1_31_visible_cofactor_rows import LARGE,RECORDS
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import add,flip,overlap
from b1_62_quarter_divisors import integer_root
from b1_68_partner_powers import LIMIT,at_most,start as baseline
from b1_69_complementary_rows import normalize
from b1_73_rough_packet import TRIAL,at_least,collect,display,packet_sites

UP=F(2796,1000)
REST=F(2826,1000)
Z=F(1,6)
BOXES=(((F('.18'),F('.19')),(F('.33'),F('.365'))),
       ((Z,F('.18')),(F('.352'),F('.365'))))
VD=(F('.391'),F('.402'))


def density_certificate(exact):
    def intervals(pair):
        x,y=pair
        h=(y-x)/4
        return [(x+i*h,x+(i+1)*h) for i in range(4)]
    per_box=[]
    for T,U in BOXES:
        total=F(0)
        for a,b in intervals(T):
            for c,d in intervals(U):
                for e,f in intervals(VD):
                    r_max=1-a-c-e
                    assert 1-b-d-f>=F('.043') and r_max<F(1,6)
                    total+=(b-a)*(d-c)*(f-e)/(b*d*f*r_max)
        per_box.append(total)
    density=sum(per_box)
    minimum_weight=Z-2*(1-Z)**42
    # At fixed (t,u), donor density exceeds 3 times the integrated recipient
    # density. This also holds upon restricting the t,u box or a grid cell.
    donor_ratio=VD[0]*F('.043')/((VD[1]-VD[0])*(1-Z-F('.33')))
    assert donor_ratio>3 and minimum_weight>F('.16')
    loss=3*density*F('.16')
    assert density>F('.002924') and loss>F('.001403')
    def down(x):
        return F((x*10**15).__floor__(),10**15)
    print('128 rational cells; certified rounded-down box densities',
          [str(down(v)) for v in per_box],'total',str(down(density)),
          'credit loss',str(down(loss)),'minimum donor/recipient density ratio',str(donor_ratio))
    if exact:
        print('Exact Riemann lower sum',density,'exact corresponding credit bound',loss)


def exterior(packet,p,grid):
    tq=integer_root(p**18,100)
    ub=integer_root(p**352,1000)
    out={**packet}
    for role in ('donors','recipients'):
        sites=[]
        for a in packet[role]:
            if a.q>tq:
                piece='high-q'
            elif a.b>ub:
                piece='high-b'
            else:
                continue
            cell=(piece,*a.cell) if grid else (piece,)
            sites.append(replace(a,cell=cell))
        out[role]=sites
    return out


def bin_of(r):
    if at_most(r,UP):
        return 'R<=2.796'
    return 'middle' if at_most(r,REST) else 'R>2.826'


def main():
    arg=ArgumentParser(description=__doc__)
    arg.add_argument('--details',action='store_true')
    arg.add_argument('--exact',action='store_true')
    opts=arg.parse_args()
    density_certificate(opts.exact)
    flags,higher=mangoldt_sieve(10_000_000)
    sample={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    sample.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':sample,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    groups_by_bin=defaultdict(Counter)
    counts=defaultdict(Counter)
    for p in sorted(groups['all']):
        packets,widths,_=packet_sites(p,flags)
        old,_,_,_=baseline(p,flags,higher)
        for kind,h in widths.items():
            packet=packets[kind]
            J0=normalize(packet['J'],p,h)
            R=normalize(add(packet['J'],packet['T_all']),p,h)
            T0=normalize(packet['T'],p,h)
            rest_bin=bin_of(R)
            for name,adjusted,method in (
                    ('genuine',None,None),('broad',packet,'broad'),('four',packet,'2x2'),
                    ('exterior_two',exterior(packet,p,False),'2x2'),
                    ('exterior_grid',exterior(packet,p,True),'2x2')):
                if adjusted is None:
                    moves={k:0 for k in ('donors','recipients','units','distinct_changed','row_L1')}
                    star,T_all,J=T0,normalize(packet['T_all'],p,h),J0
                    du=(F(0),F(0))
                    loss=du
                else:
                    moves,v=collect(method,adjusted,p,h,old[kind,'all'])
                    star,T_all=v['T_after'],v['T_all_after']
                    J=add(J0,v['T_loss'])
                    du,loss=v['U_gain'],v['T_loss']
                    assert overlap(v['J_plus_T'],R)
                assert overlap(add(J,T_all),R)
                left=add(R,flip(star))
                assert left[1]>=J[0] and all(b-a<F(1,10**15) for a,b in (R,J,star,left))
                actual=at_most(J,UP)
                upper=at_most(left,UP)
                enough=at_least(star,TRIAL)
                simple=(rest_bin=='R<=2.796') or (rest_bin=='middle' and enough)
                assert not simple or upper
                assert not upper or actual
                outcomes=dict(actual=actual,sufficient=upper,simple_switch=simple,Tsmall=not enough,
                              small_T_yet_sufficient=not enough and upper,
                              small_T_yet_actual=not enough and actual)
                for group,ns in groups.items():
                    if p not in ns:
                        continue
                    key=group,kind,name
                    bin_ct=groups_by_bin[key,rest_bin]
                    bin_ct.update(windows=1)
                    bin_ct.update({k:int(ok) for k,ok in outcomes.items()})
                    ct=counts[key]
                    ct.update(windows=1,active=int(moves['units']>0))
                    ct.update({k:int(ok) for k,ok in outcomes.items()})
                    ct.update({k:moves[k] for k in ('donors','recipients','units','distinct_changed','row_L1')})
                    ct.update(gain_above_tol=int(not at_most(du,LIMIT)),
                              loss_above_tol=int(not at_most(loss,LIMIT)))
                if p in groups['records']|groups['large'] or (opts.details and (moves['units'] or not actual or rest_bin=='middle')):
                    print('case',p,kind,name,'h',h,'R',display(R),'J',display(J),'T*',display(star),
                          'R-T*',display(left),'U_gain',display(du),'T_loss',display(loss),
                          'donors/recipients/units',[moves[k] for k in ('donors','recipients','units')])
    for key,ct in sorted(counts.items()):
        print('summary',key,dict(ct))
        if key[0]=='all':
            for label in ('R<=2.796','middle','R>2.826'):
                print('switch',key,label,dict(groups_by_bin[key,label]))
    assert counts['all','full','genuine']['actual']==141
    assert counts['all','gap','genuine']['actual']==94
    print('Normalized score enclosure widths below 1e-15. Height exponents and cell bounds checked with integers.')


if __name__=='__main__':
    main()
