"""Continuous integral certificates for piecewise-affine Ford–Maynard weights.

All hypotheses, support conventions and the dual argument are described in
b1_16_affine_weights.md. SciPy proposes a support. Rational elimination checks it.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, groupby, islice, product
from math import ceil, factorial, prod
import argparse

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from b1_08_complete_weight import eulerian, ordered_cells
from b1_09_weight_search import exact_dual, residual_patterns
from b1_12_continuous_cells import has_refinement, partitions, inner_cells

UNIT = 216000
MASS = 10**11


@cache
def proper_subsets(k):
    return tuple(ii for size in range(1, k) for ii in combinations(range(k), size))


@cache
def splits(ii):
    return tuple((part, tuple(i for i in ii if i not in part))
                 for size in range(len(ii)+1) for part in combinations(ii, size))


def forbidden_cells(q, adjacent):
    forbidden = residual_patterns(90)[1]
    result = set()
    for key in forbidden:
        if not adjacent:
            if all(v*q % 90 and v > 3 for v in key):
                result.add(tuple(v*q//90 for v in key))
            continue
        choices = []
        for v in key:
            j, rem = divmod(v*q, 90)
            choices.append((j-1, j) if rem == 0 and v > 3 else (j,))
        result.update(tuple(sorted(t)) for t in product(*choices))
    return result


def test_points(k, q, mode):
    den = k*90
    assert UNIT % den == 0
    for total in (89,90,91):
        for js in partitions(total,k):
            xs = tuple(k*j+90-total for j in js)
            if any(x*q % den == 0 for x in xs) or not has_refinement(xs,den):
                continue
            x = tuple(v*(UNIT//den) for v in xs)
            sums = {ii: sum(x[i] for i in ii) for ii in ((), *proper_subsets(k))}
            selected = []
            for ii in proper_subsets(k):
                if 23*sums[ii] > 13*UNIT:
                    continue
                safe = mode == 'whole' or any(15*sums[t] < 7*UNIT and 345*sums[r] <= 34*UNIT
                                               for t,r in splits(ii))
                if safe or mode == 'split':
                    selected.append((ii,safe))
            yield x,tuple(v*q//UNIT for v in x),tuple(selected)


def integration_cells(k, q, mesh, mode):
    assert mesh % q == 0 and UNIT % (mesh*k) == 0
    source = iter(ordered_cells(mesh,k))
    for batch in iter(lambda: list(islice(source,30000)), []):
        low = np.array(batch,dtype=np.int64)
        h = mesh-low.sum(axis=1)
        valid = inner_cells(low,h,mesh)
        ranges = {(): (0,0)}
        active = {}
        for ii in proper_subsets(k):
            size = len(ii)
            left = low[:,ii].sum(axis=1)
            lb = left+np.maximum(0,h-(k-size))
            ub = left+np.minimum(size,h)
            ranges[ii] = lb,ub
            active[ii] = 23*ub <= 13*mesh
            valid &= active[ii] | (23*lb >= 13*mesh)
        safe_masks = {}
        if mode != 'whole':
            for ii in proper_subsets(k):
                sure = np.zeros(len(h),bool)
                possible = sure.copy()
                for t,r in splits(ii):
                    sure |= (15*ranges[t][1] <= 7*mesh) & (345*ranges[r][1] <= 34*mesh)
                    possible |= (15*ranges[t][0] < 7*mesh) & (345*ranges[r][0] < 34*mesh)
                valid &= ~active[ii] | sure | ~possible
                safe_masks[ii] = sure
        for j in np.flatnonzero(valid):
            lower = tuple(map(int,low[j]))
            height = int(h[j])
            ties = prod(factorial(len(list(g))) for _,g in groupby(lower))
            den = prod(v+1 for v in lower)*factorial(k-1)*ties
            weight = MASS*mesh*eulerian(k-1,height-1)//den
            selected = []
            for ii in proper_subsets(k):
                if active[ii][j]:
                    safe = mode == 'whole' or bool(safe_masks[ii][j])
                    if safe or mode == 'split':
                        selected.append((ii,safe))
            centroid = tuple((k*v+height)*(UNIT//(mesh*k)) for v in lower)
            yield centroid,tuple(v*q//mesh for v in lower),tuple(selected),weight


def certify(q, mode, mesh4, add_extremes):
    banned = forbidden_cells(q,adjacent=(mode == 'split'))
    columns, groups = {}, {}
    rows, masses = [], []

    def row_at(x,bins,selected):
        row = Counter()
        for ii,safe in selected:
            base = tuple(bins[i] for i in ii)
            if base in banned and (mode == 'whole' or not safe):
                continue
            key = (base,safe)
            j = columns.setdefault((key,-1),len(columns))
            row[j] += 1
            for i in ii:
                j = columns.setdefault((key,bins[i]),len(columns))
                row[j] += x[i]*q-bins[i]*UNIT
        return {j:v for j,v in row.items() if v}

    for k in (3,4,5,6):
        for x,bins,selected in test_points(k,q,mode):
            rows.append(row_at(x,bins,selected))
            masses.append(0)
    point_count = len(rows)
    for k,mesh in ((2,900),(3,900),(4,mesh4)):
        for x,bins,selected,weight in integration_cells(k,q,mesh,mode):
            row = row_at(x,bins,selected)
            signature = (bins,selected)
            if signature not in groups:
                groups[signature] = [0,Counter(),[x]*k,[x]*k]
            group = groups[signature]
            group[0] += weight
            for j,v in row.items():
                group[1][j] += weight*v
            if add_extremes:
                for i in range(k):
                    if x[i] < group[2][i][i]:
                        group[2][i] = x
                    if x[i] > group[3][i][i]:
                        group[3][i] = x
    for (bins,selected),(weight,values,mins,maxs) in groups.items():
        if add_extremes:
            for x in sorted(set(mins+maxs)):
                rows.append(row_at(x,bins,selected))
                masses.append(0)
        rows.append({j:Fraction(v,weight) for j,v in values.items()})
        masses.append(Fraction(weight,MASS))
    target = [Fraction(0)]*len(columns)
    for row,weight in zip(rows,masses):
        if weight:
            for j,v in row.items():
                target[j] += weight*v
    A = csr_matrix(([float(v) for row in rows for v in row.values()],
                    [j for row in rows for j in row],
                    [0,*np.cumsum([len(row) for row in rows])]),
                   shape=(len(rows),len(columns)))
    scales = [1 if slope == -1 else 1/UNIT for key,slope in columns]
    res = linprog(-np.array(target,float)*scales, A_ub=A.multiply(scales).tocsr(),
                  b_ub=-np.ones(len(rows)),bounds=(None,None),
                  options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    assert res.success, res.message
    dual,active = exact_dual(rows,target,res.ineqlin.marginals)
    cap = 1+sum(masses)-dual
    print(q,mode,'rational points',point_count,'groups',len(groups),'rows',len(rows),
          'variables',len(columns),'dual entries',active,'cap (upper billionths)',
          ceil(cap*10**9),flush=True)
    return cap


if __name__ == '__main__':
    cases = {'whole30': (30,'whole',180,False,-34026709),
             'safe45': (45,'safe',360,False,-91337070),
             'split90': (90,'split',360,True,-41920947)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case',choices=tuple(cases)+('all',),default='all',nargs='?')
    case = parser.parse_args().case
    for name,args in cases.items():
        if case in ('all',name):
            assert ceil(certify(*args[:4])*10**9) <= args[4]
