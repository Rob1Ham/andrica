# B1_63. A triple-prime term that the composite bound must retain

Fix \(z=1/6,\ v=.19,\ m=42\) and the exact B1_62 composite statistic \(J_v\). A mark is a prime factor \(p^z<q\le p^v\) of a squarefree rough site \(n\). Write \(D_m(n)=1_{\mathbb P}(n)-W_m(n)\). At a composite the local contribution to \(J_v\) is
\[
        1+Z(n)+D_m(n)-\sum_{q\ {\rm marked}}w(t_q),
        \qquad w(t)=1+2t-f_m(t).
\]
At a prime it is zero. Thus we can test the estimate using only complete factorizations of composite sites. A semiprime with a mark has just one and contributes \(f_m(t_q)>0\). Every marked triple, quartet and quintuple contributes a negative amount for sufficiently large \(p\). On a marked odd composite \(D_m\le2(5/6+o(1))^{42}\) and every mark costs at least \(1+t_q\). On a quartet \(1+Z=-K_4\le0\). For the tested \(p\ge7\) the rough exponent relative to \(n\) exceeds \(1/9\), and \(2(8/9)^{42}<1/9\) already gives the strict sign. [Divisor budget](b1_62_quarter_divisors.md) · [Missing-label error](b1_59_missing_factor.md)

The **positive** contributions of the marked sites have a uniform upper bound below \(0.105N\) eventually. Use \(f_m(t)\le t\) in the B1_55 single-prime upper sieve on \([z,v]\). Its limiting integral is at most \(2\log((5/8-z)/(5/8-v))<0.104502\). The question is how much negative contribution can be guaranteed at the *same* start as a large unmarked sum.

## A finite success that fails at almost all large prime starts

First retain every negative credit from a site carrying **at least two** marked primes. The resulting upper estimate for \(J_v\) passed the trial \(2.796N\) in 141/141 full windows. Yet its limiting coefficient at a relative-density-one set of genuine prime starts is **greater than 2.8212**, above the sufficient budget \(B(v)<2.796125\). The missing credit cannot all be assigned to sites with several small factors.

To check this, the unmarked coefficient is at least
\[
 \omega(1/v)/v-1+2\log(2(1-v))
  -(4-12v)\frac{(1-4v)^3}{144v^3(1-3v)} >2.86378 .
\]
Here the first two terms count rough composites at the higher cutoff, and the third is their semiprime weight. For unmarked quartets the least possible product of four exponents is \(v^3(1-3v)\); the simplex volume is \((1-4v)^3/6\). The maximum \(1+K_4\) is at most \(4-12v\). The nonnegative terminal debit on odd composites can be dropped in a lower estimate. Genuine marked semiprimes contribute at least \((1-(1-z)^m)\log((1-z)/(1-v))>0.028386\). For sites with \(k\ge2\) marks, bound their negative magnitude by
\[
 (2w_{\max}-1)\tbinom{k}{2}
       +2\,1_{\Omega(n)=4}\tbinom{k}{2},\qquad
 w_{\max}=1+v+v(1-z)^m .
\]
This follows by restoring the positive unit at each composite and adding back at most 2 on a quartet. The two marked labels have measure \((\log(v/z))^2/2\). Their remaining rough cofactor has continuum coefficient at most \(6(0.57)\); for a quartet use its true two-prime coefficient \(\log(s/z-1)/s\) at \(1-2v\le s\le1-2z\). The total negative credit from all multiply marked sites is therefore at most \(0.070941N\) in the normalized typical limit. The three bounds give the claimed obstruction. [Directed coefficient bounds](b1_63_marked_bounds.py) · [Typical-start theorem](b1_56_rank_rows.md)

## Exactly one small prime and two larger prime partners

A sharper test restores **all** negative credits except those from triples with exactly one mark. On such a triple \(n=qbc\) with \(q\le p^{.19}<b<c\), the lost positive magnitude is \(w(t_q)-1-D_m(n)\). Its continuum coefficient exceeds \(0.0329277\). For proof, \(D_m\le2(1-z)^m+o(1)\) and \(w(t)\ge1+t\). Fixing \(t=t_q\) leaves the genuine unordered two-prime coefficient \(\log((1-t-v)/v)/(1-t)\), hence the lower bound
\[
 (v-z)\left(1-\frac{2(1-z)^m}{z}\right)
 \frac{\log((1-2v)/v)}{1-z}.
\]
Since \(h(v)\ge2.766409\) by B1_62, the limiting sum **even with just these triples omitted** exceeds \(2.799336N\). It fails the exact budget on a relative-density-one set of prime starts. A uniform proof using this separation needs an estimate that captures some of their actual contribution.

This gives a discriminating next experiment. Write \(T\) for the magnitude on all single-mark triples. Two sufficient eventual trials are \((J_v+T)/N\le2.826\) and \(T/N\ge0.030\), each at the same start. They imply \(J_v/N\le2.796<B(v)\). For the positive lower trial one can retain only triples with \(b\le p^{.39}\). The continuum lower coefficient for that restricted sum exceeds \(0.03105\). Stopping at \(p^{3/8}\) instead yields an upper coefficient below \(0.02917\), ruling out the lower trial even at ordinary starts. In each case integrate over \(z<t<v\); for middle exponent cutoff \(\beta\) the two-prime factor is
\[
 \int_v^\beta\frac{du}{u(1-t-u)}
 =\frac{1}{1-t}\log\frac{\beta(1-t-v)}{v(1-t-\beta)} .
\]
The finite certificate integrates this positive function between directed bounds for the true marked weight. No RH or GRH enters. A positive lower bound throughout one start range remains open.

The next analytic test is to compare the true positive product sum over \(q,b,c\) with its long-interval integral at a **single** prime start, first in the newly necessary band \(3/8<\log_p b\le .39\). Hold the constraint \(p<qbc\le p+H\) in the short sum. Test the signed error of this band and of \(b\le p^{3/8}\) together against the slack above \(0.030N\), alongside the separate upper trial for \(J_v+T\). An estimate based just on counts of numbers with at most two prime factors cannot detect whether the cofactor \(bc\) has exactly two. The earlier two-mark lower sieve has insufficient level to select the remaining rough coefficient. Reopening that sieve requires an improved distribution estimate for the actual factored labels.

## Numerical checks

The 141 full windows contain 84,728 eligible squarefree incidences, with 8,607 sites carrying one mark and 297 carrying at least two. Of the single-mark sites 3,801 were positive semiprimes and 4,186 were negative triples. At \(p=9{,}000{,}000{,}001\) the unmarked contribution was \(2.795394N\), marked semiprimes added \(0.025374N\), and the single- and multiple-mark negatives subtracted \(0.076372N\) and \(0.035572N\). Omitting every negative credit failed on three full windows. Restoring only multiply marked credits passed on all 141, as did the estimate omitting only single-mark triples. On true shorter interiors both omissions gave 94 passes out of 141. The actual total agrees with the independently unfolded B1_62 divisor sum on all 282 intervals. The direct lower trial \(T/N\ge0.030\) passed on 46 full windows and 16 interiors. With \(b\le p^{3/8}\) these counts were 30 and 14, and with \(b\le p^{.39}\) they were 34 and 15. The separate upper trial \((J_v+T)/N\le2.826\) passed on 141 full windows and 95 interiors. The lower trial has substantial finite failures even though the .39 cutoff has a typical limiting coefficient above the threshold. Normalized enclosures have width below \(10^{-15}\). [Rank-by-rank numerical tests](b1_63_marked_composites.py)
