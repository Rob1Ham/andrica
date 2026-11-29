# B1_22. Can one exceptional gap force too many high short windows?

**A failed Andrica window would force two disjoint groups of weighted composites to be unusually dense, for many consecutive starts.** The shorter-window sieve below gives a threshold of **2.818** for each flank in units of its length divided by the logarithm of its start. For the actual factor weights, the number of such pairs at the prescribed separation is $O_\varepsilon(X^{183/260+\varepsilon})$. One failed gap forces about $X^{1/2}/4$ pairs. The upper bound still permits an isolated failure. These are unconditional paper deductions. The analytic statements have no effective onset or Lean declaration.

## What is counted

Use $p\in[X,2X)$ prime, $h=\lfloor\sqrt X\rfloor$, $s=\lfloor3h/4\rfloor$. For a start $u$, length $L$, and endpoint $y=u+L$, take integers $n\in(u,y]$ whose least prime factor exceeds $y^{1/6}$. In $K_{*,L}(u)$ count a semiprime, including a square, if its smaller factor $q$ satisfies $u^{.17}<q\le u^{.499}$. Count a triple or quartet at full weight if a prime repeats. Otherwise subtract from one the sum, over its unordered pairs of prime factors $q,r$, of $\lfloor100 W_n(qr)\rfloor/100$, where $W_n(d)=(0.43-\log_n d)_+/0.30$. Factor counts include multiplicity. Each retained weight is in $[0,1]$. Write $E_L(T)=\{u\in[X,3X]\cap\mathbb Z : K_{*,L}(u)\log u/L\ge T\}$. [Original definition and credit proof](b1_19_weighted_quintuples.md)

Failure leaves $(p,p+2h]$ prime-free. For every integer $p\le u\le p+h-s$, the length-$h$ windows at $u,u+s$ and the length-$s$ windows at $u,u+h$ are all empty. The latter occupy the two **disjoint flanks** of the first pair. Thus, eventually, a failed gap forces at least $F=h+1-s$ pairs in each test. It forces all $F$ positions in the particular block starting at $p$. High pairs elsewhere in the shell need not form such a run. [Original cluster question and pilot](../ANDRICA_RESEARCH_AUDIT_2026-11-28.md#2-use-the-cluster-of-deficits-forced-by-a-single-bad-gap)

## Uniform short-window sieve

The following estimates are uniform for $X\le u\le 3X+O(h)$ and $c\sqrt X\le L\le C\sqrt X$ with fixed $0<c<C$. In particular they apply to $h,s$ and $h-s$ at arbitrary integer starts. Use $R_j$ for the count with least prime factor above $y^{1/j}$. Define $\bar f(z)=z f(z)/(2e^\gamma)$, $\bar F(z)=z F(z)/(2e^\gamma)$ from the dimension-one linear sieve.

Fix an integer $k\ge8$ first. The level $y^{1/2-\eta}$ for the interval gives $R_k$ lower and upper coefficients approaching $4\bar f(k/2)$ and $4\bar F(k/2)$ as $\eta\downarrow0$, since each multiple count differs from $L/d$ by at most one. In $R_k-R_6$ designate the unique least prime $q$ and require its cofactor to have no prime below $q$. This convention includes repeated $q$. Write $t=\log_y q\in[1/k,1/6]$.

On a fixed narrow $t$-slab pool all its genuine primes before taking the absolute multiple-count error for each cofactor divisor $d$. If $v=\log_y d$ and $t+v\ge1/2$, B1_21's dyadic Robert–Sargos estimate applies with $q$ distinguished whenever $2(t+v)-1<t<3/2-2(t+v)$ and $t+v<3/4$. In our range the cofactor level $v<(1-t)/2$ satisfies these with a fixed power loss at the boundary. For $t+v$ bounded below $1/2$ the trivial floor error suffices, and the strict dyadic estimate covers a neighborhood of $1/2$. In the discrepancy one can choose the coefficient on each squarefree $d$ to be the sign of the *pooled* error. This proves the absolute level-of-distribution hypothesis for the nonnegative cofactor sequence of size $L\sum_q 1/q$. The argument in B1_21 uses Fourier height comparable to $y^\eta\max(1,qd/L)$ on dyadic blocks and integrates the phase derivative over the actual two endpoints. Changing $L/\sqrt u$ within a compact positive range preserves the power saving. The proof uses no primality assumption on $u$. [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf) · [Discrepancy and boundary estimates](b1_21_joint_semiprime.md#the-common-discrepancy-estimate)

For the upper switch, sieve the cofactor at the lower end of the $q$-slab. For the lower switch, sieve at the upper end. A change between strict and weak inequalities at a single boundary prime in the cofactor costs at most $O(\sum_q (L/(qz)+1))=o(L/\log X)$ per fixed slab with boundary $z\asymp X^a$, $a>0$. Choose a level below the infimum on the slab. Apply the linear sieve, then prime partial summation, first fixing slab widths and exponent losses as $X\to\infty$. Refining these gives an upper switching coefficient $4\int_{1/k}^{1/6}\bar F((1-t)/(2t))\,dt/[t(1-t)]$ and the lower one with $\bar f$. The constant 4 includes Mertens' product. [Linear-sieve equations (4)–(5), Definition 2.4 and Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3)

The change $z=(1-t)/(2t)$ gives $dt/[t(1-t)]=-dz/z$. Since $\bar f'(z+1)=\bar F(z)/z$ and $\bar F'(z+1)=\bar f(z)/z$ here, subtracting the switches gives lower and upper coefficients, respectively,
$$4[\bar f(7/2)-\bar f((k+1)/2)+\bar f(k/2)],\qquad
4[\bar F(7/2)-\bar F((k+1)/2)+\bar F(k/2)].$$
Now let $k\to\infty$. The two increments tend to $e^{-\gamma}/4$ by the differential equations and $f(z),F(z)\to1$. Every prior use of exponential-sum cancellation had **fixed** $k$. Thus the normalized $R_6$ has uniform liminf at least $R_-$ and limsup at most $R_+$, where
$$R_- = 4\log(5/2)-e^{-\gamma}=3.10370344\ldots,\qquad
R_+ = 4\left(1+\int_2^{5/2}\frac{\log(w-1)}w\,dw\right)-e^{-\gamma}=3.62498169\ldots.$$
The script certifies $R_->3.1035$ and $R_+<3.626$ using integer log enclosures, right-endpoint rectangles, and $H_n-\log(n+1)<\gamma<H_n-\log(n+1/2)$. [Iwaniec, Rosser's sieve, Theorem 1](https://doi.org/10.4064/aa-36-2-171-202) · [Arithmetic certificate](b1_22_mixed_tail.py)

Three debits recover precisely $K_*$ from the rough count.

- The B1_21 marked-pair argument bounds all five-factor integers and the paid portion of triples and quartets by $0.0617414961681+o(1)$ in normalized units. Its level uses the same endpoint discrepancy just verified. The repeated-factor quintuple error $O(X^{1/3})$ remains negligible. [Marked-pair derivation](b1_21_joint_semiprime.md#reprice-two-terms-in-the-whole-window)
- For smaller semiprime factors between $y^{1/6}$ and $u^{.17}$, the pooled cofactor Selberg square can use radius squared just below $y^{(1-t)/2}$. Every prime cofactor exceeds the radius. Its upper coefficient is $4\int_{1/6}^{.17}dt/[t(1-t)]=4\log(85/83)$. Freezing the lower and upper cutoffs at different bases changes the limiting integration endpoints by $o(1)$.
- For the balanced semiprimes $q>u^{.499}$ retain the two-coordinate lattice estimate. Its area is $L\log(Q_2/Q_1)/(ab)$ per divisibility pair. The uniform total error for radius $R=u^\rho$, $\rho<1/8$, is $u^{o(1)}(u^{1/3}R^{4/3}+R^2(1+u^{.001}))=o(L/\log u)$. Indeed the two width terms per divisor pair are $O(L/(bQ)+LQ/(au))=O(1+u^{.001})$. The Selberg main term scales with the actual $L$. Taking $\rho\uparrow1/8$ still costs at most $0.128$. [Lattice and area proof](b1_18_balanced_semiprimes.md)

Consequently
$$\pi(u+L)-\pi(u)\ \ge\ (B-o(1))L/\log u-K_{*,L}(u),\qquad
 B=R_--0.0617414961681-4\log(85/83)-0.128=2.81871935\ldots.$$
This proves the originally requested **2.39** necessary condition and the strengthened **2.818** condition for every sufficiently large empty window of these widths. The new coefficient comes from the shorter-window argument itself.

## What the common quarter can contribute

Split at $u+s$ and $u+h$. If both parent windows are in $E_h(2.818)$, each parent's common contribution is bounded by its rough count. Frozen at the smaller of the two cutoffs, the upper coefficient on the common segment is at most $R_+$. Replacing a segment's natural endpoint with a parent's $O(h)$-distant endpoint crosses at most one prime near $X^{1/6}$ for large $X$, at cost $O(h/X^{1/6}+1)$. The cutoffs at $u^{.17}$ and $u^{.499}$ have the same local property. The cent credit of a given integer depends only on its factors. Thus both separate flanks have normalized lower coefficient at least $(2.818-R_+/4)/(3/4)>2.548$ in their own length units. The B1_19 long-reference coefficient for $K_*$ is below $2.320067$. A concentrated common segment alone cannot explain a pair at the strengthened threshold against ordinary flanks. Under a genuine bad gap each flank is itself empty, which forces the full 2.818 on each.

There is a pointwise saving even before looking for correlations. Across the disjoint flanks take one positive residual integer from each. A common prime divisor must satisfy $z\ll q\le 2h$ with $z\asymp X^{1/6}$. Summing over all such integers $q$ gives at most $O(h^2/z+h\log h+h)=o(h^2/\log^A X)$ noncoprime pairs for each fixed $A$. Each summand has weight at most one. A bad gap therefore requires essentially the entire cross product of its two weighted counts on **coprime** integers. They can still be arithmetically correlated.

## A proved upper bound for the pair count

Each positive residual integer is composite. Consequently $K_{*,L}(u)+\pi(u+L)-\pi(u)\le R_6$ for large $u$. The upper sieve gives a converse of quantitative use: membership in $E_L(2.818)$ forces an actual prime count below $0.81L/\log u$ for large $X$. Positive higher prime powers contribute $O(\log^2 X)$ to the von Mangoldt sum on such an interval. For each exponent $j\ge2$ consecutive $j$th powers near $X$ are spaced by $\gg\sqrt X$, and $j=O(\log X)$. Thus the corresponding Mangoldt sum is at most $0.82L$.

To apply an exceptional PNT stated for widths $v^\theta$, fix $\theta=1/2-\eta$ with $\eta>0$. For each low interval integrate the mass on $(v,v+v^\theta]$ over the starts $v$ for which it lies inside $(u,u+L]$. These starts have measure $L-o(L)$. Each integer in the long interval appears for at most $(1+o(1))u^\theta$ of those starts and $v^\theta=(1+o(1))u^\theta$. Positivity forces a fixed positive proportion of the starts to have Mangoldt mass at most $0.9v^\theta$. Summing over integer $u$, each exceptional real $v$ can be counted at most $L+1$ times. The fixed-width integer count is therefore bounded by a constant times the published exceptional measure, using a bounded number of dyadic intervals.

Gafni–Tao Theorem 1.3 and their Tables 1–2 give $\limsup_{\eta\downarrow0}\mu(1/2-\eta)\le183/260$. In the exponent calculation $\sigma\ge0.79$ is excluded by Table 1 for sufficiently small $\eta$ and fixed slack. On $[1/2,0.79]$ the Table 2 entries give $4\sigma-3+\tfrac12(1-\sigma)A^*(\sigma)\le183/260$. The perturbation for $\eta>0$ is $O(\eta)$. The low-zero range costs at most $1-\theta$. Fixing $\eta$ sufficiently small for each requested $\varepsilon$ gives, for each prescribed separation, **$O_\varepsilon(X^{183/260+\varepsilon})$ simultaneous high pairs**. The proof uses the marginal deficit at one of the flanks. The constant and exponent do not claim a gain from having a second flank. The same exponent holds for any fixed threshold strictly exceeding $R_+-1$. [Gafni–Tao, Definition 1.1 and Theorem 1.3](https://arxiv.org/html/2505.24017v1) · [Rational check of the published tables](b1_22_density_exponent.py)

Järviniemi's $O_\varepsilon(X^{0.57+\varepsilon})$ estimate concerns total lengths of large **prime gaps**. High residuals can contain primes, so that estimate has a different domain. The proven high-pair exponent exceeds $1/2$ by $53/260$. [Järviniemi, Theorem 1.1](https://arxiv.org/abs/2212.10965)

## The remaining estimate on the actual factors

Stationary coefficients make the missing correlation precise. Freeze the three cutoffs at powers of $X$ throughout the shell and call the single-integer weight $a_X(n)$. Use the same cent thresholds $1,\ldots,32$ per pair and clip the residual at zero. This agrees with the defined weights away from cutoff changes. Replacing moving cutoffs with frozen ones costs $O(L/\log^2 X)$ uniformly. An affected smaller prime is in a bounded-ratio shell about one of $X^{1/6},X^{.17},X^{.499}$, with prime reciprocal sum $O(1/\log X)$ by Chebyshev. For a semiprime cutoff its cofactor is prime, and interval Brun–Titchmarsh costs $O(L/(q\log X))$ per $q$, including $q\asymp X^{.499}$ where $L/q\gg X^{.001}$. At the rough cutoff its cofactor is at least $X^{1/6}$-rough. A Selberg square of radius $X^{1/16}$ costs $O(L/(q\log X)+X^{1/8+o(1)})$; summed floor errors are $O(X^{7/24+o(1)})$. The same argument freezes the raw rough count. Using $\log X$ in place of $\log u$ changes a normalized rate by $o(1)$.

Put $b_u=((\log X/s)\sum_{u<n\le u+s}a_X(n)-2.70)_+$. A bad gap forces $b_u,b_{u+h}\ge0.11$ at $F$ consecutive starts, with slack from 2.818. A sufficient strict bound is
$$M_X=\sum_{X\le u\le3X-h} b_u^2 b_{u+h}^2 < (h+1-s)(0.11)^4.$$
The clipping level is above the long reference and above $R_+-1$. Hence $b_u>0$ already forces a fixed prime deficit by freezing, and $b_u=O(1)$. The preceding exceptional-set bound proves $M_X\ll_\varepsilon X^{183/260+\varepsilon}$. A cluster of the critical length still fits inside that estimate.

There is freedom in the separation. With $h\le d\le\lfloor9h/8\rfloor$, an empty $(p,p+2h]$ forces $2h-s-d+1$ pairs of disjoint high flanks at shift $d$. Summing gives $(3/128+o(1))h^2$ across this band of shifts. An upper bound smaller than this exact sum, or a single shift below its individual forced count, would suffice. For scale, squaring the proved marginal count and averaging across order $X$ possible shifts gives an average $O_\varepsilon(X^{53/130+\varepsilon})$, below $X^{1/2}$. The needed shifts lie within order $\sqrt X$ of each other. One must show that actual high-flank pairs do not concentrate there. The specified aggregate over those shifts and the clipped moment above are two targets for a genuinely joint estimate.

One can restrict a frequency-domain attempt to an explicit range. Periodize the zero-extended $a_X$ on a circle of $N=8X$ integer sites for integral dyadic $X$. Write $A(u)=\sum_{j=1}^s a_X(u+j)$ and $e_N(t)=\exp(2\pi i t/N)$. Smooth $A$ with the nonnegative discrete Fejér kernel $P_M(j)=|\sum_{r=0}^{M-1} e_N(rj)|^2/(NM)$, $M=\lceil(N/h)\log^3 X\rceil$. It has mass one for large $X$. If $|j|_N$ is distance to zero on the circle, then $|A(u+j)-A(u)|\le2|j|_N$. Summing $|j|_N P_M(j)$ using $P_M(j)\ll\min(M/N,N/(M|j|_N^2))$ gives uniform smoothing error $O((N/M)\log N)=O(h/\log^2 X)$. The smoothed sum has only $|k|<M$ Fourier modes, with coefficients $(1-|k|/M)\widehat a_X(k)\sum_{j=1}^s e_N(kj)/N$. The slack from 2.818 to 2.81 thus also permits the fixed-shift moment **constructed from the smoothed counts** as a sufficient target. This transfers the forced event pointwise. An error bound for the full sum of moments would require additional control over all sites. For $|k|/N\le1/(16h)$, $\Re e_N(kd)\ge\cos(9\pi/64)>0$ across the whole lag band. A proof that uses translation alone to cancel those modes would miss this positive contribution.

## Gate −1. A concentrated block on genuine rough support

The implication tested is whether rough support, weights between zero and one, the marginal exceptional-set exponent and ordinary full-shell fixed-order correlation estimates suffice to exclude one local run. Keep $a_X$ everywhere except on one interval $(p,p+2h]$ inside the shell. There assign weight one to every actual integer with least prime above $X^{1/6}$, and zero to the rest. The lower bound $R_->3.1035$, with global freezing, gives the planted sequence more than 2.818 in every interior flank eventually. It leaves the support restriction, cent granularity and the rough upper bounds intact. At most $O(h/\log X)$ integer weights change by the rough upper bound, and at most $O(h)$ window starts are affected. The marginal bound of order $X^{183/260+\varepsilon}$ survives. For any fixed list of $j$ translations, its raw product sum over the shell changes by at most $j$ times the number of altered weights, uniformly in the translations. Thus global estimates specified only to additive accuracy larger than that perturbation can admit a planted cluster when they have that much slack. The model violates the actual composite and cent-credit assignment on the block. Its high flanks need not have a deficit of actual primes. It tests the stated information loss, and gives no counterexample for the genuine sequence. Simply multiplying marginal probabilities cannot settle the fixed-shift question. [Planted-block and clipped-moment verifier](b1_22_mixed_tail.py)

## Gate 0. Range, predicates and failures

The moving-cutoff verifier includes every integer start in $[X,3X]$ on $X=2^k$, $2\le k\le23$, followed by the prespecified $X=2^{24}$ holdout. There are **67,108,879 scale/start cases** with overlaps between scales. Each of the 664,414 required prime anchors (all primes from $10^3$ to $10^7$ plus the nine prescribed records, deduplicated) is assigned the single scale $X\le p<2X$. We test the high residuals directly regardless of whether a window has primes. A pair is counted when both starts lie in $[X,3X]$. The local criterion fails if all $h+1-s$ positions from an anchor are paired. Integer powers determine roughness, semiprime membership and credits. Logarithm enclosures of width $10^{-18}$ decide the normalized thresholds, including equality conventions. Independent factorization checks the short, common and flank counts at all nine record starts, at the five smallest scales, and at the two stated roughness cutoffs. [Complete verifier and per-scale output command](b1_22_cluster_gate.py)

| Width, separation | Threshold | High starts | Pairs over all scales | Scales where shell-wide strict criterion fails | Required prime anchors where local criterion fails |
| --- | ---: | ---: | ---: | --- | ---: |
| $h,s$ (overlap) | 2.39 | 8,287 | 139 | 8, 16, 32, 128, 4,096 | 0 |
| $s,h$ (disjoint) | 2.39 | 23,121 | 333 | 8, 16, 32, 256, 4,096, 524,288 | 0 |
| $h,s$ | 2.748 | 28 | 7 | 32 | 0 |
| $s,h$ | 2.748 | 59 | 6 | 8 | 0 |
| $h,s$ | 2.818 | 18 | 6 | 32 | 0 |
| $s,h$ | 2.818 | 49 | 6 | 8 | 0 |

At $X=4096$ there were 40 overlapping pairs at 2.39. A failure would force 17 consecutive pairs locally, whereas the largest local count at any candidate anchor was 4. At $u=5907$ the left, common and right contributions are 12, 6 and 12. Both whole windows exceed 2.44, while both disjoint flanks are below 2.174. At $X=2^{22}$, $u=4{,}824{,}760$, the same common segment contributes 76.47 and 72.97 under the two parent cutoffs. Both examples show why the common segment needs its own accounting.

At 2.818 both fixed-shift pair counts were zero on every tested scale $X\ge64$. The test summed across $h\le d\le\lfloor9h/8\rfloor$ found six disjoint pairs in total. Only $X=8$ failed the shell-wide strict criterion (three observed, two forced). The $2^{24}$ holdout, with 33,554,433 starts, had zero high starts even at 2.39. At the stronger threshold a bad gap there would force **1,025** pairs at lag $h$ and **394,497** pairs summed over the 513 lags. These are finite tests of an eventual estimate.

A separate script computes the actual clipped moment using *frozen* weights and $\log X$ on four scales, with exact rational enclosures. Write “cost” for $(h+1-s)(0.11)^4$. Take the first prime $p\ge3X/2$ as the planted anchor on each scale. The real moment is evaluated across all admissible starts. The planted moment in the table uses just the forced starts, hence gives a lower bound on the full synthetic moment.

| $X$ | Real $M_X$/cost | Changed integer weights | Planted pairs at 2.81 / forced | Planted moment/cost, rounded |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 0 | 17 | 0 / 17 | 0.190 |
| 65,536 | 0 | 58 | 65 / 65 | 29.995 |
| 1,048,576 | 0 | 171 | 257 / 257 | 330.408 |
| 4,194,304 | 0 | 348 | 513 / 513 | 312.456 |

**Decision.** The all-start short-window transfer, overlap bound, and exceptional-set upper bound are established on paper. The current proof stops at the joint concentration estimate on separations of order $\sqrt X$. The gate results give no effective onset. A next attempt should use the actual factor labels or the prime-deficit condition across both flanks to improve the fixed-shift or short-lag sum. An average over all macroscopic shifts, or another single-flank bound of the same exponent, still allows the exhibited concentration.

Reproduce from the repository root with Python 3.14, NumPy and SymPy.

```sh
python3.14 -uB research/scratch/b1_22_cluster_gate.py
python3.14 -uB research/scratch/b1_22_mixed_tail.py
python3.14 -B research/scratch/b1_22_density_exponent.py
```
