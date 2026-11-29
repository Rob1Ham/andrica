# B1_42. The exceptional set seen by reciprocal cofactors

In a dyadic block \(J\le j<2J,\ J\asymp p^v\), the proper cofactor rows in B1_41 sample prime counts near \(x_j=p/j\), with width \(h_j=H/j\), \(H=1+\lfloor2\sqrt p\rfloor\). This is a highly specific sample: all the relative widths \(h_j/x_j\) are identical. We test whether a bound on the measure of exceptional prime intervals controls this sample at every starting prime, and what changes when the actual locations enter the explicit formula. The results below are unconditional paper deductions. [Remaining cofactor sum](b1_41_prime_divisor_cutoff.md)

## The measure required by the sample

For \(0<v<1/2\), put \(X=p/J\), \(t=(1/2-v)/(1-v)\). Then \(h_j\asymp X^t\), the sample spacing is \(\asymp p/J^2\gg h_j\), and \(J h_j\asymp H\asymp X^{1-t}\). An exceptional set that contains a neighborhood of radius \(H/(16j)\) around every \(x_j\) has measure asymptotic to \((\log2)H/8\): the neighborhoods are disjoint for sufficiently large \(p\). Its relative measure at scale \(X\) tends to zero. Thus an upper bound of order \(X^{1-t}\), even without a power loss, permits *every* one of these positions to be exceptional. This is a set of real numbers at the actual reciprocal positions, with no claim that its points are arithmetic exceptions.

For a true fixed relative prime-count deficit or excess, a perturbation in the start by a sufficiently small constant times \(h_j\) retains, for example, half the discrepancy. Indeed the two endpoint strips then have lengths \(O(\eta h_j)\). Brun–Titchmarsh bounds their prime log mass by \(O_t(\eta h_j)\) for fixed \(\eta>0\), and higher powers contribute \(O(\log^2 X)\) as \(t<1/2\). Here the length changes proportionally to the start in using a common relative width. This explains why even the favorable estimate from disjoint neighborhoods needs exceptional measure \(o(H)\) to rule out a positive fraction of bad rows. Absolute mean error \(o(H/\log^C p)\) may require stronger quantitative bounds still.

Gafni–Tao's Theorem 1.3 gives an explicit upper-bound formula for the exceptional-set exponent \(\mu(t)\). The \(\sigma=1/2\) term has \(A(1/2)=2,\ A^*(1/2)=6\), from the ordinary zero count and additive energy. The latter follows also by distributing zero pairs into unit bins and applying Cauchy–Schwarz for the lower bound; the local zero count is \(O(\log T)\) for the upper bound. For \(t\le1/2\) the term is eligible and the two exponents in their minimum are \(1-t\) and \(2-3t\). The published formula therefore cannot give a strict improvement over \(1-t\) in this range. This is a limitation of the bound on \(\mu\). There is no lower estimate here on the measure of genuine exceptional intervals. Their proof uses the fixed-relative-width version of the explicit formula. [Gafni–Tao, Theorem 1.3 and §2](https://arxiv.org/html/2505.24017v1#S2)

## What using the genuine reciprocal locations removes

For \(3/8\le v\le 41/100\), consider the unweighted cofactor sum
\[
 R(u_1,u_2)=\sum_{J\le j<2J}
 \big[\psi(u_2/j)-\psi(u_1/j)-(u_2-u_1)/j\big],
 \qquad p\le u_1\le u_2\le p+H ,
\]
where \(\psi(x)=\sum_{n\le x}\Lambda(n)\). Fix any \(0<\delta<1/4\). Up to a uniform \(o(H)\), its explicit formula needs only zeros with
\[
 J\le|\Im\rho|\le T,\qquad 1/2-\delta<\Re\rho<4/5,
 \qquad T\asymp\sqrt p\,(\log p)^6.                             \tag{1}
\]
This removes part of the actual sum on a range of \(j\) overlapping the unresolved cutoff near \(p^{2/5}\). It bounds the combined contributions from **all** excluded zeros using the reciprocal coefficients; it assumes neither RH nor GRH. The retained sum can still be of order \(H\) under the estimates below.

The truncated explicit formula has factor
\[
 K(\rho)D_J(\rho),\quad K(\rho)=\frac{u_2^\rho-u_1^\rho}{\rho},
 \qquad D_J(\rho)=\sum_{J\le j<2J}j^{-\rho}.
\]
Indeed \(j^{-\rho}\) factors out at both endpoints. The sign for \(\psi(x)-x\) is negative. The truncation error at the two endpoints summed over \(j\) is \(O(p\log^2p/T+J\log^2p)=o(H)\); the second term accommodates sharp endpoint and prime-power hits. One can choose a common admissible height in \([T,T+1]\) under the usual contour convention. Throughout,
\(\lvert K(\beta+i\gamma)\rvert\ll H p^{\beta-1}\), by integration in the real endpoint. The same reduction applies to each of the at most two component intervals of a partner semicircle and then to their weighted sum, with error \(o(WH)\). Replacing \(\Lambda\) by the prime-only log weights in the dyadic rows costs \(O(J\log^2p)\) per physical interval by the spacing of higher powers. The argument uses all integer \(j\) in the block. It yields no bound for an arbitrary reweighting of the individual \(j\). [Truncated explicit formula](https://arxiv.org/html/2505.24017v1#S2)

**Lower ordinates.** For \(1\le|\gamma|\le J\), the first derivative of \(-\gamma\log u/(2\pi)\) is monotone and has magnitude between \(|\gamma|/(4\pi J)\) and \(1/(2\pi)\) on \([J,2J]\). The first derivative estimate and partial summation give
\[
 |D_J(\rho)|\ll J^{1-\beta}/|\gamma|.
\]
On each dyadic ordinate interval \([G,2G]\) the \(O(G\log(2G))\) zero count cancels the denominator to logarithmic precision. The Vinogradov–Korobov zero-free region supplies \((p/J)^{\beta-1}\ll\exp[-c(\log p)^{1/3}/(\log\log p)^{1/3}]\) for all the zeros here. Bounded ordinates are covered by a fixed zero-free strip on compact sets. The total is \(o(H)\). [Zero-free region](https://ford126.web.illinois.edu/wwwpapers/zeros.pdf)

**Higher ordinates, \(\beta\ge4/5\).** Write \(G\asymp p^\tau\) with \(J/2\le G\le T\). The second derivative estimate on every subinterval of the cofactor block, followed by partial summation, gives
\[
 |D_J(\rho)|\ll J^{-\beta}\big(G^{1/2}+JG^{-1/2}\big).
\]
Use the classical zero-density exponent \(12/5\), so the number with \(\beta\ge b\), \(G\le|\gamma|\le2G\), is \(\ll_\epsilon G^{(12/5)(1-b)+\epsilon}\) for fixed \(b\). Subdivide \([4/5,1]\) into fixed intervals of width at most \(0.001\). Before that binning loss, the exponent of the absolute zero sum relative to \(H\) is at most
\[
 ((12/5)\tau-1+v)(1-b)+\max(\tau/2-v,-\tau/2).
\]
For \(3/8\le v\le0.41,\ v-o(1)\le\tau\le1/2+o(1)\), \(4/5\le b\le1\), the limsup of this exponent is at most \(-0.01\). Each branch is affine in each variable separately; alternatively bound on the larger box \(3/8\le\tau\le1/2\). The loss from using \(b\) for the count and \(b+0.001\) for the magnitude is at most 0.001. Thus this group contributes \(O(Hp^{-0.007})\), with slack for fixed small exponent losses and logarithms. [Zero counts and the classical density estimate](https://arxiv.org/html/2505.24017v1#S1.SS1)

**Higher ordinates, \(\beta\le1/2-\delta\).** For fixed \(b\le1/2\) the sum over zeros in a height block \(G\ge J/2\) of the squared modulus of \(\sum_{J\le j<y}j^{-b-i\gamma}\), maximized over \(y\le2J\) inside each summand, is
\[
 \ll (G+J)J^{1-2b}\log^{O(1)}p .
\]
To check it, bound the supremum on each unit time interval by the integrals of the squared polynomial and its squared derivative on an enlarged interval. Each contains \(O(\log p)\) ordinates counted with multiplicity. Apply the ordinary Dirichlet-polynomial mean-square bound to each index block and its derivative. Decompose each prefix of the indices into at most one dyadic subblock per scale, use Cauchy–Schwarz, then sum the coefficient energies over disjoint subblocks at each scale. This adds only logarithms and proves the displayed maximal estimate. For \(\beta\in[b,b+\eta]\), summation by parts with \(j^{-(\beta-b)}\) gives the same estimate for the varying real parts. Cauchy–Schwarz and the zero count \(O(G\log p)\) bound the sum of absolute values by \(GJ^{1/2-b}\log^{O(1)}p\). After multiplication by \(p^{b+\eta-1}\), the worst exponent relative to \(H\) is \((1-v)(b-1/2)+\eta+o(1)\). Taking a fixed mesh \(\eta<\delta/10\) proves a power saving for the claimed group. The repository's shifted mean-square theorem allows the derivative coefficients and each zero-padded dyadic subblock. [Mean-square theorem](../../Andrica/DirichletPolyMVT.lean)

The same calculation at an arbitrary height exponent \(\tau=\log_p G\) yields \(\tau-1/2+(1-v)(b-1/2)\) before the small real-part binning loss. Every box where this is strictly negative with fixed slack can be discarded too. For example, \(\beta\le0.51,\ G\le p^{0.48}\) contributes a power saving throughout the stated cofactor range (combine the first-derivative estimate below \(J\)). In particular at \(\beta=1/2\), every \(G\le p^{1/2-\kappa}\), \(\kappa>0\) fixed and \(G\ge J/2\), gives a power saving. [Exact exponent checks](b1_41_exponent_bounds.py)

At \(\beta=1/2,\ G\asymp\sqrt p\), this last estimate reaches exponent zero for every \(v\). Replacing the true phase by arbitrary bounded coefficients is also invalid: twisting each coefficient by \(j^{i\gamma_0}\) aligns the whole sum at \(\gamma_0\). The earlier B6 zero model is not needed for this test. No model of the actual zeta zeros is asserted. The next spectral task would need cancellation in the signed contribution from (1) or nontrivial information about how the actual zero ordinates sample \(D_J\). Simply taking the absolute mean-square bound again gives the same exponent.

## Measurements on the actual reciprocal intervals

The verifier takes \(J=\lfloor p^v\rfloor\) at \(v=3/10,3/8,2/5\), at all nine required records and the additional prime starts \(10{,}000{,}019,\ 1{,}300{,}000{,}003,\ 9{,}000{,}000{,}001\). It measures \(\psi((p+H)/j)-\psi(p/j)\) against \(H/j\). Two independent enumerations, first by prime powers in the row and then by factoring each original site, agree throughout. Of 26,817 block-labelled rows, 9,472 fell at least 25% below the reference and 8,941 rose at least 25% above. The remaining 8,404 were within those thresholds. There were 6,544 rows of zero mass and 138 occurrences of higher powers across 131 rows. The normalized log enclosures have width below \(10^{-18}\). [Reproducible gate](b1_42_reciprocal_sample.py)

| \(p=9{,}000{,}000{,}001\) | \(J\) | At least 25% below | At least 25% above | Measure of all neighborhoods divided by \(p/(2J)\) |
| --- | ---: | ---: | ---: | ---: |
| \(v=3/10\) | 968 | 195 | 145 | 0.003538 |
| \(v=3/8\) | 5,405 | 2,258 | 1,951 | 0.019747 |
| \(v=2/5\) | 9,587 | 3,232 | 3,052 | 0.035025 |

The constructed neighborhoods included every reciprocal center and were pairwise disjoint within all 36 blocks. The original, wider cofactor intervals had 133 neighboring overlaps across the panels. A control that clusters the centers destroys the disjoint-length conclusion in all 35 blocks containing more than one center.

At \(v=3/8,2/5\), 64 of 70 predetermined, deduplicated frequency probes gave \(J^{-1}|\sum_{J\le j<2J}j^{-ig}|<1/4\), with enclosure widths below \(10^{-12}\). Multiplying each coefficient by \(j^{ig}\) gave exactly one at each of the same frequencies. The six untwisted amplitudes at the largest start ranged from 0.0040605 to 0.0151694, rounded outward. These frequencies were selected by size. The signed sum over actual zero ordinates in (1) remains open.

**Decision.** Park the approach using only exceptional measure. Use the arithmetic comparison for an entire cofactor band immediately around \(p^{2/5}\). To reopen the spectral route, test cancellation in the signed contribution of genuine zeros retained by (1). [Boundary cofactor comparison](b1_43_boundary_cofactors.md)
