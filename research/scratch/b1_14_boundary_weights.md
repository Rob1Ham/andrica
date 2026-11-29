# B1_14. Two continuously admissible weights at a true tiny-cofactor boundary

The boundary inside the denominator-90 pair cell \((9,40)\) can be identified exactly on a rectangle. Two weights that switch at that boundary satisfy the composite sign in every dimension and strictly improve the B1_08 expanded weight. Their guaranteed normalized gains exceed **0.00019726** and **0.00000724**. Even allowing an arbitrary bounded positive correction on the entire larger triangle containing these pairs leaves the complete margin **at most −0.039578120593** over that baseline. A change in other positive coefficients is needed. These are unconditional scratch calculations. [Geometry and integral verifier](b1_14_boundary_weights.py) · [Arithmetic verifier](b1_14_gate.py) · [Baseline and complete integral](b1_08_complete_weight.md)

## Exact eligibility inside a rounding cell

Write \(\gamma=13/23,\theta=7/15,\nu=1/30\), and \(a_0=\gamma-\theta=34/345\). Consider \(.095<a<.102,\ .442<b<.447\). All points round to \((9,40)/90\). Nevertheless the pair belongs to \(\mathcal G_1\) exactly when \(a\le a_0\). [Ford–Maynard (7.1)](../../prime-producing-sieves.pdf)

To see that the pair is always a subvector of a residual, split \(b\) and \(c=1-a-b\) into two equal parts each. Every refined coordinate is below \(1-\gamma\), and every subset sum avoids \([\theta,1-\theta]\). The individual inequalities are affine and the verifier checks their signs at all four corners. In any possible tiny completion of \((a,b)\), appending tiny parts to \(b<\theta\) cannot reach \(\theta\), since the first crossing would fall in the forbidden band. Thus \(\psi(a,b)\le\theta-b\), and \(a+b+\psi(a,b)\le\gamma\) for \(a\le a_0\).

For \(a>a_0\), take a tiny part \(t\) tending to \(\theta-b\) from below and the refinement \((a,b/2,b/2,t,1-a-b-t)\). Its last coordinate tends to \(1-a-\theta<1-\gamma\). For \(t\) sufficiently close to its limit, all five coordinates are below \(1-\gamma\). For a subset omitting the last coordinate and using at most one half of \(b\), its sum is at most \(a+b/2+t<\theta\). With both halves present it is either at most \(b+t<\theta\) or at least \(a+b>1-\theta\). Complements cover the remaining subsets. Therefore \(\psi=\theta-b\) on this side and the pair lies in \(\mathcal G_2\). The high pair weights below switch off there. On the eligible side, their complete tiny Möbius factor has zero truncation defect on every mixed residual.

## Two joint constructions with global sign

Start from the “expanded/on” weight of B1_08. In its rank formula, each rough coordinate below \(\theta\) except the first has a budget of one unit. Its old pair and triple contributions grouped by the larger endpoint spend at most one unit. A coordinate \(b\) in the indicated range spends none of its unit, because \(b+\nu>\theta\) disallows *every* old pair ending at \(b\). This gives two ways to spend the available unit.

- **Quarter-weight pair.** Add \(+1/4\) on \(.095<a\le a_0,\ .442<b<.447\). At most four coordinates can lie in that \(a\)-interval on any residual: the sum of five falls in \([\theta,1-\theta]\). Thus each affected \(b\) spends at most one unit. A \(b\) in the first position has no such smaller partner.
- **Full pair with compensation.** Put \(A=(a_0-1/20000,a_0]\) and use the same \(b\)-range. Add \(+1\) on \(A\times(.442,.447)\) and subtract 1 on every unordered position pair in \(A\times A\). The latter pair has total below \(\theta\) and belongs to \(\mathcal G_1\) when present in a residual. With at most one \(A\)-coordinate every \(b\) spends at most one. With \(k\ge2\) such coordinates at most one \(b\) can occur because \(2\inf A+2(.442)>1\). Its excess \(k-1\) is paid by \(\binom{k}{2}\) negative corrections. Every other old contribution is preserved.

These are piecewise-constant functions on polytopes, restricted to subvectors in \(\mathcal Z\). Thus the two arguments verify both support and sign in Theorem 7.3(a). The second construction uses the full compensating pair count, including subsets of equal exponents.

For a lower bound on each gain, integrate the positive correction on the ordered triples \((a,b,1-a-b)\) over its whole rectangle. They are residual by the refinement above, and \(a<.1,b<.45,c<.5\). The quarter-weight adds at least \((a_0-.095)(.447-.442)/(4\cdot.1\cdot.45\cdot.5)\). The full pair gives the analogous increment over the narrower interval, then incurs at most \(|A|^2/(2\nu\inf(A)^2)\) in total negative mass in all dimensions, using the cofactor bound below. These give the stated positive lower bounds.

## A continuous upper bound for the entire high-pair family

Allow any positive addition of at most one per pair anywhere in the full triangle
\[
 a\le a_0,\quad b<\theta,\quad a+b>1-\theta.
\]
It may vary arbitrarily within a mesh cell. Allow also any nonpositive changes anywhere to any other coefficients. The following upper bound even grants every pair in that triangle, regardless of eligibility and without first charging compensations. It applies specifically to corrections of the B1_08 expanded/on baseline.

After marking a distinct ordered pair of sizes \(a<b\), put \(L=1-a-b\). Let \(F_\nu(L)\) be the sum of all ordered rough-cofactor densities in the remaining coordinates. The contribution with \(k\ge1\) remaining coordinates has density \(1/\prod x_i\) on their sum-\(L\) hyperplane, normalized by \(1/k!\) on the unrestricted permutations. Insert \(1=(\sum x_i)/L\), use symmetry to eliminate one coordinate, and drop the sum restriction on the other coordinates except \(\nu\le x_i\le L\). This yields
\[
 F_\nu(L)\le L^{-1}\sum_{j\ge0}(\log(L/\nu))^j/j!=1/\nu.
\]
The triangle has \(L>0\) and no two-coordinate pattern to count apart from the marked pair itself, which cannot sum to one there. The same argument for two marked factors in one interval incurs the extra factor \(1/2\) used above. Integrating marked coordinates automatically counts all eligible positions on each residual.

Take \(c=1-\theta-a_0, W=\theta-c\), and substitute \(b=c+t,\ a=a_0-s\). Then \(0<s<t<W\). On a triangular grid of 256 subdivisions the verifier rounds upwards the integral of \(1/[\nu(c+t)(a_0-s)]\); diagonal cells have half area. The upper bound on the gain is **0.383421879407**. The B1_08 upper margin of −0.423 gives the claimed family bound. Both proposed weights strictly improve that baseline but neither can supply a prime-detecting margin.

## Signed arithmetic for these coefficients

Freeze the exponents at \(X\) and write \(I=(X,X+H]\), \(H=1+\lfloor2\sqrt X\rfloor\). For each changed rough divisor \(d\), write its signed increment as \(w_d\). In the two cases these are the coefficients \(+1/4\), or \(+1\) for \(d=qr\) and \(-1\) for \(d=qs\) with \(q\le s\) in the compensating interval. Rough squares count as one divisor. The signed difference from the divisibility main term is
\[
 E=\sum_d w_d\sum_{\substack{P^+(e)<X^\nu\\ de\le X^\gamma}}\mu(e)
 \left(\lfloor(X+H)/(de)\rfloor-\lfloor X/(de)\rfloor-H/(de)\right).
\]
The high and low terms refer to the same weight in each case. This expression prices the increment. The old baseline terms, the conversion to exponents normalized by each integer, and the off-residual comparisons in Ford–Maynard Proposition 7.19 are separate.

On the portion \(e\le X^{1/200}\), the cutoff \(de\le X^\gamma\) is automatic. For the positive pairs group \(q e\) against \(r\). Set \(t=\log e/\log X,\ M=X^{a+t},\ \beta=a+b+t\) on each dyadic block. All summands in this group have divisor-bounded coefficients for \(qe\) and bounded coefficients for \(r\). The four Robert–Sargos exponents in the B1_10 Vaaler calculation for \(\beta>1/2\) are
\[
 (2\beta-1-a-t)/4,\quad (2\beta-3/2+a+t)/4,\quad
 \beta-1/2-(a+t)/2,\quad \beta-3/4.
\]
Their maximum over the full boxes is at most \(-169/276000\) before the small truncation and divisor losses. The direct discrepancy on this portion therefore has a fixed power saving relative to \(H\). For the negative low pairs, summing unit floor errors on the same portion costs \(O(X^{2a_0+1/200+o(1)})=o(H/\log^A X)\) for each fixed \(A\). Larger tiny divisors are not all covered by these exponent inequalities. Baker–Harman Lemma 2 still starts at \(3/5\), above \(\gamma\). No new bound for the entire signed sum \(E\) is asserted. [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf) · [Exponential-sum reduction and main-term normalization](b1_10_baker_harman_coverage.md)

## Gate 0

For each weight let \(m_*\) be its corresponding **unrounded** rational lower bound for the gain computed above. The predicate is \(|E|\log p/H<m_*\) with \(X=p\). Through \(10^7\) all tiny products reduce to \(e=1\); in the five larger windows the only other possible squarefree product is \(e=2\), included with its negative sign precisely when \((2d)^{23}\le p^{13}\). The test uses all such products at the tested heights, including signed compensation. A failure compares with the guaranteed increment, not with a positive full margin.

| Weight | Prime starts | Starts with eligible terms | Nonzero discrepancies | Failures | First failure | Largest observed normalized absolute error |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Quarter-weight pair | 664,414 | 2,959 | 2,959 | 2,959 | 1,151 | 0.01321288 at 1,201 |
| Full pair with compensation | 664,414 | 29 | 29 | 29 | 69,403 | 0.01498188 at 69,431 |

The starts are all primes in \([10^3,10^7]\) and the three additional record starts below \(10^3\). At 7, 23, 113, 1327, 31397, 370261, 492113, 1357201 and 2010733 both weights have zero eligible terms and zero discrepancy. Five additional prime starts were deliberately selected to place a prime in the narrow \(A\) interval, so both constructions are active there.

| Prime start | Signed \(E\log p/H\), quarter-weight | Signed \(E\log p/H\), compensated |
| ---: | ---: | ---: |
| 37,132,495,129 | +0.00004246 | +0.00020429 |
| 202,356,340,933 | +0.00001169 | +0.00004034 |
| 3,080,389,610,783 | +0.00001663 | +0.00006674 |
| 9,525,339,118,433 | −0.00002748 | −0.00010824 |
| 66,227,525,110,399 | −0.00003442 | −0.00013808 |

In the five additional windows the quarter-weight passes five times; the compensated weight fails five times. Divisor discrepancies and signed sums are rational. Outward enclosures from 40-digit logarithms decide factor-bin membership and comparisons with zero tolerance. Float logs appear only in displayed diagnostics or in choosing provisional endpoints that are subsequently verified.

Run `python3 research/scratch/b1_14_boundary_weights.py` and `python3 research/scratch/b1_14_gate.py` with SymPy. A positive construction over this baseline must change contributions outside the high-pair triangle above, exceed the unit cap with a new sign argument, or alter the baseline itself; the present two designs already satisfy the sign and improve it on genuine residual triples.
