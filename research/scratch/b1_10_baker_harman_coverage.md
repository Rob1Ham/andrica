# B1_10 — How much of the complete-weight problem can Baker–Harman reach?

**Follow-up.** For the actual B1_09 incumbent, the first tiny crossing lies below the published bare-divisor range. Its composite sign fails independently of window error. The packet estimates below may be reused on matching terms of a different weight. [Joint calculation](b1_11_joint_truncation.md) · [Route verdicts](../ANDRICA_STRATEGY_VERDICTS.md)

**Decision, November 28, 2026.** Give the complete-weight calculation first priority. Even with exact arithmetic comparisons, its four candidates have negative margins. Baker–Harman and Robert–Sargos supply one-sided bounds for selected factorizations. A complete weight must account for their signs and for the other factorizations. The results below are scratch deductions without RH or GRH. [Complete weights](b1_08_complete_weight.md) · [Follow-up weight search](b1_09_weight_search.md) · [Reproduce the checks with Python 3.11+](b1_10_baker_harman_coverage.py)

## How much positive support the sieve requires

Use the two sectors of B1_08 separately, with \(s=u+v,\ w=1-s\) and \(d\mu=du\,dv/(uvw)\). Sector A is its second row (the region outside the old boxes), and sector B is its fourth row (used for weights supported at totals below \(7/15\)). On each, the complete convolution satisfies both \(h\le0\) and \(h\le-1+g(u,v)\). Thus \(h\le-1+\min(1,g(u,v))\). The same two disjoint-row arguments as B1_08 require, respectively,

\[
\int_A \min(1,g)\,d\mu>0.6083388776,\qquad
\int_B \min(1,g)\,d\mu>0.1827850804.
\]

The thresholds apply to their respective weight classes and can overlap. Large coefficients cannot concentrate the necessary gain on tiny supports. Each integral is at most the measure of the part of its sector on which the pair coefficient is positive.

### A limitation of the stated Baker–Harman lemma at all crossing depths

In the proposed least-prime expansion put \(\eta=37/75\). Consider a *bare first-crossing divisor* \(qr t_1\cdots t_j\), before auxiliary Selberg divisors are attached. Write \(u>\alpha_1>\cdots>\alpha_j\) for the exponents of the decreasing primes \(t_i\). Equations (2.9) and (2.10) in the statement of Baker–Harman Lemma 2 both require total divisor exponent \(\beta\ge3/5\). If any such crossing qualifies, its predecessor has exponent at most \(\eta\). Consequently

\[
 u\ge d,\qquad s+(j-1)d\le\eta,\qquad s+ju\ge3/5,\qquad d=3/5-\eta=8/75.
\]

Since \(s\ge1/15\), it suffices to check \(1\le j\le5\). These necessary conditions grant every grouping and disregard the remaining arithmetic and residual restrictions, giving an **upper** bound on projected coverage. Integrate on \(1/3000\) cells, counting every cell that could intersect either sector and satisfy the inequalities at some depth. Each cell contributes an integer-rounded upper bound for its area times the largest possible density. Axes of cell boundaries have zero measure. The coarser \(1/750\) and \(1/1500\) meshes independently give the same strict comparisons. [Baker–Harman, Lemma 2](https://uamte.math.byu.edu/~baker/NumbersPrimeFactorII.pdf)

| Sector | Necessary effective mass | Upper measure of potentially reachable pairs | Effective mass required outside that projection |
|---|---:|---:|---:|
| A, all admissible weights | \(>0.6083388776\) | \(\le0.277748\) | \(>0.330591\) |
| B, low-total weights | \(>0.1827850804\) | \(\le0.163908\) | \(>0.018877\) |

The last column uses the unrounded certificates before rounding down. The result applies to the published lemma used directly on bare divisors in this expansion. It says nothing adverse about other decompositions, other estimates or collecting several terms before estimating them.

### Two arithmetic estimates and their scope

1. **Published lemma on the original packet.** In the ranges \(q\in x^{(.175,.177)}, r\in x^{(.254,.256)}, t\in x^{(.172,.174)}\), choose Selberg radius \(R=\lfloor x^{.007}\rfloor\). Here \(x^{(a,b)}\) denotes \((x^a,x^b)\). With \(m=r,\ n=qt[d_1,d_2]\) the largest total exponent is .621. The upper inequality of (2.10) retains at least \(1.5-2(.621)-.256=.002\) slack. The same majorant used in the original hunt now costs at most \((0.000148+o(1))H/\log x\), down from \(0.000207\). This counts labelled one-prime crossings with \(P^-(k)\ge t\); a coefficient between zero and one can be majorized by this count. [Derivation and five finite counts](andrica_web_strategy_hunt_2026-11-28.md)
2. **Robert–Sargos directly on the formerly uncovered example.** Take \(q\in x^{(.159,.161)},r\in x^{(.239,.241)}\). For one crossing, \(t<q\) and \(qrt>x^\eta\) imply \(t\in x^{(.091,.161)}\). Enlarge to this rectangular \(t\)-range when bounding the positive count. Choose \(R=\lfloor x^{.02}\rfloor<t\), expand the Selberg square and again group \(m=r,\ n=qt[d_1,d_2]\). Products have exponent \(.489\le\beta\le.603\); the exponent \(a\) of \(m\) lies in \([.239,.241]\). The computation below gives the new one-sided bound \((0.002972+o(1))H/\log x\) for **all one-prime crossings on this pair rectangle**. Deeper crossings and other signs remain. [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf)

For the second estimate, work first at \(y=\sqrt x\), on dyadic \(m,n\) blocks with \(MN=V\asymp x^\beta\). Approximate each sawtooth by Vaaler's trigonometric polynomial at height \(J\asymp x^\delta\max(1,V/y)\), with fixed sufficiently small \(\delta>0\). The constant Fourier remainder is \(O(V/J)=O(yx^{-\delta})\) for coefficients bounded by one. On a dyadic frequency block \(h\asymp K\le J\), the Robert–Sargos trilinear bound, apart from \(x^\epsilon\), is

\[
 VK\left[
 (Z/(NKM^2))^{1/4}+(KN)^{-1/4}+M^{-1/2}+Z^{-1/2}\right],
 \qquad Z\asymp Kx/V.
\]

It allows bounded weights in \(h,n\) and in \(m\). For \(\beta\ge1/2\), dividing by \(V\) gives four upper exponents
\((2\beta-1-a)/4,\ (2\beta-3/2+a)/4,\ \beta-1/2-a/2,\ \beta-3/4\), up to \(O(\delta+\epsilon)\). For \(\beta\le1/2\) the corresponding exponents are \((1-2\beta-a)/4,\ (a-\beta)/4,\ -a/2,\ (\beta-1)/2\). All are strictly negative on the stated rectangles, as verified at the corners including the split at \(1/2\).

In the main Fourier sum, write the difference of endpoint phases as the integral of its derivative in the starting point from \(x\) to \(x+y\). The derivative cancels the \(1/h\) coefficient and costs \(O(y/V)\), since \(1/(mn)\) separates. This gives a power saving relative to \(y\). The nonconstant Fejér remainder has coefficients \(O(1/J)\) and is applied to absolute coefficient weights, yielding a saving relative to \(V/J\). Dyadic summation and the divisor-bounded Selberg coefficients absorb \(x^{o(1)}\). The resulting main term is at most \(y/\log R\) times the three independent prime reciprocal sums. Its limiting coefficient is \(50\log(161/159)\log(241/239)\log(161/91)=0.002971643695\ldots\). Two adjacent square-root intervals give the result for \(H=1+\lfloor2\sqrt x\rfloor\) as in the original packet.

**Finite stress test.** For each prime \(10^3\le p\le10^7\) and the nine specified record starts (three additional starts below \(10^3\)), the script counts the actual \(qrtk\in(p,p+H]\) with \(q,r\) in the second rectangle, \(t<q\) prime, \(qrt>p^{37/75}\), and \(P^-(k)\ge t\). The finite benchmark is \(N\log p/H\le0.002972\), without an asymptotic error allowance. Of 664,414 starts, 99,585 admit an exponent-eligible triple, 84,024 have a nonzero count and **43,895 fail** the benchmark. The first failure is \(p=21,991\) with one hit. All nine record starts have zero eligible triples. Counts and range membership are exact integers, and the sign of each nontrivial comparison was checked with enclosing 40-digit decimal logarithms. These failures prevent using the unpadded coefficient on this finite range. The estimate is eventual and gives no numerical onset.

## Joining the two calculations without counting the same term twice

The complete-weight convolution sums all indicated prime-factor subvectors. The earlier Harman experiment selected a pair \(q<r\) and required the leftover \(k\) to have no factor below \(q\). At a lower sifting threshold \(z\le q\), the exact bookkeeping for each labelled occurrence is

\[
 {\bf1}_{P^-(k)\ge z}={\bf1}_{P^-(k)\ge q}
 +\sum_{\substack{z\le t<q\\t\ {\rm prime},\ t\mid k}}{\bf1}_{P^-(k/t)\ge t}.
\]

The sum selects the unique least prime of \(k\) if it lies in \([z,q)\), also when it divides \(k\) twice. The verifier checks this identity on 30,600 triples of thresholds and cofactors. It is zero for \(k=1\). Thus, for a plain pair contribution, restoring the omitted cases supplies the *same* positive counts as the negative one-prime crossings with \(z\le t<q\) in the ordered expansion. Their overlapping terms cancel identically when their coefficients and cutoffs agree. Charging that packet as a gain for the completed pair count would double count it. In a linear combination, keep only the net coefficient after restoring all pieces. Subvectors counted by position also require multiplicity bookkeeping. For these fixed power-sized boxes the integers divisible by \(q^2\) or \(r^2\) contribute \(o(H/\log x)\) even with fixed divisor-bounded multiplicity, by summing \(H/\ell^2+1\) over the relevant primes.

For a candidate weight the remaining work is to establish its continuous sign and full positive integral, write down the complete signed arithmetic identity (including other coefficients and the change from normalized to frozen exponents), and bound the combined adverse discrepancy inside that margin for every sufficiently large prime. The estimates above are available wherever that identity leaves the corresponding terms with the required sign.
