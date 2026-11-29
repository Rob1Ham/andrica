# B1_81. A prime-factor upper sieve on either side of the square root

Every sufficiently large prime-free Andrica window would have to contain more than \(0.5173N\) distinct squarefree semiprimes with both factors above \(p^{1/6}\), where \(H=1+\lfloor2\sqrt p\rfloor\) and \(N=H/\log p\). Semiprimes whose smaller prime lies in \((p^{.480},p^{.494}]\) contribute at most \((0.49622+o(1))N\) of the required logarithmic weight. At least \(0.0210N\) weighted units must come from the complement of that strip. More than \(0.136N\) must have smaller prime at most \(p^{.49}\). These unconditional paper deductions apply to an isolated prime start. The upper and lower bounds have no effective common onset here. [Earlier signed bound](b1_55_signed_balance.md) · [Balanced-semiprime transfer](b1_76_balanced_transfer.md)

## An absolute remainder after pooling the actual prime labels

Fix \(2/5\le u_0<u_1<3/5\) and \(0<r_0<3/5-u_1\). Let \(B=(p^{u_0},p^{u_1}]\) or any subinterval, and \(I=(p,p+H]\). For positive integers \(j\), set \(e_j=\#\{n\in I:j\mid n\}-H/j\). For some fixed \(\sigma>0\), uniformly in the endpoints of \(B\),
\[
 \sum_{d\le p^{r_0}}\left|\sum_{\ell\in B,\ \ell\ {\rm prime}} e_{d\ell}\right|\ll p^{1/2-\sigma}.
\]
A fixed divisor-function power on \(d\) is allowed, on decreasing \(\sigma\). Crucially the absolute value is taken **after summing the genuine primes**. On intervals above \(2\sqrt p+1\), a given large prime divides at most one site in the window. The bound does not give cancellation for an arbitrary sign attached separately to each large prime.

To prove it, allow any coefficients of modulus at most one on \(d\) and use their signs at the end. First insert \(\Lambda(l)\) as the coefficient of the integer label. On dyadic boxes write \(u=\log_p L\), \(r=\log_p D\), \(\beta=u+r\), with \(l\asymp L,d\asymp D\). Exponents in dyadic partitions have \(O(1/\log p)\) endpoint errors. All sums of logarithmically many such errors in the bounds below are absorbed by fixed power margins. If \(\beta\) is below \(1/2\) by a fixed margin, \(|e_{dl}|\le1\) suffices. For \(\beta\ge1/2\), the two-variable floor discrepancy in B3_04 gives a power saving for separated divisor-bounded coefficients when a distinguished variable has exponent \(s\) satisfying
\[
             2\beta-1<s<3/2-2\beta,\qquad \beta<3/4 .
\]
The strict margins extend this estimate across the transition \(\beta=1/2\). This estimate uses both physical endpoints of the same window and the three-dimensional exponential-sum estimate of Robert and Sargos. [Separated remainder, including Vaaler errors](b3_04_factorable_sieve.md) · [Robert and Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

Apply Vaughan's identity to \(l=ab\) with both cutoffs of order \(L^{1/3}\). In Type II, the smaller of the two factors has exponent \(x\) in \([u/3,u/2]\). In the term with two truncated factors, first group them as in B1_41. If their product exceeds the cube-root cutoff, that product and the remaining variable belong to Type II. Otherwise it belongs to Type I. Crop the product \(ab\) to the required interval with truncated Perron at half-integers. The twists separate between \(a\) and \(b\), their integrated absolute cost is logarithmic, and taking polynomially large height makes the truncation error negligible for divisor-bounded coefficients. These steps also apply to partial prime slabs for partial summation. [Vaughan decomposition and endpoint details](b1_41_prime_divisor_cutoff.md) · [Kernel-checked Vaughan identity](../../Andrica/AsymVaughanAndDispersedTypeII.lean)

In Type II attach \(d\) to the shorter original factor, then distinguish the shorter of the resulting variables. Its exponent is \(s=\min(x+r,u-x)\). The grouped coefficient is a convolution bounded by a fixed divisor-function power times logarithms. For the lower endpoint,
\[
 u/3+r-(2\beta-1)=1-\beta-2u/3>0,
 \qquad u-x\ge u/2\ge1/5>2\beta-1 .
\]
For the upper endpoint \(s\le\beta/2<3/2-2\beta\) since \(\beta<3/5\). All margins are uniform with the stated fixed slab and level slack.

In Type I the outer exponent before attachment is \(x\le u/3\) and the inner coefficient is 1 or a logarithm. Put \(S=x+r\). If \(S\ge .24\), regard the term as a separated sum with distinguished exponent \(\min(S,u-x)\). Both choices are at least .24 because \(u-x\ge2u/3\ge4/15\), and the same upper endpoint argument applies. If \(S<.24\), fix the two outer indices individually (there are \(O(p^{S+o(1)})\) choices) and impose the label crop directly on the free inner interval. This avoids introducing a Perron twist on the free factor. Truncate the two sawtooths at \(p^\eta\max(1,p^\beta/H)\) for sufficiently small fixed \(\eta>0\). In a frequency block \(h\asymp K\) the phase scale is \(T\asymp Kp^{1-\beta}\). After the \(1/K\) Fourier weight and block sum the second-derivative estimate costs at most
\[
 p^{o(1)}\{p^S T^{1/2}+p^\beta T^{-1/2}\}.
\]
This follows by summing the one-variable estimate at each outer index. A logarithmic inner coefficient is handled by partial summation on every crop. The first exponent for \(\beta\ge1/2\) is at most \(.24+.25+\eta/2\), and the second at most \(3\beta/2-1/2<.4\). The nonconstant Fejér modes have no greater weight on their blocks. The constant mode costs \(O(p^{1/2-\eta+o(1)})\). The margins persist in a fixed neighborhood of \(\beta=1/2\) from below, and below that neighborhood the trivial count applies. [Reciprocal Type I calculation](b1_41_prime_divisor_cutoff.md)

Removing higher powers from the prime label costs \(O(p^{u/2+r+o(1)})\) on each box by \(|e_{dl}|\le1\), with exponent at most \(.6-u/2\le.4\). Partial summation removes the logarithm on primes using the uniform cropped product estimate for each choice of outer coefficients. Taking the signs now proves the stated absolute remainder.

## Two sieve consequences

The cofactor sequence counts a positive incidence for every \(\ell k\in I\) with prime \(\ell\in B\). Its density at modulus \(d\) has main term \((H/d)\sum_{\ell\in B}1/\ell\). An ordinary one-dimensional Selberg square with radius just below \(p^{r_0/2}\) costs at most \((2/r_0+o(1))N\sum_{\ell\in B}1/\ell\) for cofactors having no prime divisor up to the radius. Indeed the reciprocal Selberg denominator is at most \((\log R-O(1))^{-1}\) by grouping the harmonic sum up to \(R\) by radicals. The square's grouped least-common-multiple coefficients are divisor-bounded and the joint remainder above absorbs them. In particular the bound applies to prime cofactors above the sieve radius. It applies to sixth-root-rough cofactors on the slabs used below. After taking short fixed exponent slabs, removing level slack and refining the partition, the upper coefficient is the integral of
\[
                    \frac{2}{u(.6-u)}\,du .
\]
Every limit in this deduction is taken after the large-start limit for the fixed mesh and slack. Only slab boundaries of measure zero remain. [One-dimensional square and normalization](b1_55_signed_balance.md)

For smaller prime in \((p^{.480},p^{.494}]\), integration gives a **count** coefficient below .50935. Using the larger prime instead on \((p^{.506},p^{.520+o(1)}]\) gives a separate upper coefficient below .62854. Enlarge the upper endpoint by fixed positive slack first to cover the physical top \(p+H\), then shrink it. For count endpoints \(a,b\) the integral is \((2/.6)\log[b(.6-a)/(a(.6-b))]\). For the debit \(2\log q/\log n\) of the smaller prime \(q\), the integral is \(4\log[(.6-a)/(.6-b)]\). The two count estimates rule out the B1_76, B1_78 and B1_79 full transfers into this population even if weights elsewhere are decreased. Those models give \((1+.05604\ldots+o(1))N\) balanced semiprimes. They could satisfy separate small-label and larger-partner observations. The new proof uses a cofactor sieve at the **same** prime label. [Repaired observations and their exact scope](b1_79_joint_partner.md)

There is a second use of the grouping argument. For a pair of small prime factors of total exponent \(u\in[.4,.5]\), both exceeding \(p^{1/6}\), the shorter exponent \(x\) satisfies \(u/3\le1/6\le x\le u/2\). The Type II proof therefore applies directly. Restrict to unordered distinct pairs by counting both orientations at weight one half, after first partitioning their individual scales. The inequality between the labels need not be encoded in a coefficient. Equal labels can be retained in the upper count at a cost \(o(N)\) on genuine sixth-root-rough sites: a repeated prime \(q\le p^{1/4+o(1)}\) in these pairs permits the sum of \(H/q^2+1\) over the candidate integers, with boundedly many rough labels per site. Equivalently, the repeated labels in the Selberg main term have reciprocal mass \(o(1)\). Partial-sum crops of the two-label product are separated as above. Thus the pair-debit sieve of B1_55 also admits level \(.6-u\) throughout this strip.

## What this buys at a single prime-deficient start

Use B1_55's squarefree sixth-root-rough sites and its exact identity \(2P+T_0\ge B_0,\ T_0=-P+Z+K\), with \(Z=S_2-N_4-K_4\). Here \(S_2\) gives a semiprime weight \(2\log q/\log n\), \(K\) sums \((1-2\log(qb)/\log n)_+\) over unordered pairs on all rough sites, and \(K_4\) restricts \(K\) to quartets. Consequently \(P+Z\ge B_0-K\) at each start. In the lower sieve for \(B_0\), replace \(1-2t\) by the larger cofactor level \(.6-t\) for \(.4<t<.5\). This increases its normalized bound by
\[
  \int_{.4}^{.5}\frac2t\left(1-\frac{1-2t}{.6-t}\right)dt
       =-\tfrac43\log(5/4)+\tfrac23\log2 .
\]
With B1_55's bound this gives \(\liminf B_0/N>.71626\). In its upper sieve for \(K\) retain \(A(s)=\min(1-2s,1/2-2s/3)\) up to \(.4\) and use \(A(s)=.6-s\) above it. The upper coefficient is
\[
           \int_{1/3}^{1/2}\frac{1-2s}{A(s)}\frac2s\log(6s-1)\,ds .
\]
The rational enclosure in the verifier, combined with the unrounded bound on \(B_0\), gives \(\liminf (P+Z)/N>.5173\). This improves the previous .255 for the same statistic. If \(P=0\), each semiprime contributes at most 1, the quartet debit is nonnegative, and the advertised count follows. Removing the balanced strip costs at most \(4\log(.12/.106)<.49622\) in weighted units. Removing the entire upper tail \(q>p^{.49}\) costs at most \(4\log(.11/.1)<.38125\). A vanishing strip about \(\sqrt p\) handles the distinction between \(q\le\sqrt n\) and \(q\le\sqrt p\). [Exact rank identity and original integrals](b1_55_signed_balance.md) · [Directed rational certificate and finite checks](b1_81_prime_partner_sieve.py)

A possible sufficient upper estimate is now \(\limsup J_{.19}/N\le3.05\), or the stronger bound after dropping the full marked-triple credit, \(\limsup (J_{.19}+T)/N\le3.05\). Indeed \(Z-P\le Z-\sum W_{42}=J_{.19}+L_{.19}\) and \(\limsup L_{.19}/N\le-2.5460\), so the former would force \(\liminf P/N>.0066\). All 664,579 prime starts through ten million pass even the stronger upper trial. The largest certified \((J_{.19}+T)/N\) was below 3.025920. This is a finite test of the unresolved estimate. The paper lower bound has no verified onset, and a proof of the upper estimate at arbitrary starts remains open. [Low-divisor bound](b1_62_quarter_divisors.md) · [Exhaustive upper census](b1_75_upper_scan.md)

## Direct gate on the new estimates

The calculation uses the nine required record starts, the rest of the B1_74 panel, and four separate stress starts (287347, 637883, 638159 and 359761). It factors every site, evaluates \(B_0,K,P+Z\), counts balanced semiprimes and measures the exterior signed weights. The lower predicates on the exterior use \(P+S_{2,\mathrm{outside}}-N_4-K_4\), so they are meaningful on a window containing primes as well. Integer powers decide the cuts. All normalized score intervals have width below \(10^{-14}\), with no undecided comparisons. The certificate's upper enclosure for the pair integral is below .198853. Its combined lower enclosure for \((P+Z)/N\) exceeds .5174114.

| Predicate in units of \(N\) | Full failures (141 panel / 4 stress) | Shorter prime-free interior failures (141 / 4) |
| --- | ---: | ---: |
| \(B_0\ge.71626\) | 0 / 0 | 72 / 2 |
| \(K\le.199\) | 0 / 0 | 3 / 0 |
| \(P+Z\ge.5173\) | 0 / 0 | 64 / 2 |
| Balanced count \(\le.50935\) | 0 / 0 | 6 / 0 |
| Balanced weight \(\le.49622\) | 0 / 0 | 6 / 0 |
| Exterior to balanced strip \(\ge.0210\) | 0 / 0 | 58 / 2 |
| Smaller factor at most \(p^{.49}\), signed exterior \(\ge.136\) | 0 / 0 | 55 / 2 |

Each shorter interior uses its actual length in the normalization. Only the full windows have the theorem's prescribed width. The separate exhaustive gate for the open 3.05 trial uses all 664,579 starts and retains the actual semiprime partners. In 2,398 of the 2,415 earlier crossings, the excess from prime partners over their integer-partner reference exceeds that of the matched passing control. The largest mean contribution to the difference comes from smaller primes in \((p^{.40},p^{.47}]\). [Matched census and directed errors](b1_80_semiprime_sectors.md)

## Precise prime-partner question for the next wave

There is a useful restriction on the *larger* primes required in an empty window. With \(q\le p^{.49}\), each remaining semiprime has weight at most .98 and partner \(\ell>p^{.51}\). The stricter numerical enclosures give over \(.1389N\) such distinct partners. At the looser cutoff \(q\le p^{.499999}\), removing the upper tail costs at most \(4\log(.100001/.1)\) and leaves more than \(.5173N\) distinct partners exceeding \(p^{.500001}\). In both cases \(\ell>H\) eventually, so the same larger prime cannot label two sites. These necessary counts leave the possibility of an isolated prime-free window open.

Write \(R=J_{.19}+T\), and use B1_80's \(S,F,I,L\) for the true semiprime score, its frozen version, the reference using actual integer partners, and the reference replacing integer counts by lengths. Put \(z=1/6,v=.19\). The contributions outside \(S\) all have rank at least three. At **every** large start the differences \(S-F\) and \(I-L\) are \(o(N)\). For the first, \(\log q/\log n-\log q/\log p=O(p^{-1/2}/\log p)\), each branch of the weight has bounded derivative, and the choice of branch is frozen at \(p\). For the second, the difference of the two integer floors from the row length costs at most one per prime label, including the positive-part clipping at \(q^2\). Each has coefficient \(O(1/\log p)\) and there are \(O(\sqrt p/\log p)\) labels by Chebyshev. Thus no assertion about the distribution of primes in an individual cofactor interval enters either estimate.

Prime partial summation now gives \(L/N\to C\). Apart from \(O(1)\) endpoint labels at \(q\in(\sqrt p,\sqrt{p+H}]\), its normalized sum is \(\sum_q w_q^*/[q(1-\log_p q)]\). Integrate the two branches of the weight against \(dt/[t(1-t)]\) to find
\[
 C=\log\frac{1/2}v+3\log\frac{1-v}{1/2}+\log\frac{1-z}{1-v}
   +\frac{(1-v)^{42}+v^{42}-(1-z)^{42}-z^{42}}{42}
   =2.4432541117\ldots .
\]
Consequently \(R/N=C+[(R-S)+(F-I)]/N+o(1)\) uniformly as \(p\to\infty\). The open trial
\[
              \limsup_{p\to\infty} \frac{R-S+F-I}{N}\le .6067
\]
would imply the sufficient 3.05 upper bound with strict slack. The unresolved terms are the deviation of the **prime** partners from their actual integer-row reference, and the signed contribution of products with at least three prime factors in the same window. A bound for narrow semiprime concentration settles neither contribution across all sectors.

In the B1_80 selection the .6067 trial fails at 443 of 2,669 distinct starts, including 432 of the 2,415 earlier high windows and 10 of the 245 distinct matched passing controls. The full-window values at 637883 and 638159 are .71562275 and .51412402. The maximum in the selection is .88424053 at 3041. At these heights the actual reference can differ from its limit. The finite failures are compatible with the exhaustive pass of the 3.05 test and leave the eventual .6067 bound unresolved. [Definitions, paired samples and numerical error budget](b1_80_semiprime_sectors.md)

The small-divisor terms of this cofactor-primality excess can already be controlled at every start using the same prime-label estimate. The remaining signed sum, its cutoffs, and the long comparison are given in [B1_84](b1_84_vaughan_partners.md). The finite one-sided Selberg inequality used on label rows has a kernel-checked implementation. [Pooled Selberg square](../../Andrica/PrimeCofactorSquare.lean)
