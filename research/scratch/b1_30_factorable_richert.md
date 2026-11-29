# B1_30. A larger semiprime requirement at an empty Andrica window

For the original B1_24 weights, the unconditional paper estimate is now

\[
\liminf_{p\to\infty}\frac{P+W_m}{N}>0.48621.
\]

Here \(p\) runs over primes, \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), and \(P\) counts primes in \(I\). For a semiprime \(qr\in I,\ q\le r\), write \(t=\log_p q\). The sum \(W_m\) assigns weight \(w(t)=\max(0,\min(1,(t-b)/(a-b)))\) on \(1/6<t\le v\), with \(d=117/800,\ a=117/274,\ \lambda=0.645,\ b=a(1-\lambda)=8307/54800,\ v=0.499999\). Every sufficiently large empty window would thus require more than \(0.48621N\) **distinct** middle semiprimes. B1_26 gave \(0.24338026N\). The estimate has no effective onset or Lean formalization. [Previous score and square errors](b1_26_divisor_balance.md) · [New distribution input](b3_04_factorable_sieve.md)

## Factorable sieving after marking a prime

Put \(\theta=5/8\). For a slab \(t_-\le\log_p q\le t_+\), form the nonnegative cofactor sequence \(\sum_q c_q1_I(qn)\), \(0\le c_q\le1\). Its mass parameter is \(H\sum c_q/q\), and the main term for each divisor \(e\) is this mass divided by \(e\). Iwaniec's upper linear sieve admits a remainder with separated coefficients on a chosen factorization \(e=ij\) of the level, with \(ij\mid P(z')\). Apply the B3_04 two-variable estimate after grouping \(q\) with one factor. [Iwaniec, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=4) · [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

* For \(t_+\le1/4\), take \(i\le p^{1/4-t_+}\) and \(j\le p^{3/8-\kappa}\), distinguishing \(qi\).
* For \(1/4\le t_-\le t_+<3/8-\kappa\), take \(i\le p^{1/4}\) and \(j\le p^{3/8-t_+-\kappa}\), distinguishing \(i\) and grouping \(qj\).

The two grouped coefficients remain separated. The marked coefficient is bounded by a divisor function, hence by \(p^{o(1)}\). For actual dyadic exponents \(s,w\) of the two grouped variables, \(s\le1/4,\ w\le3/8-\kappa\), \(\beta=s+w\). In particular \(s\ge\beta-3/8+\kappa\). B3_04 bounds the complete rectangle including its shorter dyadic blocks. Impose \(i,j\mid P(z')\) individually, then expand \((i,j)=1\) by Möbius inversion. For \(k\mid(i,j),k\le p^\nu\), attach \(k\mid i,j\) to the original separated coefficients before grouping. For larger \(k\), each observed summand requires \(k^2\mid qij\mid n\) at a genuine \(n\in I\), with \(p^{o(1)}\) representations per site and \(k\le p^{1/4}\). This part costs \(p^{o(1)}(Hp^{-\nu}+p^{1/4})\). The expected counts cost \(O(Hp^{-\nu}\log^3p)\) after summing reciprocals. A sufficiently small fixed \(\nu\) preserves a power saving. Overlap of \(q\) with \(ij\) is allowed since the detected modulus in the original interval is \(qij\).

This yields the marked upper level \(L(t)=\theta-t\) on \(d\le t<3/8\). On \(3/8\le t\le a\), use the B1_24 level \(L(t)=1-2t\). Near the join, use the old B1_24 estimate on a shrinking strip before taking the limit. First take \(p\to\infty\) with positive level slack and fixed finite slabs, then shrink the slab mesh, endpoint strip, and slack. The main terms are continuous there. The full sequence has lower level approaching \(\theta\) by B3_04. [B3_04 proof and square removal](b3_04_factorable_sieve.md) · [Earlier large-\(t\) level](b1_24_prime_deficit.md)

## The lower coefficient

Use the capped debit \(c(t)=\min(1,(a-t)/(a-b))\) on \([d,a]\). A crossing below \(s=2\) is handled by sifting the cofactor at \(p^{L(t)/2}\) instead of \(p^d\). The two give the same resulting expression \(2/L(t)\) up to \(s=3\). Above three, the upper linear sieve at the fixed \(p^d\) requires the continuation of \(F\). Put

\[
J(u)=\int_0^u\frac{\log(1+y)}{2+y}\,dy.
\]

The classical differential equations give \(sF(s)/(2e^\gamma)=1+J(s-3)\) for \(3\le s\le5\). For \(4\le s\le6\), \(sf(s)/(2e^\gamma)=\log(s-1)+\int_0^{s-4}J(u)/(3+u)\,du\). Thus the rough lower coefficient is

\[
R=\frac2\theta\left(\log(\theta/d-1)+\int_0^{\theta/d-4}\frac{J(u)}{3+u}\,du\right).
\]

The debit is \(\int_d^a [2c(t)/(tL(t))]\,[1+J((L(t)/d-3)_+)]\,dt\). The continuation is supported on \(d\le t\le\theta-3d=0.18625\). Merely continuing \(2/L(t)\) above \(3d\) would undercharge the debit. A conservative alternative caps \(L(t)\) at \(3d\) throughout and uses \(2\log(3)/(4d)\) for the rough lower coefficient. [Classical linear-sieve functions, §2.3](https://arxiv.org/html/2405.19063v3#S2.SS3)

For the low semiprime endpoint \(b<t\le1/6\), the partner \(r\) is prime and larger than \(p^{L(t)/2}\) throughout. Sift it at this larger cutoff, giving the debit \(\int_b^{1/6}2w(t)/(tL(t))\,dt\). At the high endpoint retain B1_24's \(128(1/2-v)\). Clipping has already been included in \(c(t)\). The separate B1_26 credit \(G_2\) counts pairs of distinct factors in \(d<\log_p \ell\le0.15\) at the same rough site. Its pointwise majorant remains valid, and no charged endpoint semiprime contains such a pair. Retain its old lower cofactor level \(0.30\). All floors and repeated-factor errors remain \(o(N)\). [Endpoint estimates](b1_24_prime_deficit.md) · [Pair-credit proof](b1_26_divisor_balance.md)

| Contribution in units of \(N\) | Certified enclosure, rounded outwards |
| --- | --- |
| \(R\) | [3.79625276, 3.79625495] |
| Debit from \(2c/(tL)\) | [3.29304032, 3.29304033] |
| Additional debit from \(F\) above \(s=3\) | [0.00586676, 0.00587557] |
| Low semiprime endpoint | [0.01102683, 0.01102684] |
| High semiprime endpoint | 0.000128 |
| \(G_2\) credit | [0.00003561, 0.00003562] |
| Resulting lower-bound expression | **[0.48621765, 0.48622865]** |

The final row encloses the coefficient of this particular proof. Its upper endpoint is below \(0.5\). The conservative \(f(4)\), \(3d\)-capped calculation alone exceeds \(0.40404\). The verifier encloses the rational partial-fraction integrals using directed logarithm bounds and the continuations using 2,048 rectangles. The power-series coefficient of \(u^k\) in \(\log(1+u)/(2+u)\) is \((-1)^{k+1}c_k\), \(c_0=0,\ c_k=(c_{k-1}+1/k)/2\). The integrated terms decrease for \(0\le u<0.3\), so orders 12 and 13 bracket \(J\). The debit integrand in the correction decreases because each of \(c\), \(1/[t(\theta-t)]\) and \(J((\theta-t)/d-3)\) decreases on this slice. [Arithmetic certificate](b1_30_factorable_richert.py)

## What changes for the signed target

The old upper bound \(\limsup(P+W_m)/N<3.437889\) implies the relaxed signed inequality \((W_m-3P)/N\le0.48\) eventually on \(P/N\ge0.73948\). The unresolved range shrinks from the old \(P/N<0.803\). Proving the limsup at most \(0.48\) throughout the remaining starts would yield \(\liminf P/N>(0.48621-0.48)/4=0.0015525\). A tail proof would still need to meet a verified finite prefix. [Prior upper bound](b1_24_prime_deficit.md)

**Gate −1.** The new requirement exceeds the B1_25 model's earlier two-slab guarantee \(0.287877\). The model itself still violates the relaxed target. Apply the same typical-start short-interval theorem to *all* marked smaller primes with \(1/6<t\le0.399\). At the upper end the cofactor relative length exponent is \((1/2-0.399)/(1-0.399)>1/6\), leaving fixed slack even for cells of length \(\sqrt X/\log^2X\). As in B1_25, sum the absolute errors over \(q\), round to integer starts, and discard the \(o(X/\log X)\) exceptional starts. Restrict to \((2X)^{1/6}<q\le X^{0.399}\) across the dyadic shell and use the smaller weight \(w(\log q/\log(2X))\). Prime partial summation gives \(W_m/N\ge\int_{1/6}^{0.399}w(t)\,dt/[t(1-t)]-o(1)>0.52633-o(1)\) on a relative-density-one set of prime starts. [B1_25 prime-start and cell transfer](b1_25_candidate_positions.md) · [Matomäki–Radziwiłł–Shao–Tao–Teräväinen, §1.1](https://link.springer.com/article/10.1007/s00222-026-01408-6)

The B1_25 site redistribution and the B1_29 prime-label redistribution each preserve these actual semiprime weights while deleting modeled terminal prime mass. Intersect their respective typical-start sets with the one just obtained. Each family therefore violates both \(0.48\) and \(0.50\) under its stated retained data. B1_25 changes the small marked divisor rows. B1_29 fails a separate upper bound on the mass of its receiving rows. Agreement with all of the new factorable remainders is unverified for either model. These examples demonstrate the need for an arithmetic constraint on the proposed **signed upper** estimate. They both satisfy the new raw lower threshold. [B1_25 retained rows](b1_25_candidate_positions.md) · [B1_29 receiver test](b1_29_signed_model.md)

## Gate 0

The finite lower predicate is the strict \((P+W_m)/N>0.48621\). The upper predicate is \((W_m-3P)/N\le0.48\). For the actual gap interior, use \(h=p^+-p-1\) and \(N=h/\log p\), retaining all factor cutoffs of the original prime start. These genuinely prime-free intervals test the width dependence. Comparisons use integer powers and rational enclosures of width below \(1.70\cdot10^{-18}\), with zero decision tolerance. [Reproduction script](b1_30_factorable_richert.py)

| Starts | Width | Cases | Empty | Raw lower failures | Signed upper failures |
| --- | --- | ---: | ---: | ---: | ---: |
| Nine designated records | Full | 9 | 0 | 0 | 0 |
| Same records | Gap interior | 9 | 9 | 2 | 8 |
| All primes in \([1000,10000]\) plus the nine records, deduplicated | Full | 1,069 | 0 | 0 | 0 |
| Same sample | Gap interior | 1,069 | 1,069 | 576 | 497 |
| All primes in \([10000001,10002000]\) | Full | 121 | 0 | 0 | 0 |
| Same holdout | Gap interior | 121 | 121 | 55 | 66 |
| All screened \(P/N<0.803\) starts | Full | 351 | 0 | 0 | 0 |
| Same filtered starts | Gap interior | 351 | 351 | 128 | 224 |

The density screen covered 664,414 prime starts in \([1000,10^7]\) plus the designated records after deduplication and 61,938 additional starts through 11,000,000. Only **68** of the 351 previous low-density starts had \(P/N<0.73948\). The smallest full-width raw ratio among the tested windows was \(0.889584947\) at \(p=7\), rounded down. At \(p=23\) the prime-free gap interior gives a raw ratio of about \(0.158191414\).

The script re-factors the B1_25 finite model at \(p=1{,}300{,}000{,}003\). With terminal mass zero and the original empirical background intact, its middle ratio exceeds \(0.92104\), violating \(0.48\). It also recomputes all ten B1_29 finite single-hit optima. One exceeds \(0.40\) at \(p=1327\), and none exceed \(0.48\). The density-one model above explains why this finite outcome cannot validate the looser comparison for weighted data.

**Decision.** Retain the larger lower margin. The next direct target is the same-start signed upper bound at prime densities below \(0.73948\), using a condition sensitive to the altered receiving rows. The factorable lower calculation supplies no such correlation.
