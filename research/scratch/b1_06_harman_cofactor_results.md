# Harman’s role reversal in an Andrica window

The two factor boxes from the preceding calculation admit an elementary uniform reduction. Until the product of the selected prime divisors crosses a cutoff just below the square-root scale, the total discrepancy is bounded by one floor error per integer modulus. After the crossing one must estimate an explicit signed sum with a rough cofactor. At the cutoff tested here, box 1 requires at least two additional prime divisors to cross. Box 2 has a smaller region in which a single divisor can cross. This is a paper deduction for frozen weights. The finite tests below use weight one on each box.

## The arithmetic comparison

Write \(H=1+\lfloor2\sqrt p\rfloor\), \(A=(p,p+H]\), \(B=(p,p+L]\), and \(\delta Z=Z(A)-(H/L)Z(B)\) for \(L\ge H\). The endpoints of the factor boxes and the weight \(g\) are frozen at \(p\) in both intervals. For primes \(q<r\) put \(u=\log q/\log p\), \(v=\log r/\log p\).

| Box | Range of \(u\) | Range of \(v\) |
|---|---|---|
| 1 | \((1/30,2/25)\) | \((1/6,1/3)\) |
| 2 | \((2/25,3/25)\) | \((1/5,7/25)\) |

The target \(T(I)\) sums \(g(u,v)\) over \(n=qr\ell\in I\) with \(P^-(\ell)\ge q\), counting each designated pair. Take \(P^-(1)=\infty\). This is a factorization count, so two different pairs can contribute at the same integer. The global Ford–Maynard weight would also need its admissibility, boundary and margin calculations. [Previous box calculation](b1_05_harman_chapter_7.md)

**Direct grouping.** Write \(T=P+C\). Here \(P\) counts prime cofactors and \(C=\sum_s C_s\) counts composite cofactors according to their unique least prime \(s\ge q\), including squares. In these boxes \(\ell>q\) and \(\ell>1\), so every prime cofactor qualifies.

**Reversing which factor is sieved.** Fix \(q,\ell\) and open the medium factor to integers \(b\) in the same range as \(r\), with \(P^-(b)>p^{v_{\max}/3}\). All the original primes qualify since \(v_{\min}>v_{\max}/3\). Three prime factors counted with multiplicity would give \(b>p^{v_{\max}}\). Thus the extra medium factors are exactly surviving semiprimes, including squares. If \(U\) counts all survivors and \(V\) counts the semiprimes, then \(T=U-V\). The same frozen weight must be evaluated at \(b\) on both added terms. This is our implementation of the role reversal described by Harman in Chapter 7, §7.9, around (7.9.3). His \(x^{0.525}\) estimates do not give the desired square-root estimate.

For a *lower* bound, compare the empirical costs of estimating components separately. With \(x_+=\max(x,0)\), the direct cost is \((-\delta P)_++(-\delta C)_+\), and the reversed cost is \((-\delta U)_++(\delta V)_+\). The larger-window experiment also measures \((-\delta P)_++\sum_s(-\delta C_s)_+\). All costs below are in units of \(H/\log p\). Each grouping has exactly the same net discrepancy \(\delta T\). Smaller separate costs indicate which estimates might tolerate separate bounds.

## A uniform reduction to the first divisor product above the cutoff

Let \(D=\lfloor p^{37/75}\rfloor\). Write \(F\) for the count of all labelled \(qr\)-multiples, \(S\) for the total number of hits by individual distinct prime divisors \(t<q\) of \(\ell\), and \(M\) for the sum of \((\omega-1)_+\), where \(\omega\) counts those divisors. Each uses the same pair weight. The identity \(T=F-S+M\) follows term by term. In box 1 every \(qrt<p^{37/75}\). In box 2 this is guaranteed when \(2u+v\le37/75\), whereas the unrestricted exponent can approach \(13/25\). Subtracting single hits already isolates the first overlap. The following stronger truncation sums **all** divisors below the cutoff.

Expand \(\mathbf1_{\{P^-(\ell)\ge q\}}=\sum_{e\mid\ell,\ P^+(e)<q}\mu(e)\), including \(e=1\). Split this sum at \(qre\le D\) and call the portion above \(D\) \(W(I)\), with its Möbius signs. Then for either box, or their union,

\[
 \left|\delta T-\delta W\right|
 \le (1+H/L)\,\lVert g\rVert_\infty D.
\]

Indeed every nonzero term has squarefree \(e\) made of primes strictly below \(q<r\). The largest two prime factors of \(qre\) recover \(r,q\) uniquely. Hence each retained integer modulus occurs at most once. Its count in either interval differs from the interval length divided by that modulus by less than one. The two main terms cancel after scaling. Since \(1/2-37/75=1/150\), the right-hand side is \(o(H/\log^A p)\) for every fixed \(A\) and bounded \(g\), uniformly in \(L\ge H\). The power saving is small and the bound is asymptotic. Any cutoff above all \(qr\) permits the same identity with its actual \(D\) on the right.

There is a shorter exact description of \(W\). Order the prime divisors selected in \(e\) as \(t_1>\cdots>t_j\). Stop at the first index for which

\[
 qr\,t_1\cdots t_{j-1}\le D < qr\,t_1\cdots t_j,\qquad t_1<q .
\]

For each such prefix \(f=t_1\cdots t_j\), summing all possible smaller divisors gives
\[
 W(I)=\sum_{q,r}\;g(u,v)\!
 \sum_{\text{first crossings } f}(-1)^j
 \#\{ k: qrfk\in I,\ P^-(k)\ge t_j\}.
\]
This also covers repeated factors of the integer \(n\). Only the selected Möbius divisor is squarefree. Every first-crossing modulus satisfies \(D<qrf\le Dq\). In box 1 every crossing has \(j\ge2\). A one-prime crossing in box 2 occurs exactly at \(t=P^-(\ell)<q\) with \(qrt>D\) and contributes with negative sign. If the weight is nonnegative on this part, it is the **upper** discrepancy of this count that costs a lower bound for \(T\).

**An obstruction to a direct application of the level-0.585 theorem.** Consider exponents \((u,v,\log t/\log p)=(.119,.278,.115)\) in box 2, with \(qrt\) of exponent .512. The three ways to partition the factors into two nonempty groups give exponent pairs \((.234,.278)\), \((.119,.393)\), and \((.115,.397)\). None fits the theorem’s endpoint requirements of .214 on the short variable and .375 on the long variable, asymptotically even with dyadic endpoint factors. This rules out a direct grouping of these three factors on the whole box. Using more structure, splitting a region, or a new estimate remains possible. The roughness condition on \(k\) is a further requirement. [Exact Lean signature](../../Andrica/LevelPointFiveEightFiveEngine.lean#L791)

## Adversarial checks

At the required record start \(p=1{,}357{,}201\), take the box-2 pair \(q=5,r=47\). Here \(3qr\le D<6qr\). Compare two indicator measures on the cofactors in the actual interval. One puts unit mass on \(5777,5778\), the other on \(5776,5781\). Both have total mass 2, one multiple of 2 and one multiple of 3. The first has one rough cofactor, the second has zero. Thus even with the correct height and interval, the retained divisor counts for **this pair** do not determine its rough count. These measures impose no claims on other pairs or on the distribution of the unweighted integers. The script verifies every membership and count.

The dense scan separately applies the weight \(1+\lambda(n)\) to \(T\), in both intervals. For \(n=qr\ell\), \(\lambda(n)=\lambda(\ell)\), so the model kills every prime-cofactor term. The pooled diagnostic \(\delta T\ge-0.1H/\log p\) fails at 201,746 active starts for the parity weight against the dyadic reference, compared with 26 for the ordinary count. This demonstrates sensitivity to changing the weight. The parity weight does not automatically satisfy the floor estimates for ordinary unweighted multiples, or all the hypotheses of a prospective prime-producing weight. Neither check gives a countermodel to an unrestricted Andrica proof.

## Finite measurements

The first scan covers all 664,411 prime starts in \([10^3,10^7]\), plus \(7,23,113\). The nine required record-gap starts are included. Each box is active if at least one prime pair satisfies its strict exponent bounds. The three added small starts have no pair. Net screen failures count strict violations of \(\delta T\ge-0.1H/\log p\) among active starts. The value 0.1 is a diagnostic choice. It is not a proven margin for any candidate weight. The counts and win/tie decisions use integer arithmetic; the programs use natural logs for normalization and check separation from the screen threshold.

| Long length | Box | Active starts | Reversal strictly cheaper | Largest direct cost | Largest reversed cost | Net screen failures |
|---|---|---:|---:|---:|---:|---:|
| \(p\) | 1 | 663,819 | 576,757 | .36278 | .17404 | 14 |
| \(p\) | 2 | 664,000 | 502,120 | .28900 | .15276 | 3 |
| \(p\) | Pooled | 664,411 | 574,054 | .36278 | .19243 | 26 |
| \(\max(H,\lfloor p^{3/4}\rfloor)\) | 1 | 663,819 | 556,889 | .30060 | .16198 | 9 |
| Same | 2 | 664,000 | 498,554 | .27657 | .13485 | 1 |
| Same | Pooled | 664,411 | 551,064 | .30060 | .19038 | 16 |

Pooling adds each channel across boxes before taking any positive parts. For the dyadic reference the direct grouping wins at 68,237 pooled starts, with 22,120 ties. The worst actual pooled shortfall is .15275 at \(p=8741\). The largest pooled shortfall of the high-divisor sum \(W\) is .02410 at \(p=728207\) for the dyadic reference and .02320 at \(p=715171\) for the other reference. The screen applied to \(\delta W\) has zero failures in either case. In this range box 1 has only \(q=2,3\), so its \(W\) vanishes. Box 2 reaches \(q=5\), and the high tail can only involve the product \(2\cdot3\). These facts sharply limit what the exhaustive scan tests.

| Record prime \(p\) | Box 1 prime pairs | Box 1 short \(T\) | Box 2 prime pairs | Box 2 short \(T\) |
|---:|---:|---:|---:|---:|
| 7, 23, 113 | 0 | 0 | 0 | 0 |
| 1,327 | 0 | 0 | 2 | 14 |
| 31,397 | 8 | 95 | 3 | 12 |
| 370,261 | 16 | 344 | 6 | 61 |
| 492,113 | 17 | 407 | 6 | 56 |
| 1,357,201 | 50 | 1,033 | 9 | 49 |
| 2,010,733 | 50 | 1,098 | 9 | 54 |

The second scan uses the first prime strictly above \(x+j\lfloor\sqrt{x}\rfloor\) for \(x=10^8,10^9,10^{10},10^{11},10^{12}\) and \(j=0,32,64\), with \(L=8H\). These are 15 deliberately spaced samples with a different reference. Pooled, the reversal costs less than splitting \(P+C\) at 11 of 15 starts and less than separately bounding every \(C_s\) at all 15. Box 1 favors reversal at all 15. Box 2 has 8 wins, 5 losses and 2 ties against \(P+C\). The pooled worst separate costs are .01827 direct, .14483 direct split by least prime, and .00276 reversed. The pooled \(\delta W\log p/H\) ranges from \(-.00344\) to \(+.00288\), with zero failures at the diagnostic threshold.

At \(p=1{,}000{,}000{,}000{,}039\), box 2 has 1,430 prime pairs and \(q\in\{11,13,17,19,23\}\). In the short window there are 21,439 labelled cofactors with at least three distinct prime divisors below \(q\), 153 single-divisor hits with \(qrt>D\), and 26 surviving one-prime crossings after the smaller divisors are summed. This same box is a genuine direct win, .00012 versus .00019. Independently grouping by the least prime and by inclusion–exclusion gives exactly the same integer rough counts. The signed first-crossing formula was independently evaluated on both intervals at the first start of each decade.

## Next proof target

Keep the lower-bound calculation signed through each first crossing. Start with the negative, single-crossing term in the box-2 wedge \(2u+v>37/75\). Write its comparison as an upper estimate for \(q r t k\) with \(t=P^-(\ell)\), retain the ordering \(t<q<r\), and use a role reversal only on the pieces where its two estimated terms fit the available loss budget. The example of exponent .512 identifies a concrete piece that needs a different input from direct bilinear grouping. Box 1 begins with the positive two-prime crossings and their subsequent alternating terms. A uniform bound must also control these and the other regions of the full weight. The computations establish neither a uniform bound on \(W\) nor a prime in each window. No RH or GRH assumption enters this reduction.

Run both scripts from the repository root with Python 3.10+ and NumPy. The first exhaustively checks the identities and independently enumerates all short counts at the nine record starts, 65,537 and the last prime in range. It also checks both references at the selected starts below 100,000. The second uses segmented least-prime sieving and exact integer divisor sums. [Exhaustive scan](b1_06_harman_cofactor.py) · [Larger-window scan](b1_06_harman_sparse.py)
