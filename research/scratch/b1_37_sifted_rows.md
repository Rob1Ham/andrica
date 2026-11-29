# B1_37. Sifted divisor rows and shared prime labels

**Result on paper.** A bounded change applied consistently to every occurrence of a prime label \(r\le AH\), with \(A\) fixed, cannot hide the removal of order \(H\) terminal log mass while preserving the ordinary B1_31 divisor estimates. This includes every label that occurs twice and also the single-hit labels through \(AH\). Even when arbitrary changes at larger proper labels are admitted, deleting \(cH\) requires at least \((c-o(1))H\) of absolute change on larger single-hit labels with cofactors free of every fixed set of small primes. The statement holds at every sufficiently large start, with the order of limits below. It constrains reweightings of an existing prime window. A genuinely empty window has no terminal mass to remove.

## A row combination with small common-label response

Let \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\). Use an admissible fixed B1_31 cutoff pair, \(M=\lfloor p/\lfloor p^\gamma\rfloor\rfloor\), \(K=\lfloor p^\kappa\rfloor\), and \(J_r=(p/r,(p+H)/r]\cap[1,M]\cap\mathbb N\). For an odd squarefree \(Q\), put \(V=\phi(Q)/Q\), \(g(j)=1_{(j,Q)=1}\), and \(f(j)=(-1)^{j-1}g(j)\). These are exact row coefficients,
\[
f(j)=\sum_{d\mid Q}\mu(d)(1_{d\mid j}-2\,1_{2d\mid j}),\qquad f(1)=1.
\]
For fixed \(Q\), every row used is available eventually. For every fixed \(A\ge1\), the following bound holds uniformly as the integer start \(p\to\infty\):
\[
\limsup_{p\to\infty}\frac1H\sum_{\substack{r\le AH\\ r\ {\rm prime}}}
  \log r\,\left|\sum_{j\in J_r}f(j)\right|
  \ll_A V\log(2/V)+Q^{-1}.
\tag{1}
\]
In particular this is \(O_A(\sqrt V)\), and taking \(Q\) through odd primorials makes it tend to zero. The absolute value admits the adversarial sign of each complete prime column. [B1_31 harmonic row estimates](b1_31_visible_cofactor_rows.md) · [B1_36 alternating columns](b1_36_alternating_labels.py)

**Variance over a complete period.** Write \(G_m(x)=\sum_{i=1}^m g(x+i)\), with \(x\) uniform mod \(Q\). Its mean is \(mV\). By the Chinese remainder theorem, the absolute normalized Fourier coefficient of \(g\) at any character of exact denominator \(d\mid Q\) is \(V/\phi(d)\). Indeed each nontrivial local character has coefficient \(-1/\ell\), and the trivial local coefficient is \(1-1/\ell\). For \(D_m(t)=\sum_{u=1}^m e^{2\pi\mathrm i u t}\), discrete Parseval on a complete period \(d\) gives \(\sum_{a=1}^{d-1}|D_m(a/d)|^2=s(d-s)\le dm\), where \(s=m\bmod d\). This follows also by counting pairs of equal residues among \(1,\ldots,m\). Enlarge the primitive characters at each \(d>1\) to all nonzero ones. The resulting variance bound is
\[
\operatorname{Var}(G_m)\le mV^2\prod_{\ell\mid Q}\left(1+\frac{\ell}{(\ell-1)^2}\right)
=mV\prod_{\ell\mid Q}\left(1+\frac1{\ell(\ell-1)}\right)<2mV .
\]
The last product is at most \(\exp(\sum_{n\ge3}1/(n(n-1)))=e^{1/2}\).

For \(S_m(x)=\sum_{i=1}^m f(x+i)\), fix the parity of \(x\). The odd and even positions form two progressions of step 2. Multiplying each progression by the inverse of 2 mod \(Q\) preserves coprimality and gives consecutive shifts uniform mod \(Q\). Their joint distribution need not be independent. The squared difference of the centered sums has expectation at most \(4mV\) by Cauchy–Schwarz. The squared conditional mean is at most \(V^2\). Consequently for \(m\ge1\),
\[
{\bf E}_{x\bmod 2Q}|S_m(x)|\le \min\{mV,\sqrt{5mV}\}.
\tag{2}
\]
The first bound follows directly by discarding the alternating signs.

**Prime upper bound for quotient residues.** Put \(P=2Q\). Consider a fixed band \(B=(H/(L+1),H/L]\), \(L\ge1\), or \(B=(H,AH]\) when \(A>1\). For every residue \(a\bmod P\),
\[
\#\{r\in B:r\ {\rm prime},\ \lfloor p/r\rfloor\equiv a\bmod P\}
 \le C_0\frac{|B|}{P\log p}+o_{P,L,A}(H/\log p)
\tag{3}
\]
with an absolute \(C_0\). This is an upper bound and does not assume asymptotic equidistribution of the primes. To prove it, impose \(d\mid r\) first. For \(r=dt\), the residue is detected exactly by \(\{p/(Pdt)\}\in[a/P,(a+1)/P)\). Thus the number of such integers \(r\) is \(|B|/(Pd)+O_{P,L,A}((p/d)^{1/3}+1)\). Here is the discrepancy bound with endpoints included. On \(t\asymp N\asymp_{L,A}\sqrt p/d\), set \(X=p/(Pd)\). When \(N\le X^{1/3}\), count terms. Otherwise Erdős–Turán with \(J\asymp N/X^{1/3}\) and the second derivative test at frequency \(h\) give an error
\[
\ll N/J+\sqrt{JX/N}+N^{3/2}/\sqrt X+\log(2J).
\]
Since \(N\ll_{P,L,A}\sqrt X\), this is \(O_{P,L,A}(X^{1/3}+1)\). Boundedly many dyadic pieces suffice for fixed band endpoints. The half-open discrepancy includes the case \(Pdt\mid p\). [Reciprocal-phase derivation](b3_02_fermat_centers.md) · [Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

Apply the ordinary one-dimensional upper linear sieve to this set of integers \(r\), with local density \(1/d\), level \(p^{1/20}\) and sifting bound \(p^{1/40}\). The total absolute remainder through that level is \(O_{P,L,A}(p^{11/30}+p^{1/20})\), still \(o(H/\log p)\) under a fixed divisor-power weight. Primes in the band exceed the sifting bound eventually. The sieve ratio 2 and the Mertens product give an absolute leading factor in (3) independent of the band, \(P\), and \(A\). Only the power-saving error needs parameter-dependent constants. This proof also works at fixed integer modulus \(P\) of any parity. [Matomäki and Zuniga-Alterman, Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3)

**Summing the bands.** First discard \(r\le H/Q^2\). The sum of \(f\) over any interval is at most \(2^{\omega(Q)}\le Q\) in absolute value, since each odd \(d\mid Q\) contributes an alternating sum of magnitude at most one over its multiples. This includes truncated \(J_r\). The prime number theorem gives \(O(H/Q)\) total weighted cost at fixed \(Q\). In each remaining fixed band for sufficiently large \(p\), \(r\gg_{Q,A}\sqrt p\), so \((p+H)/r<M\) and \(J_r\) is complete. Its start follows \(x=\lfloor p/r\rfloor\) and its length is \(L\) or \(L+1\) (zero or one on \(r>H\)). Bound the choice of length by adding the absolute sums for the two possibilities; no independence of length and residue is needed. Apply (3) to the \(P\) possible starts and then (2). After division by \(H\), the main bound is a constant times
\[
(A-1)V+\sum_{L\ge1}\frac{\min\{(L+1)V,\sqrt{5(L+1)V}\}}{L(L+1)}.
\]
Splitting at \(L=1/V\) gives \(O_A(V\log(2/V))\). Only finitely many bands and residues were used before the \(p\)-limsup. This proves (1).

## What remains possible with additional single-hit changes

Suppose the original and changed common-label masses satisfy the B1_31 row budgets at one fixed admissible cutoff pair. Write \(\delta_r\) for the change in log mass at *each* incidence with label \(r\), and \(D_p=-\sum_{r\in I,\ r\ {\rm prime}}\delta_r\) for net terminal deletion. Linear combinations of finitely many divisor rows have total change \(o(H)\). Assume \(|\delta_r|\le C\log r\) on \(r\le AH\), with fixed \(C\). For large \(p\) none of these is terminal. If all other proper labels are fixed, (1) first at fixed \(Q\), then \(Q\to\infty\), gives \(|D_p|=o(H)\). A label contributing twice has \(r\le H\), so this includes arbitrary signed changes on all shared labels simultaneously.

A bounded-amplitude variant isolates the residual even when larger proper prime labels can change without a uniform size bound. Fix \(B\ge1\). Choose a squarefree integer \(R\) composed of odd primes greater than \(B\) such that \(v_R=\phi(R)/R\le1/2\). Such a finite \(R\) exists by divergence of the reciprocal prime sum. Define
\[
h(j)=1_{2\nmid j}
\begin{cases}
1,&(j,R)=1,\\
-v_R/(1-v_R),&(j,R)>1 .
\end{cases}
\]
Its period is \(W=2R\), its mean is zero, \(h(1)=1\) and \(|h|\le1\). Inclusion-exclusion expands it as a finite sum of divisor-row indicators. Choose odd \(Q\) coprime to \(W\) containing every odd prime \(\le B\), then enlarge \(Q\) through the other primes outside \(W\). The mark \(F(j)=h(j)g(j)\) is another finite sum of rows, \(F(1)=1\), and \(F(j)=0\) whenever \(j>1\) has a prime factor \(\le B\).

For completeness, fix \(x\bmod W\) and split an interval of \(m\) consecutive integers into the \(W\) progressions with common difference \(W\). Multiplication by \(W^{-1}\bmod Q\) reduces each to the rough variance calculation above. Cauchy–Schwarz over the \(W\) residue classes gives conditional variance at most \(2WmV\). The conditional mean is \(V\sum_{i=1}^m h(x+i)\), whose square is at most \(V^2 Wm\), by periodicity, zero mean and \(|h|\le1\). Thus (2) holds for this mark with \(\sqrt{3WmV}\) in its second term. In (3) use period \(WQ\). For \(r\le H/(WQ)^2\), each interval sum is at most \(WQ\) by periodicity, giving \(O(H/(WQ))\). The fixed-\(W\) analogue of (1) therefore also tends to zero as \(Q\to\infty\).

For \(A\ge1\), each \(r>AH\) appears at most once. The terminal contribution to the row combination is exactly \(-D_p\). The triangle inequality and \(|F|\le1\) now imply that, if \(\liminf D_p/H\ge c>0\), then for **every fixed \(A,B\)**,
\[
\liminf_{p\to\infty}\frac{1}{H}
\sum_{\substack{r>AH,\ r\ {\rm prime},\ jr\in I\\1<j\le M,\ P^-(j)>B}}
|\delta_r|\ \ge c .
\tag{4}
\]
Take \(p\to\infty\) with \(A,B,R,Q\) fixed before sending \(Q\to\infty\). The residual set on the left is independent of \(Q\); dropping its extra coprimality conditions only enlarges the bound. Thus even unrestricted signed changes at any fixed set of small proper cofactors, including the compensators \(j=2,4,6\) in B1_32, cannot fund a macroscopic deletion with bounded shared-label changes. A fixed \(B\) gives no power-scale roughness \(P^-(j)>p^\alpha\). [Finite B1_32 compensators](b1_32_shared_labels.md)

## A consequence for genuine prime counts

Fix $A\ge1$, $B\ge2$ and any fixed odd prime $\ell>B$. Let $S_{\ell,B,A}(p)$ sum $\log r$ over genuine primes $r>AH$ with $jr\in I$, $1<j\le M$, $P^-(j)>B$ and $\ell\mid j$. Each such $r$ occurs once. Without changing any weights, the preceding argument gives a one-sided inequality uniformly in the integer start:
\[
\limsup_{p\to\infty}\frac{T_1-(\ell-1)S_{\ell,B,A}(p)}H\le0.
\]
Use $h(j)=1_{j\ \mathrm{odd}}(1-\ell\,1_{\ell\mid j})$, a fixed mean-zero mark of period $2\ell$ with $h(1)=1$. Multiply by $g_Q$, taking $Q$ odd, coprime to $\ell$, divisible by all odd primes through $B$, and then growing through primes outside $2\ell$. Dividing $h$ by $\ell-1$ puts it within the bounded-mark estimate. The harmonic reference for these rows, divided by $H$, tends to $V_Q\log(\ell)/2$ for fixed $Q$. Indeed the odd harmonic sum up to $M$ minus that up to $M/\ell$ tends to $\log(\ell)/2$. Expanding $g_Q$ multiplies the limit by $\sum_{d\mid Q}\mu(d)/d=V_Q$, since $h(dj)=h(j)$ for each such $d$. The B1_31 row errors give $o_Q(H)$, and (1) for the fixed mark controls all $r\le AH$. Among larger proper singletons, the negative coefficient has magnitude $\ell-1$ and can occur only in $S_{\ell,B,A}$. Keep the terminal contribution and discard the positive proper terms in this upper bound for $T_1$. Send $p\to\infty$ first, then $V_Q\to0$.

At $A=B=2$ the verifier checks the unpadded inequality at all nine record starts and 9,000,000,001. Three of ten fail for each of $\ell=3,5$. At the largest start the normalized terminal mass is 1.001081, and the two scaled partner masses are 3.418655 and 3.909159, rounded to six decimals. This forces a supply of actual composite sites when a window has many primes. At a genuinely empty window its left terminal term is zero, so an argument for Andrica would need a bound in the opposite direction.

## Finite gates and comparison with B1_36

The [verifier](b1_37_sifted_rows.py) uses the two genuine cofactor endpoints for \((\gamma,\kappa)=(1/3,1/4)\) and \((1/12,.41)\), checks prime starts and factors their entire Andrica windows. For each prime through \(2H\) it computes the exact sum over proper \(j\in J_r\). Two printed capacities are the sum of the absolute coefficients times \(\log r/H\), restricted either to labels with at least two proper hits, or to every proper label through \(2H\). These are independent columnwise maxima for a single signed mark under \(|\delta_r|\le\log r\). Enforcing all row constraints jointly can reduce them. The code marks exactly where \(2Q\le K\), so all the tested mark's rows are available.

The table uses the first cofactor endpoint. The final two columns show the shared-label capacity with \(Q=1,105\). The \(Q=105\) column uses rows through 210; among these displayed starts only the last has all such rows at the first cutoff.

| \(p\) | \(H\) | \(K\) | \(Q=1\) | \(Q=105\) |
|---:|---:|---:|---:|---:|
| 7 | 6 | 1 | .11552 | .29863 |
| 23 | 10 | 2 | 0 | 0 |
| 113 | 22 | 3 | .16161 | .28590 |
| 1,327 | 73 | 6 | .20410 | .18101 |
| 31,397 | 355 | 13 | .17979 | .34370 |
| 370,261 | 1,217 | 24 | .18756 | .41232 |
| 492,113 | 1,404 | 26 | .21122 | .45375 |
| 1,357,201 | 2,330 | 34 | .18961 | .45614 |
| 2,010,733 | 2,837 | 37 | .22162 | .45465 |
| 9,000,000,001 | 189,737 | 308 | .23677 | .50965 |

Across \(Q=1,3,15,105,1155\), 49 of 100 cutoff/start/mark cases have all rows available. In 55 of 100 the shared-label capacity exceeds \(0.3H\). Among the 80 comparisons with \(Q>1\), the shared-label capacity is demonstrably higher than the alternating B1_36 value in 74 cases and lower in three. In the remaining three the enclosed values coincide to the stated resolution. Sifting individual periods need not improve finite shared-label bounds. At the largest start under the auxiliary endpoint \(K=12057\), all five marks are available. For \(Q=1,3,15,105,1155\) the capacities over *all* proper labels through \(2H\) are \(1.23441,1.09634,1.04088,.97643,.93926\) times \(H\), whereas the shared-label capacities are \(.24164,.43621,.51202,.52178,.52744\) times \(H\).

The exact checks include 176 rough variances, 352 signed variances, 1,864 Dirichlet-kernel identities, and 345,900 prime columns. For the bounded mark take \(B=2,R=105,Q=1,11,143\); check 32,550 complete-period entries against the divisor representation and 21 signed second moments. Full-site factorization is checked against the prime-column endpoints on the large start, and the signed sums are also reconstructed site by site at the nine records. A further 6,583,432 integer comparisons test shifted-floor residue detection including endpoint conventions. For \(Q=1,3,15,105\), the six bands \(L=0,\ldots,5\) were also scanned for prime counts, with \(A=2\). On the 74 histograms containing at least four primes per residue on average, three fail the finite diagnostic \(\max_a N_a\le4\,|B|/(2Q\log p)\), with integer-endpoint band widths. That diagnostic fixes a smaller coefficient than the proof of (3) and drops its error. All logarithmic capacities use 55-digit decimal logs bracketed in units of \(10^{-20}\), with enclosing normalized widths below \(10^{-15}\). Table entries are rounded. Run `python3 -B research/scratch/b1_37_sifted_rows.py`.

**Decision.** Retire bounded signed compensation on shared labels and bounded multiples of \(H\) as the sole mechanism. A surviving common-label model must fund the entire macroscopic deletion through the single-hit, increasingly rough cofactor family in (4), while keeping all divisor rows within budget. The next discriminating test is whether that family can support a feasible signed transfer under the other arithmetic constraints at the same starts. Equation (4) supplies no lower bound for primes in an isolated empty window.
