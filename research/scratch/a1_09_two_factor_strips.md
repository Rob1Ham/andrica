# A1_09. Two factor ranges for the high-frequency Perron integral

At the square-root scale, two applications of the sparse mean-square theorem and one bound on an individual arithmetic factor suffice in the following cases. Write \(a=\log_x A,\ b=\log_x B,\ c=\log_x C\) for the lengths in \(F(s)=A(s)B(s)C(s)\).

| Factor lengths, up to the support convention below | Arithmetic input for the individual factor \(C(s)\) | Bound on \(\int_{T_0\le\lvert t\rvert\le T}\lvert F(it)M(it)\rvert\,dt\) |
|---|---|---|
| \(0.510\le a\le0.520,\ 0.445\le b\le0.455,\ c=1-a-b\) | An untwisted sum over primes on \((C,C']\), \(C'\le2C\) | \(\ll Rx\exp(-\tfrac12(\log x)^{1/5})\) |
| \(0.445\le a,b\le0.455,\ c=1-a-b\) | The short Heath-Brown correction with coefficient \(\xi_0(n)\Lambda(n)1_{n\notin\mathbb P}\) | \(\ll Rx^{1-0.015}\) |

Both estimates are unconditional on paper. The first imports Järviniemi's pointwise prime-sum estimate as a separate analytic input. The second needs only the elementary count of proper prime powers in the individual factor. Both are uniform over the exceptional-grid polynomial \(M\). These estimates bound the high-frequency integral itself on their respective subclasses. [Järviniemi, Lemmas 4.4, 5.2–5.3 and Proposition 6.1](https://arxiv.org/pdf/2212.10965) · [Kernel-checked sparse mean square](../../Andrica/SparseDirichletMeanSquare.lean)

## Hypotheses and the source reduction

Use the paper's \(S=\exp((\log\log x)^{17})\), \(T=\sqrt x\,S^2\), lower frequency \(T_0\) from (1.7), and \(R=x^{0.07+\nu}\), with \(0<\nu<0.01\) fixed and the usual integer rounding. The \(R\) distinct integers of \(M(s)\) belong to \([x/H_0,3x/H_0]\), \(H_0=\sqrt x/(\log\log x)^4\), and their coefficients have modulus one. These labels lie in \([1,T]\) eventually. \(R^3\le T\) eventually as well.

For a term of (4.16) we retain Information 4.15, including its dyadic ranges, factor- and product-length restrictions, and the exclusion of near-special subproducts. \(A,B\) group original factors, all shorter than \(L_\zeta=x^{1/4}\); the proof needs their coefficient caps \(S^{o(1)}\) from Lemma 5.3(ii). \(C\) here is **one original arithmetic factor**, of length at least \(z_1=\exp(\log x/(\log\log x)^5)\) and less than \(L_\zeta\). The two kinds of \(C\) above occur among the permitted coefficient functions. A term need only be considered when it admits the specified grouping. No coverage of every term of the sieve decomposition is asserted. The paper uses nominal products of dyadic lower lengths. The maximum indices of \(A\) and \(B\) can therefore be \(A S^{o(1)}\) and \(B S^{o(1)}\). The same proofs allow \(ABC=xS^{o(1)}\), with the corresponding \(o(1)\) change to \(c\). For the exact exponent gate take \(ABC=x\). [Information 4.15 and Definition 4.16](https://arxiv.org/pdf/2212.10965#page=25)

Proposition 6.1(i) grants Claim 5.1 in the larger region \(A,B\ge x^{0.43}\), \(A,B,C\ge z_1\), provided \(F\) has no zeta factors under Definition 4.16. Its proof first controls the frequencies where a constituent has size at least its length to the \(4/5\), via Lemma 5.8. This is an integrated exceptional-frequency estimate, not a pointwise ceiling. It partitions the remaining frequencies by the three sizes, applies the sparse mean square to \(BM\) in (5.8), and applies Huxley's large-value bound (5.9) to \(A\) and a power of \(C\). The interpolation in (6.2)–(6.4) chooses that power according to the length of \(C\); distance from the special product lengths provides slack. The paper's special comparison notation (1.8) demands a positive power of \(S\) in savings. Neither route below needs the large-value theorem or the \(4/5\) reduction. [General proof of Proposition 6.1(i)](https://arxiv.org/pdf/2212.10965#page=34)

## The mean-square calculation

Let \(Q(s)\) have coefficients bounded by \(K_Q\) and maximum support index \(N\). For \(L\) distinct integer labels up to \(T\) with unit phases, denote their polynomial by \(M_L\). If \(L^3\le T\), A1_05 supplies, for any fixed \(\epsilon>0\),
\[
\int_0^T |Q(it)M_L(it)|^2\,dt
\ll_\epsilon K_Q^2 N^2 L^2
\left[1+(NT)^\epsilon T/(NL)\right].
\tag{1}
\]
The fixed constant on the diagonal term has no power loss. For \(Q=A\) use the one label \(m=1\); for \(Q=B\) use \(M_L=M\). Take \(\epsilon=1/1000\). In comparing each correction to its own diagonal term, \(N^{\epsilon-1}\) decreases with \(N\). One can use the deterministic cutoff \(\lceil A2^{d_A}\rceil\ge A\) for \(A\), and similarly for \(B\), where \(d_A,d_B\) count original factors. The excess cutoff affects each diagonal by at most \(S^{o(1)}\). With \(\tau=\log_x T\in[.5,.501]\) eventually and \(\rho=\log_x R\in[.07,.08]\) eventually, the two correction exponents are bounded by
\[
d_A=\tau-a+.001(a+\tau),\qquad
d_B=\tau-b-\rho+.001(b+\tau).
\]
The absolute values on negative frequencies give identical estimates after conjugating coefficients. By Cauchy–Schwarz on each sign and the two whole-interval bounds (1),
\[
I_{\rm high}\ll S^{o(1)} A B R\,
x^{(\max(0,d_A)+\max(0,d_B))/2}
\sup_{T_0\le|t|\le T}|C(it)|.
\tag{2}
\]
The extra symbols \(\rho,\tau\) describe the scales here, not the sparse polynomial or divisor count. [Canonical mean-square reduction and its normalization](a1_05_two_lengths.md)

**Untwisted prime factor.** On the first rectangle \(d_A\le-.0079\) and \(d_B\le-.013\). The underlying short prime sum satisfies \(\sup|C(it)|\le C\exp(-(\log x)^{1/5})\) eventually by the prime case of Lemma 5.2, using the Vinogradov–Korobov zero-free region in its proof. This holds for arbitrary allowed dyadic upper endpoint \(C'\le2C\). Since \(\log S=(\log\log x)^{17}=o((\log x)^{1/5})\), substitution in (2) yields the first bound, including the nominal-product tolerance. This supplies a non-zeta prime-factor interface for the existing Lean mean square. An implementation with no imported pointwise prime estimate would still have to prove that analytic input. [Järviniemi, Lemma 5.2](https://arxiv.org/pdf/2212.10965#page=26)

**Proper-prime-power factor.** The function \(g(n)=\Lambda(n)1_{n\notin\mathbb P}\) supplies \(\log q\) only on \(n=q^e,\ e\ge2\), and \(|\xi_0(q^e)|\le1\). Hence for every real \(t\),
\[
|C(it)|\le\sum_{C<q^e\le2C,\ e\ge2}\log q
\le\sqrt{2C}\,\log_2(2C)\log(2C).
\]
For each exponent there are at most \(\sqrt{2C}\) bases; this count is uniform under every choice of \(\xi_0\) allowed here. On the second rectangle \(d_B\le-.013\) as before. Even though \(d_A>0\), (2) gives a power saving with exponent at least
\[
\frac{1-a-b-\max(0,d_A)}2
=\frac{1-b-\tau-.001(a+\tau)}2\ge .021.
\]
All subpower support, coefficient, and logarithmic factors fit into the difference down to .015. In particular the same bound applies to this case even on \(|t|\le T\). This mechanism applies to the correction in the actual Heath-Brown prime decomposition. Its proper-power support is absent for the principal prime sum or the other dense non-zeta weights. [Definition and role of the correction in Lemma 4.4](https://arxiv.org/pdf/2212.10965#page=15)

## Gate −1

For (2), retaining the support lengths, bounded coefficients, dyadic prime supports and separated factorization while dropping the arithmetic phase condition on \(C\) does not imply any fixed \(S\)-saving. Choose an interior \(t_*\in[T_0,T]\), give each selected prime \(q\) in each constituent coefficient \(q^{it_*}\), and similarly multiply each sparse label by \(m^{it_*}\). For an example with the first rectangle's lengths, take the six prime-block exponents
\[
(.161,.173,.181),\quad(.217,.233),\quad .035.
\]
The grouped exponents are \((.515,.450,.035)\). Choose all prime intervals \([x^\alpha,(16/15)x^\alpha]\). Their product is supported in \([x,2x]\) and, being disjoint for large \(x\), gives coefficients of absolute value at most one even after grouping. Every constituent is shorter than \(L_\zeta\) and is supported on primes larger than \(z_1\). On \(|t-t_*|\le 1/4\), after rotating each factor separately, the arguments of its terms vary by at most \(\log(16/15)/4\), and by at most \(\log3/4\) for the sparse polynomial. The prime number theorem on the six fixed-relative intervals gives an integral \(\gg Rx/(\log x)^6\) on this half-unit window, exceeding \(Rx/S^\epsilon\) eventually. One may alternatively keep nonnegative coefficients, by choosing a most populated angular sector at \(t_*\) from eight sectors independently in each prime block. This passes prime support, coefficient caps, length and product tests and violates the untwisted full-prime-block hypothesis. It tests the relaxed inequality (2); no converse for the full list of unaltered arithmetic polynomials is implied. [Earlier arbitrary-coefficient alignment test](a1_06_interval_transfer.md)

For the balanced proper-power case, deleting the support hypothesis without replacing its saving leaves the two-square argument with \(d_A/2\simeq.025>0\) at \(a=b=.45\). For example take three prime blocks with distinct interior exponents summing to .45 in each of \(A,B\), and a .10 prime block in \(C\). The same phase model on these fixed-relative intervals rules out *any* fixed power saving under the relaxed amplitude and support-length conditions. With the actual untwisted prime block in that balanced region, the pointwise subpower bound alone cannot absorb a debit \(x^{.025}\).

## Gate 0 and decision

The [finite verifier](a1_09_two_factor_strips.py) checks 2,662 rational exponent tuples per rectangle with steps .001 in \(a,b,\rho\) and both endpoints for \(\tau\). All 5,324 checks pass. Each stated uniform exponent bound also follows from the displayed affine inequalities at the corners, so interior points do not depend on a grid assumption. The inequalities concern the unresolved integral's gain and the off-diagonal losses, not prime counts in Andrica windows.

At the nine record-prime scales \(7,23,113,1327,31397,370261,492113,1357201,2010733\), the proper-power lengths \(\lfloor x^{.1}\rfloor\) are only \(1,1,1,2,2,3,3,4,4\). The verifier adds parameter scales \(10^{30},10^{45},10^{60}\), enumerates all prime powers twice, and imposes the four experimental integer roughness cutoffs \(2,3,5,17\). All 48 support and weighted upper bounds pass, including 30 empty supports and 342 incidences summed over the possibly overlapping tests. At \(C=10^6\) the four support sizes are 66, 65, 64, 62. These are factor tests, distinct from short prime-window observations.

A separate diagnostic evaluates the actual prime-block amplitude at \(C=\lfloor x^{.035}\rfloor\) and \(t=2^{30},2^{31},2^{32}\). At the nine record scales and \(x=10^{30},10^{60},10^{90}\), 29 of 36 probes exceed \(0.75\) times the number of terms; all nine record-scale blocks contain only one prime. At \(C=1412\) there are 187 primes, and the three squared relative amplitudes are .004899, .001491 and .001630. All 12 twisted controls attain one at their alignment point, exactly. The script encloses each squared relative amplitude with width below \(10^{-20}\) via outward log and trigonometric enclosures. The finite .75 threshold concerns coherent addition at the selected frequencies and supplies no onset for Lemma 5.2.

Keep the two-square reduction for asymmetric prime factors and for the balanced proper-power correction. The genuine balanced *prime* factor requires a large-value or comparable input beyond these two mean squares. The paper treats it as part of the larger exceptional-set proof. Neither subcase addresses a possible isolated prime-free window.
