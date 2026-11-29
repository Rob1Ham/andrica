# B1_41. Which proper cofactors still enter the mixed prime count?

Fix \(1/2<\theta<3/5\), let \(p\) be a prime start, \(H=1+\lfloor2\sqrt p\rfloor\), \(Z=\lfloor p^\theta\rfloor\) and \(J=\lfloor p/Z\rfloor\). Use the marked semiprimes, weights, strict partner semicircle \(B_s\), total mark mass \(W\), prime-partner mass \(M\), and \(N=H/\log p\) from B1_40. Write \(F(m)=\sum_s w_s1_{m\in B_s}\). For \(W>0\) the unconditional paper reduction is
\[
 \frac{M}{WN}=\frac12-
 \frac{1}{WH}\sum_{2\le j\le J}\left(
 \sum_{\substack{p<jq\le p+H\\q\ {\rm prime}}}
 F(jq)\log q-\frac{WH}{2j}\right)+o_\theta(1).                 \tag{1}
\]
The error tends to zero uniformly in the start and the mark weights. For any fixed positive slack one may choose \(\theta\) so that the remaining integer cofactors have size at most \(p^{2/5+\mathrm{slack}}\) eventually. The upper bound on their *combined* excess remains unresolved. [Signed target](b1_40_mixed_pairs.md) · [Earlier unweighted reduction with cutoff \(p^{1/3}\)](b1_26_divisor_balance.md)

## Prime divisors in a cropped physical interval

For all \(p\le u\le v\le p+H\) and each fixed \(0<\theta<3/5\) there is \(\sigma>0\) with
\[
 \sum_{d\le Z}\Lambda(d)
 \left(\lfloor v/d\rfloor-\lfloor u/d\rfloor-(v-u)/d\right)
 \ll_\theta p^{1/2-\sigma}.                                    \tag{2}
\]
The \(3/5-\epsilon\) range has a classical antecedent. Baker and Harman recall the full-length square-root-interval formula to error \(O(\sqrt p)\). For (1) we need the exact reference and \(o(\sqrt p)\), uniformly when the positions of the two endpoints depend on the mark. Here is the derivation used for that purpose. The single-endpoint sawtooth bound in Liu–Wu–Yang (4.3) is an independent check up to fixed exponents below \(4/7\). [Baker–Harman, introduction and Lemma 2](https://assets.cambridge.org/97805215/15382/excerpt/9780521515382_excerpt.pdf) · [Liu–Wu–Yang, Lemma 2.2 and Proposition 4.1](https://arxiv.org/pdf/2105.10844#page=5)

Put \(D\asymp p^\beta\) and divide \(d\le Z\) into dyadic blocks. Below \(p^{1/2-\epsilon_0}\) use the elementary bound one for the floor discrepancy and Chebyshev's estimate. Elsewhere apply Vaughan's identity to the bounded crop in each block. Take both Vaughan cutoffs of order \(D^{1/3}\). In the convolution term with two truncated variables, group them as a single divisor \(m\ll D^{2/3}\). If \(m>D^{1/3}\), both \(m\) and its complement have length between constant multiples of \(D^{1/3}\) and \(D^{2/3}\), so this piece belongs to Type II. The remaining Type I terms have an outer variable \(m\ll D^{1/3}\) and inner coefficient \(1\) or \(\log n\). Its Type II terms have both variables of length between constant multiples of \(D^{1/3}\) and \(D^{2/3}\), with separate divisor-bounded coefficients. The identity applies with the floor discrepancy and any restriction on the product as test function. Where symmetric Type II factors straddle the geometric mean in one dyadic box, designate the shorter dyadic side. The \(O(1/\log p)\) endpoint changes in all exponents are harmless.

Use \(\psi(y)=\{y\}-1/2\), so that the discrepancy is \(\psi(u/d)-\psi(v/d)\), including integer endpoints. Truncate Vaaler's polynomial at \(L\asymp p^\xi\max(1,D/H)\). The constant Fejér mode costs \(p^{o(1)}D/L\). For the nonzero Type I modes of frequency \(h\), the inner sum on \(n\asymp D/m\) has second derivative of size \(\asymp T/(D/m)^2\), \(T=h x/D\), \(p\le x\le p+H\). The second-derivative estimate on any crop is \(\ll T^{1/2}+(D/m)T^{-1/2}\). Partial summation handles the log. Multiplying by the outer coefficients and summing the Vaaler or Fejér coefficients costs \(p^{o(1)}\) times \(D^{1/3}T^{1/2}+DT^{-1/2}\), maximized termwise over the frequencies. For \(\beta\ge1/2\) its two exponents are at most \(\beta/3+1/4+\xi/2\) and \(3\beta/2-1/2\). Both are strictly below \(1/2\) even at \(\beta=3/5\). They remain strictly below in a small fixed neighborhood below \(1/2\).

In Type II write \(s\) for the exponent of the shorter variable. Thus \(\beta/3\le s\le\beta/2\) up to dyadic endpoint errors. The separated sum estimate in B3_04 applies, now with the Vaughan coefficients on both sides. Product restrictions \(a<mn\le b\) may be removed by truncated Perron inversion at half-integer endpoints. With height \(p^B\) and real part \(1/\log p\), the separable twists have total absolute integration weight \(O_B(\log p)\). Distinct integer products lie at least \(1/2\) from either endpoint, giving error \(O(p^{-B+O(1)})\) for fixed large \(B\). For the positive Fejér majorant use the absolute values of the two original coefficient factors before completing the crop.

More explicitly, in a frequency block \(h\asymp K\), Robert–Sargos's four terms, after removing \(KD p^{o(1)}\), are
\[
 p^{(1-2\beta-s)/4},\quad (Kp^{\beta-s})^{-1/4},\quad
 p^{-s/2},\quad (Kp^{1-\beta})^{-1/2}.
\]
For the principal sawtooth terms compare the two endpoints directly or integrate their exponential difference over \([u,v]\). Thus the multiplier after removing \(D\) is at most \(O(\min(1,KH/D))\). The additional factor \(1/(mn)\) from differentiation separates. For the Fejér errors the multiplier is \(O(K/L)\); bounding the two endpoints separately suffices. When \(\beta\ge1/2\), taking the decreasing factors at \(K_0\asymp D/H\) bounds all blocks up to \(p^{O(\xi)}\). The four exponents relative to \(p^{1/2}\) are at most
\[
 (2\beta-1-s)/4,\quad(2\beta-3/2+s)/4,\quad
 \beta-1/2-s/2,\quad\beta-3/4 .
\]
They are strictly negative for \(\beta\le\theta<3/5\): use \(s\ge\beta/3\) in the first and third terms and \(s\le\beta/2\) in the second. For \(\beta\) just below \(1/2\) take \(K_0=1\) and use continuity of the strict margins. Choose \(\epsilon_0,\xi\), then the arbitrarily small power losses, to preserve those margins. Summing the blocks proves (2). At the endpoint \(3/5\), the shorter exponents \(1/5\) and \(3/10\) exhaust different bounds in this argument. [Separated frequency estimate](b3_04_factorable_sieve.md) · [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

## The exact arithmetic behind the residual

Each \(B_s\) consists of at most two integer intervals. Its exact number of sites is \(L_H=\lfloor(3H-1)/4\rfloor-\lfloor H/4\rfloor=H/2+O(1)\), independent of \(s\). Use endpoints just before the first site and at the last site of each component. Sum (2) weighted by \(w_s\). On interchanging sums, the observed small prime powers contribute
\[
 WL_H\sum_{d\le Z}\frac{\Lambda(d)}{d}
                   +O_\theta(Wp^{1/2-\sigma}).
\]
Meanwhile \(\sum_m F(m)\log m=WL_H\log p+O(W)\). The identity \(\log m=\sum_{d\mid m}\Lambda(d)\) now leaves primes \(q>Z\) and the higher powers \(q^e>Z,\ e\ge2\). For the latter put \(j=m/q^e\le (p+H)/Z\). For each fixed exponent and \(j\), the interval for \(q\) contains \(O(1)\) integers, since even the square-root interval has length \(O(1/\sqrt j)\). Summing over \(O(\log p)\) exponents bounds their cost by \(O(Wp^{1-\theta}\log^2p)=o(WH)\). This includes higher prime powers that equal \(m\) itself. True terminal primes contribute \(M\log p+O(W)\).

For \(2\le j\le J\), every prime \(q\) with \(jq\in I\) automatically exceeds \(Z\). For \(J<j\le(p+H)/Z\) there are at most \(1+H/Z=O(1)\) rows. Each costs \(O(W(1+H/J)\log p)=o(WH)\). Finally \(\sum_{d\le Z}\Lambda(d)/d=\log Z-\gamma+o(1)\) and \(\sum_{2\le j\le J}1/j=\log J+\gamma-1+o(1)\). The first follows from the classical prime number theorem with its zero-free-region error as in B1_26. Since \(ZJ/p\to1\), substituting the two references and \(L_H=H/2+O(1)\) yields (1). All errors before division are proportional to \(W\); the case of no marks has \(A=M=0\).

Each residual row in (1) concerns primes in real intervals near \(p/j\) with the original mark-dependent positions. There is no aggregation over neighboring prime starts. Combining (1) with B1_40 gives the exact precision needed: for \(W>0\),
\[
 \frac{A-3M}{N^2}
 =\frac{A}{N^2}-\frac{3W}{2N}+\frac{3W}{N}D_F+o(1)
\]
where \(D_F\) denotes the normalized centered proper-row sum in (1). Here \(W/N=O(1)\). At a failed start \(M=0\) would force \(D_F=1/2+o(1)\). A signed bound on the right at all prime-deficient starts remains open. [Earlier unweighted row identities](b1_31_visible_cofactor_rows.md)

## Two checks on the mechanism

**Absolute values.** On the same genuine window, all primes \(H\log^2p<q\le Z\) other than at most \(H\) miss every site: each such prime is above \(\sqrt{p+H}\) and at most one can divide a given site. The hitting primes in this range have total \(\sum(\log q)/q=O(1/\log p)\). The full reciprocal sum on the range is \((\theta-1/2)\log p-2\log\log p+O(1)\). For a missing prime the magnitude of its weighted discrepancy is \(WL_H/q\). Therefore the sum of termwise absolute log-weighted discrepancies divided by \(WH\) grows at least as \(((\theta-1/2)/2-o(1))\log p\) when \(W>0\). The signed cancellation in (2) is essential.

**Actual large prime factors.** By partial summation of (2), the number of sites having a prime divisor \(H<q\le p^\theta\) is \((\log(2\theta)+o(1))H\) in the full window. More explicitly, use (2) for all cutoffs up to \(p^\theta\) (the proof is uniform), replace \(\Lambda\) by the prime-only log weight in the discrepancies at cost \(O(p^{\theta/2}\log^2p)\), then use the reciprocal prime sum between the endpoints. Distinct \(q>H\) cannot divide the same site. This controls a macroscopic range of *actual* larger factors. In combination with the extreme-factor bound it forces adjacent sites whose cofactors are both polynomially large. [Consequence and finite gate](b3_06_large_prime_neighbors.md)

## Finite accounting and decision

For \(\theta=0.55,0.57,0.59\) the verifier decomposed \(\log m\) prime by prime in all nine record windows and three larger prime windows, then repeated the calculation in each actual gap interior. All 72 eligible cases satisfied the exact recomposition, both computations of the prime partners, and the identity for the finite residual, with enclosures of width below \(10^{-13}\). Six additional zero-weight cases were excluded before normalization. Of twelve full windows per cutoff, respectively 7, 8 and 6 had absolute error below 0.05 when replacing \(M/(WN)\) by the main expression in (1); none of the twelve shorter interiors per cutoff passed 0.05. At \(p=9,000,000,001\), the signed residuals were about \(-0.002332,-0.000301,+0.001697\). The unsigned small-prime floor sums normalized by \(WH\) were \(0.251445,0.476000,0.785560\). Thus the numerical check measures both cancellation and the finite errors omitted in the asymptotic reduction. [Prime-by-prime verifier](b1_41_prime_divisor_cutoff.py) · [Exact exponent margins](b1_41_exponent_bounds.py)

**Decision.** Retain the true small-divisor contribution through every fixed exponent below \(3/5\). Switch to the signed cofactor excess for the remaining larger prime labels. The first check compares the actual reciprocal cofactor positions with the scope of existing exceptional-set theorems. [Reciprocal positions and zeros](b1_42_reciprocal_sample.md)
