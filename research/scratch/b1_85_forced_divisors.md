# B1_85. Signed Type II mass on complete fixed-divisor rows

For every fixed integer \(r>1\), the raw short Type II sum restricted to partners \(k\) divisible by \(r\) is \(o_r(H/\log p)\) at every sufficiently large prime start, using the B1_81 and B1_84 paper estimates. This also holds for any fixed finite union by inclusion–exclusion. The finite test below measures how large the signed contributions can still be at available heights.

Write \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), \(U=V=\lfloor p^{.049}\rfloor\). Take all prime labels \(p^{1/6}<q\le\sqrt p\) and their genuine partners \(p<qk\le p+H\). The test includes nonsquarefree sites and repeated factors in \(k\). With \(t=\log q/\log p\) the frozen weight is \(w(q)=t-t(1-t)^{42}+(1-t)t^{42}\) for \(q\le p^{.19}\) and \(1+2t\) above. Define
\[
 V_{2,r}(H)=\sum_{q,k:\ r\mid k}\frac{w(q)}{\log(p/q)}
  \sum_{ab=k,\ b>U}\left(1_{a=1}-\sum_{d\mid a,\ d\le U}\mu(d)\right)\Lambda(b).
\]
The union row sums each eligible label incidence once when \(2\mid k\) or \(3\mid k\). All four sums use the original short window and keep the signs. [Vaughan decomposition and weight](b1_84_vaughan_partners.md)

## Fixed-divisor calculation

The target \(V_{2,r}(H)=o_r(N)\) follows by subtracting the two Type I terms of Vaughan's identity from the genuine \(\Lambda(k)\) term on this same row. For fixed \(r>1\), any prime-power partner divisible by \(r\) is a power of a prime dividing \(r\). There are \(O_r(\log p)\) candidates and each \(k>\sqrt p\) permits at most \(1+H/k=O(1)\) labels. With \(w(q)\Lambda(k)/\log(p/q)=O(1)\), this entire contribution is \(o_r(N)\). Also \(k>U\) so the standalone \(\Lambda_{\le U}(k)\) term vanishes.

The first Type I term imposes \([r,d]\mid k\) with \(d\le U\), and the second imposes \([r,ij]\mid k\) with \(i,j\le U\). Here \([\cdot,\cdot]\) denotes least common multiple. Replace the count of \(q[r,d]\) multiples by \(H/(q[r,d])\), freezing \(\log(k/d)\) at \(\log(p/q)-\log d\) where it occurs. As in B1_84, the freezing error per incidence is \(O(H/p)\). The new moduli are at most \(rU^2\). At most \(\tau(r)\) divisors \(d\) give the same \([r,d]=m\), since \(m/d\mid r\); the grouped coefficients remain divisor-bounded. For \(q\le p^{.4}\) the sum of floor errors costs \(p^{.498+o(1)}\) for fixed \(r\). For \(q>p^{.4}\) the exponent sum is at most \(.598+o(1)<.6\) and the pooled prime-label estimate of B1_81 absorbs the extra fixed factor and logarithms. Its uniformity on cropped label slabs permits partial summation through each of the two weight intervals. These replacements have weighted error \(o_r(N)\). [Prime-label discrepancy](b1_81_prime_partner_sieve.md) · [Short Type I evaluation](b1_84_vaughan_partners.md)

For a fixed positive integer \(c\), put
\[
 F_c(s)=\sum_{d=1}^\infty\frac{\mu(d)(d,c)}{d^s}
 =\frac1{\zeta(s)}\prod_{\ell\mid c,\ \ell\text{ prime}}
 \frac{1-\ell^{1-s}}{1-\ell^{-s}},\qquad
 M_{c,h}(U)=\sum_{d\le U}\frac{\mu(d)(d,c)(\log d)^h}{d}.
\]
Here \((d,c)\) is the greatest common divisor. For fixed \(c\), \(h=0,1\), and every fixed \(A>0\), \(M_{c,h}(U)=(-1)^hF_c^{(h)}(1)+O_{A,c}(\log^{-A}U)\). The classical Möbius estimate for \(c=1\) is used in B1_84. To pass to fixed \(c\), convolve with the coefficients of the displayed finite Euler correction, which converge absolutely at \(\Re s=1/2\). Split their sum at \(\sqrt U\). The smaller factors inherit the logarithmic estimate and the larger factors have power-decaying reciprocal tail, also after a logarithmic weight. Every \(F_c(1)=0\), and \(F'_r(1)=0\) for \(r>1\) because there is at least one additional simple zero.

The summed Type I densities per label, divided by \(H/(qr)\), are
\[
 \log(p/q)M_{r,0}(U)-M_{r,1}(U)
  -\sum_{j\le U}\frac{\Lambda(j)(r,j)}j M_{r/(r,j),0}(U).
\]
The last equality uses \((r,ij)=(r,j)(r/(r,j),i)\). Every zeroth moment decays to arbitrary logarithmic order, and so does the first moment for \(r>1\). The expression is uniformly \(o_r(1)\) in \(q\). Since \(w(q)/\log(p/q)=O(1/\log p)\) and \(\sum_{p^{1/6}<q\le\sqrt p}1/q=O(1)\), this gives the claimed \(o_r(N)\). The companion proof controls a growing family of squarefree divisors and explains how far the least prime of a cofactor can be raised in the signed sum. The numerical onset is unknown. [Uniform estimate](b1_85_small_prime_rows.md)

## Exact finite tests

At each prime start the trial is \(|V_{2,r}(H)|/N\le .05\), with the same threshold on the union. Each table cell below lists **the number of label incidences and the signed sum divided by \(N\)**. The overlap column counts actual common incidences, including cases where the cofactor contains repeated 2 or 3 factors. Values are rounded to six decimal places for display.

| Start | \(U\) | \(2\mid k\) | \(3\mid k\) | \(6\mid k\) | Union |
|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 2 / −1.101594 | 1 / −0.794312 | 1 / −0.794312 | 2 / −1.101594 |
| 23 | 1 | 5 / −2.299425 | 3 / −1.249055 | 1 / −0.460058 | 7 / −3.088421 |
| 113 | 1 | 7 / −2.440629 | 6 / −2.001968 | 3 / −1.099477 | 10 / −3.343120 |
| 1,327 | 1 | 28 / −4.561247 | 16 / −2.562968 | 8 / −1.317365 | 36 / −5.806849 |
| 31,397 | 1 | 159 / −6.685622 | 106 / −4.457740 | 54 / −2.236483 | 211 / −8.906878 |
| 370,261 | 1 | 575 / −9.166668 | 381 / −6.063148 | 193 / −3.088889 | 763 / −12.140927 |
| 492,113 | 1 | 681 / −9.606282 | 454 / −6.403069 | 225 / −3.175209 | 910 / −12.834143 |
| 1,357,201 | 1 | 1,213 / −10.399941 | 805 / −6.902813 | 398 / −3.404377 | 1,620 / −13.898377 |
| 2,010,733 | 2 | 1,387 / −0.386224 | 920 / −3.830897 | 449 / −0.124225 | 1,858 / −4.092897 |
| 287,347 | 1 | 494 / −9.419547 | 334 / −6.384359 | 163 / −3.098914 | 665 / −12.704992 |
| 637,883 | 1 | 792 / −9.995472 | 529 / −6.663133 | 269 / −3.391907 | 1,052 / −13.266698 |
| 638,159 | 1 | 788 / −9.941087 | 526 / −6.626752 | 265 / −3.349239 | 1,049 / −13.218599 |
| 359,761 | 1 | 567 / −9.134283 | 379 / −6.095050 | 188 / −3.006586 | 758 / −12.222747 |
| 5,459,696,059 | 3 | 78,490 / +4.627072 | 52,292 / +4.757891 | 26,169 / +4.904155 | 104,613 / +4.480808 |

**All 56 trials failed**, four at each of the nine record starts, the four B1_84 peaks and the first \(U=3\) prime start. The 170,326 label incidences included 85,188 on the 2-row, 56,752 on the 3-row, 28,386 on their intersection, and 113,554 on their union. In particular these data supply no numerical onset for the fixed-divisor estimate.

At the \(U=3\) holdout the contribution divided by \(N\) breaks down as follows. Distinct \((q,k)\) incidences can occur at one site.

| Condition | Positive incidences / mass | Negative incidences / mass | Zero incidences |
|---|---:|---:|---:|
| \(2\mid k\) | 26,169 / +4.904155 | 26,142 / −0.277083 | 26,179 |
| \(3\mid k\) | 26,169 / +4.904155 | 8,716 / −0.146264 | 17,407 |
| \(6\mid k\) | 26,169 / +4.904155 | 0 / 0 | 0 |
| Union | 26,169 / +4.904155 | 34,858 / −0.423347 | 43,586 |

Every positive contribution here is on the 6-row. Keeping only the positive part overstates this finite union by \(.423347N\); its signed value still exceeds \(4.48N\). At sufficiently large heights the *whole signed* 6-row contributes \(o(N)\). The fixed-row estimate does not extend to its positive part or to rows selected after inspecting the signs. [Exact support at small cutoffs](b1_84_rough_debit.md)

Each raw prime-log coefficient was recovered independently by subtracting the three other Vaughan coefficients from the coefficient of \(\Lambda(k)\). Segmented integer factorization supplied the labels. Independent floor counts per prime \(q\) matched each row's incidence count. Direct union sums and inclusion–exclusion agreed separately on positive and negative counts and signed mass. All signs and tracer decisions used outward integer enclosures with zero decision tolerance. The widest normalized row enclosure had width \(1.165427\cdot10^{-19}\). [Verifier](b1_85_forced_divisors.py)

## First cutoff allowing a positive partner coprime to six

At any cutoff \(1\le U\le6\), the product of distinct small prime factors of a partner coprime to six is either 1 or 5 and never exceeds \(U\). The B1_84 support condition therefore prohibits a positive contribution outside this union. The first possible cutoff \(U=7\) already admits a genuine positive site. Take
\[
 p=350010500010500071,\quad n=p+244=100003\cdot5\cdot7\cdot100000000003.
\]
The prime \(q=100003\) is the only eligible label of \(n\), and \(k=35\cdot100000000003\) is coprime to six. The partner has only one prime-power divisor above 7, namely \(b=100000000003\). At \(a=35\), the truncated Möbius sum is \(1-1-1=-1\), hence \(II(k)=+\log 100000000003\). Here \(7^{1000}\le p^{49}<8^{1000}\) and \(H=1183233705\). For an exact primality certificate, \(p-1=2\cdot3^2\cdot5\cdot7\cdot19\cdot182059\cdot160610809\), and 7 has order \(p-1\) modulo \(p\). The verifier checks each prime factor of \(p-1\) by trial division and the order by modular powers, as well as the primes in \(n\). This additional test certifies one site in a larger genuine window. It rules out the claim that the two fixed prime-divisor rows capture every positive cofactor at all heights. The signed total on the complement remains open.
