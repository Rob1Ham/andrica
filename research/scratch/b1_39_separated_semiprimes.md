# B1_39. Which shifts must carry pairs of semiprimes in an empty window?

If a sufficiently large Andrica window is empty, more than \(0.05579 (H/\log p)^2\) ordered pairs of its sites must be coprime semiprimes whose smaller prime factors differ by a factor at least \(p^{1/512}\). At least \(10^{-12}H\) positive even shifts must each carry at least \(H/(20\log^2 p)\) such pairs. A weaker positive proportion also holds inside **every prescribed interval of shifts** of fixed relative width. These unconditional paper deductions describe what a failed window would contain. At ordinary prime starts the raw pair statistic exceeds the same threshold on a set of relative density one.

Here \(H=1+\lfloor2\sqrt p\rfloor\), \(I=(p,p+H]\), \(N=H/\log p\), and \(P\) counts its primes. A marked site \(n=qr\in I\), \(q\le r\) prime, has \(1/6<t=\log_p q\le0.499999\). Its weight \(0\le w_n\le1\) is the clipped ramp \((t-b)/(a-b)\), \(a=117/274,\ b=8307/54800\). Write \(W=\sum w_n\) and \(\Delta=1/512\). Let \(B_p(h)\) count ordered-by-position pairs \(n,n+h\in I\) of marked sites with \(|t_n-t_{n+h}|\ge\Delta\) and \(\gcd(n,n+h)=1\). A positive shift counts each such two-site set once. B1_22 studied two displaced *windows* having high residual counts. It already bounds shared-factor pairs across their flanks. Here we count displaced *integers* inside one original window, retaining four prime factors, their relative sizes, and the multiplicity at their actual difference. [Marked weights and their lower bound](b1_30_factorable_richert.md) · [Factor-interval capacity](b3_05_cubic_scales.md)

## Ranking by the smaller prime

For the positive measure \(\mu=\sum w_n\delta_{t_n}\), put \(A=\sup_s\mu([s,s+\Delta])\). B3_05 gives \(A\le(128\Delta+o(1))N\), even when the interval achieving the maximum is chosen after seeing the window. Apply its adaptive interval bound to the smaller-coordinate factor range \([p^s,p^{s+\Delta}]\), which has normalized logarithmic width \(\Delta\). The supremum causes no additional error because an adverse sequence of maximizing intervals would itself be an allowed sequence.

Place the atoms consecutively in nondecreasing \(t\)-order on an interval of length \(W\), giving each its full mass. Two ranks more than \(A\) apart cannot correspond to exponents less than \(\Delta\) apart. Thus
\[
 \sum_{\substack{i,j\\|t_i-t_j|\ge\Delta}}w_iw_j\ \ge\ (W-A)_+^2.
 \tag{1}
\]
This follows by measuring the two complementary triangles in the square of ranks. Ties and repeated occurrences of the same smaller prime cause no problem.

For a separated pair, \(q_1\ne q_2\). All \(q_i<\sqrt p<r_i\), so cross-equalities of a small and large factor are impossible. If \(r_1=r_2\), the ratio of the larger site to the smaller would be at least \(p^\Delta\), whereas it is at most \(1+H/p\). This excludes a shared large prime eventually. In fact the exact window width gives another check: once both sites are odd, two distinct multiples of the same \(r>\sqrt p\) among them differ by at least \(2r>H-1\). All marked sites are odd once \(p^{1/6}\ge2\). Each weight is at most one, and in an empty window B1_30 gives \(W>0.48621N\) with strict limiting slack. Consequently
\[
 2\sum_{0<h<H}B_p(h)>0.05579N^2
\]
eventually there, since \((0.48621-1/4)^2=0.0557951641\). More generally (1) retains its explicit dependence on the observed \(W\).

## A uniform upper bound at one shift

For every even \(1\le h<H\) we have, for sufficiently large \(p\),
\[
 B_p(h)\le1153\,g(h)H/(\log p)^2,\qquad
 g(h)=\prod_{\substack{\ell\mid h\\\ell>2\ {\rm prime}}}\frac{\ell-1}{\ell-2}. \tag{2}
\]
Indeed both sites avoid primes through \(p^{1/6}\). Sift \(n\) in the entire interval of length \(H\) using primes up to \(z=p^{1/12}\) and Selberg square radius \(D=p^{6/25}\). The two forbidden residues \(0,-h\bmod\ell\) occupy \(\nu_\ell=1\) classes if \(\ell\mid h\) and two otherwise. In particular \(\nu_2=1\). For each squarefree \(d\mid\prod_{\ell\le z}\ell\), the Chinese remainder theorem gives \(H\nu(d)/d+O(\nu(d))\) forbidden-pattern hits, \(\nu(d)=\prod_{\ell\mid d}\nu_\ell\).

For completeness, set \(v_\ell=\nu_\ell/\ell\) and \(k_\ell=v_\ell/(1-v_\ell)\), extended multiplicatively to squarefree divisors. The square has optimal main coefficient \(1/G\), where \(G=\sum_{d\le D}k(d)\) on these divisors, and its coefficients \(\lambda_d\) have absolute value at most one. Indeed its quadratic form is \(\sum_{d,e}\lambda_d\lambda_e v([d,e])=\sum_i y_i^2/k(i)\) with \(y_i=\sum_{i\mid d}\lambda_d v(d)\). Invert \(y_i=\mu(i)k(i)/G\). The numerator of \(|\lambda_d|\) becomes \(\prod_{\ell\mid d}(1-v_\ell)^{-1}\sum_{a\le D/d,(a,d)=1}k(a)\), which is at most \(G\) by adjoining every subset of \(d\) to each such \(a\). The total error is \(O(D^2 p^{o(1)})\), uniformly in \(h\), since \(\nu([d,e])\le\tau([d,e])=p^{o(1)}\). [Green and Tao, Selberg sieve for systems of linear forms](https://www.numdam.org/item/JTNB_2006__18_1_147_0/)

Normalize the complete Euler product \(\prod(1+k_\ell)\) as a probability measure on \(d\). The independent activation probability is \(v_\ell\), so \(\mathbb E\log d\le2\sum_{\ell\le z}(\log\ell)/\ell=(2+o(1))\log z\). Markov's inequality retains more than a quarter of its mass at \(d\le D\), since \(2\log z/\log D=25/36<3/4\). The full product is at least \((\log z)^2/(2g(h))\). To see this, compare it with \(\prod_{\ell\le z}(1-1/\ell)^{-2}\). At 2 the ratio is \(1/2\). At odd primes not dividing \(h\) the ratio is \((\ell-1)^2/(\ell(\ell-2))\ge1\). Changing the local density from two to one divides this latter ratio by \((\ell-1)/(\ell-2)\). Finally \(\prod_{\ell\le z}(1-1/\ell)^{-1}\ge\sum_{n\le z}1/n\ge\log z\). Thus \(1/G\le8g(h)/(\log z)^2\). The main coefficient in (2) is at most \(8\cdot12^2=1152\), and \(D^2p^{o(1)}=p^{12/25+o(1)}=o(H/\log^2p)\) absorbs into the remaining unit.

Write \(g(h)^2=\sum_{d\mid h}b(d)\) with \(b\) supported on odd squarefree integers, \(b(\ell)=((\ell-1)/(\ell-2))^2-1\). Then
\[
 \sum_{h\le H}g(h)^2\le C_2H,\qquad
 C_2=\prod_{\ell>2}(1+b(\ell)/\ell)<4. \tag{3}
\]
The factor at 3 is 2, and \(b(\ell)/\ell\le2/(\ell-2)^2\). Summing the latter bound over all remaining odd integers gives at most \(2(1/9+1/6)=5/9\), so \(C_2\le2e^{5/9}<4\). For each fixed \(0\le a<b\le1\), the same expansion gives the local upper bound \((4+o_{a,b}(1))(b-a)H\) on \((aH,bH)\). The floor errors sum to \(o(H)\) because \(\sum b(d)/d<\infty\), by splitting the sum of \(b(d)\) at a fixed cutoff before letting \(H\to\infty\).

Call a shift rich if \(B_p(h)\ge H/(20\log^2p)\). There are at most \(H/2\) positive even shifts. The others below threshold account for at most \(0.025N^2\), so rich shifts carry more than \(0.002895N^2\) at a large failure. Cauchy–Schwarz with (2) and (3) gives at least
\[
 (0.002895/1153)^2 H/4>10^{-12}H
\]
rich shifts. These deliberately small explicit constants have no effective height threshold.

## Every fixed macroscopic band

Fix \(J=(a,b)\subseteq(0,1)\), allowing endpoints 0 and 1, set \(t=(a+b)/2,\ w=b-a,\ \theta=w/4\). In every sufficiently large empty window,
\[
 \#\{h/H\in J:\ h\ {\rm even},\
 B_p(h)\ge10^{-3}(1-t)H/\log^2p\}
 \ \ge\ 10^{-14}(1-t)^2 w H. \tag{4}
\]
The interval \(J\) is fixed before taking the height limit. The proof supplies no uniform rate for shrinking bands.

To localize the inputs, use a physical block \(I'=(p+uH,p+(u+\theta)H]\subset I\), \(\theta>0\) fixed, freeze factor exponents and sieving cutoffs at \(p\), and set \(N'=\theta N\). In B3_04 and the marked B1_24 and B1_30 estimates, the exact main masses multiply by \(\theta\). The sawtooth difference now has these two new endpoints, both \(\asymp p\). The Vaaler cutoff \(\asymp p^\xi\max(1,p^\beta/(\theta H))\) and the integrated endpoint multiplier \(\min(1,K\theta H/p^\beta)\) have the same exponents as before. The Robert–Sargos bound is uniform in the real phase parameter between the two endpoints. The large-square errors, squarefree-convolution tails, and bounded Richert square errors are positive majorants on \(I\) of size \(o(N)=o(N')\). The cofactor lower sieve for the B1_26 pair credit uses the same marked endpoint argument. Position-independent reciprocal sums are unchanged, including the low-end debit. For the high endpoint and the factor-interval cap, B3_05's cropped lattice main term is now \(\theta H\log(U/Q)/(ef)\); its uniform error remains a power saving on the prescribed ranges of moduli and factors. Thus the **same** limiting constants apply with \(N'\) for any fixed block of this size. Integer rounding of the two physical endpoints changes at most two sites. A finite list of fixed blocks can be treated simultaneously. [Uniform endpoint estimates](b3_04_factorable_sieve.md) · [Marked cofactor estimates](b1_24_prime_deficit.md) · [Distinct factor-pair credit](b1_26_divisor_balance.md) · [High endpoint and upper cap](b3_05_cubic_scales.md)

Each of two specified blocks of length \(\theta H\) has \(W'>0.48621N'\) and \(\Delta\)-interval capacity \(\le(1/4+o(1))N'\). Its bottom and top quantile slices of mass \(0.118N'\) have their inner endpoints separated in factor exponent by at least \(\Delta\). Otherwise the interval between the inner endpoints would contain mass at least \(W'-2(0.118N')>(1/4+o(1))N'\). Atoms can be split at the two quantiles. Of the two blocks, choose the block whose lower slice has the smaller inner endpoint. Every label in that lower slice is separated from every label in the upper slice of the other block. Thus two blocks furnish at least \((0.118N')^2\) weighted crossing pairs, regardless of their relative factor distributions.

Use \(\lfloor(1-t)/\theta\rfloor\) consecutive lower blocks of width \(\theta H\), and for each take its translate by \(tH\) as the upper block. Within each pair the upper block is later since \(t\ge2\theta\). Its differences all lie in \(JH\). The lower blocks are disjoint, so no pair is counted twice. Since \(1-t\ge2\theta\), their number is at least \((1-t)/(2\theta)\). This yields a band sum at least
\[
 (0.118)^2(1-t)w N^2/8=0.0017405(1-t)wN^2 .
\]
Even allowing all \(wH+O(1)\) shifts, those below the threshold in (4) use at most \((0.001+o(1))(1-t)wN^2\). Apply (2) and the local version of (3) to the remainder. For all sufficiently large \(p\) it exceeds \(0.0007(1-t)wN^2\) and the local second moment is at most \(5wH\). Since \((0.0007/1153)^2/5>10^{-14}\), this proves (4).

## Gate −1 and the unresolved discrimination

B1_30's prime-start short-interval result gives \(W/N>0.52633-o(1)\) on a relative-density-one set. Equation (1) then forces weighted ordered separated mass greater than \(0.07635N^2\) there eventually. All of those pairs are coprime at large height. Thus even the *stronger* raw threshold already occurs at ordinary starts. An unconditional eventual raw upper bound below \(0.05579N^2\) fails on genuine arithmetic. A prime-free start is an additional hypothesis absent from this negative control. B1_22's shared-factor estimate also explains why coprimality alone gives little discrimination. [Density-one lower bound with its analytic assumptions](b1_30_factorable_richert.md)

The same ordinary-start control applies to (4). B1_25 establishes its prime-start estimates simultaneously on all full cells of length \(\lfloor\sqrt X/\log^2X\rfloor\) in a dyadic shell, and B1_30 extends the marked smaller-prime sum to exponent \(0.399\). Every block of width \(\theta H\) contains full cells covering all but \(O(\sqrt X/\log^2X)\) of its length. Nonnegative weights allow us to count only those cells. Thus the same density-one starts give \(W'/N'\ge0.52633-o(1)\) in every fixed block used above. The cross-quantile step even allows tail mass \(0.138N'\) there, compared with \(0.118N'\) in the failure argument. The B1_25 artificial redistribution removes terminal prime weight and preserves every marked semiprime site, its weight, and every one of these pair counts. That model changes some divisor rows and does not represent the genuine prime indicator at a prime-free start. [Cell uniformity and the model's precise scope](b1_25_candidate_positions.md)

The distinguishing datum would have to couple the separated factorizations \(q_2r_2-q_1r_1=h\) to the simultaneous absence of primes **at the same start**. For example an upper bound that genuinely reduces their mass on one prescribed lag band only when the window is prime-free would confront (4). The dimension-two sieve ignores complete factorization and uses no such absence. The following tests measure that deficiency. No new sufficient-condition declaration is staged.

## Gate 0 at actual heights

Run `python3 -B research/scratch/b1_39_separated_semiprimes.py` from the repository root. The verifier factors every integer in each window and sorts the smaller-prime labels. Comparing \(q_2^{512}\) to \(p q_1^{512}\) decides separation exactly. Prefix sums give both ordered counts and the two weighted rank integrals, with the original clipping and cutoffs. The cap used for the finite rank identity is the *actual* maximum mass of any exponent interval of width \(1/512\). The script checks the rank inequality separately for lower and upper approximating measures. It also compares the calculated maximum with the limiting \(N/4\), retaining finite failures. Logarithms use outward enclosures on the \(10^{-18}\) grid; normalized weighted mass, cap and pair enclosures have width below \(10^{-15}\). All threshold comparisons have zero decision tolerance.

Each width is tested both at the full \(H\) and at the genuine prime-free interior length \(p^+-p-1\), with cutoffs frozen at \(p\) and \(N\) recomputed using the tested width. The theorem concerns the former. The table gives the number of windows above the limiting pair threshold \(0.05579N^2\). The local two-block test counts weighted crossings between integer-offset blocks \((u,3u],(5u,7u]\), \(u=\lfloor H_{\rm test}/8\rfloor\). Its threshold is \(0.118^2(2u/\log p)^2\). A block-test denominator smaller than the population means some integer blocks were empty.

| Population | Width | Windows | Coprime ordered counts above threshold | Weighted separated mass above threshold | Actual cap above \(N/4\) | Two-block passes / tested | Rich even shifts / tested |
|---|---|---:|---:|---:|---:|---:|---:|
| Nine records | Full | 9 | 8 | 7 | 1 | 6 / 8 | 4,040 / 4,120 |
| Nine records | Interior | 9 | 7 | 7 | 2 | 7 / 7 | 253 / 309 |
| All primes from 1,000 through 20,000 | Full | 2,094 | 2,094 | 2,094 | 0 | 2,076 / 2,094 | 170,846 / 199,410 |
| Same | Interior | 2,094 | 678 | 659 | 1,108 | 258 / 832 | 2,238 / 7,407 |
| Screened \(P/N<0.73948\) | Full | 68 | 67 | 66 | 1 | 65 / 67 | 5,534 / 6,051 |
| Same screened starts | Interior | 68 | 32 | 31 | 45 | 16 / 35 | 141 / 322 |

For the density screen the search includes 664,414 prime starts through \(10^7\) from the B1_24 population and 61,938 further starts through 11,000,000. The three table populations overlap. Every tested full window contains at least one prime. The nine full-window ordered coprime counts, in record order \(7,23,113,1327,31397,370261,492113,1357201,2010733\), are \(0,2,16,218,2258,18150,24224,71374,82074\). Direct enumeration independently checks every separated ordered weight at the records. Across the table populations no separated pair shared a large prime. The pair at \(p=23\) has odd shift and includes a site with smaller factor 2. At these heights every occupied even lag in the table passed the \(H_{\rm test}/(20\log^2p)\) threshold. At all those even shifts the maximum observed sixth-root-rough pair count divided by \(g(h)H_{\rm test}/\log^2p\) was below 15.437. This is an observation about the particular ranges and supplies no improved asymptotic upper constant.

At the independent prime \(p=9,000,000,001\) there are 8,287 primes and 12,848 marked sites in the full window of width 189,737. Ranking gives **162,990,214 ordered separated coprime pairs**, with certified normalized weighted mass between 0.8236284 and 0.8236286. The height comparison rules out a repeated larger prime in the entire count. This large window samples precisely 256 positive even lags, comprising the first 128 and 128 nearly evenly spaced lags. Of those, 254 were rich. Its entire prime-free interior of width 41 has four marked sites, 12 separated ordered pairs, and five rich even shifts. The verifier also checks \(\sum_{h\le d}g(h)^2<4d\) for every integer \(1\le d\le189737\), rounding each summand upwards by less than \(10^{-12}\). [Exact verifier](b1_39_separated_semiprimes.py)

**Decision.** Retain the necessary separated-pair and lag-band structure. Retire an unconditional raw pair shortage as a route to the conjecture. Both typical starts and almost all of the finitely screened low-density starts furnish more pairs than the empty-window minimum. Further work on these pairs needs a specific arithmetic mechanism relating their abundance to the deficit of genuine primes at the same start.
