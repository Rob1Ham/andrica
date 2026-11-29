# B1_83. Liouville parity survives pooled prime-partner observations at typical starts

Set \(H=1+\lfloor2\sqrt p\rfloor,\ N=H/\log p,\ I=(p,p+H]\). Give every actual integer the global site weight \(\nu(n)=1+\lambda(n)\), where \(\lambda(n)=(-1)^{\Omega(n)}\) counts prime factors with multiplicity. All prime sites and all triples then have weight zero. The following unconditional paper estimate tests the extra prime-partner input in B1_81.

For \(X\le p\le2X\), put \(D=(2X)^{.078}\) and \(U=(X^{.506},(2X)^{.520}]\). For any fixed \(A,C>0\), outside \(O_{A,C}(X/\log^A X)\) **integer** starts in this shell,
\[
 \sum_{d\le D}\tau(d)^C \sup_{\text{interval }B\subset U}
 \left|\sum_{\substack{p<\ell d k\le p+H\\\ell\in B,\ \ell\ {\rm prime}}}\lambda(\ell d k)\right|
 \ll_{A,C} H/\log^A X. \tag{1}
\]
This includes the moving slab \((p^{.506},p^{.520}]\) and every subinterval. The endpoints can vary independently for each \(p,d\). The same proof permits \(D\le X^{.480-\epsilon}\) for fixed \(\epsilon>0\). This last level concerns the *change* induced by \(\nu\). The unweighted discrepancy from the harmonic reference is a separate estimate. The exceptional set has relative density zero among prime starts on taking \(A>1\). [Unweighted pointwise discrepancy and its level](b1_81_prime_partner_sieve.md)

## Second moment before summation over divisors

1. Fix \(d\), take \(Y=X/d,\ y=\lfloor p/d\rfloor\) and \(h=\lfloor(p+H)/d\rfloor-y\asymp\sqrt X/d\). The changed row is \(-\lambda(d)\) times a sum of \(\lambda(k)\) on \(y<\ell k\le y+h\). Split \(\ell,k\) into \(O(\log^2X)\) rectangular boxes of side ratio \(3/2\), keeping those meeting the physical shell. Their product supports lie in \([Y/8,8Y]\). On one box write \(\ell\asymp M,\ k\asymp K,\ MK\asymp Y\). Uniformly \(Y/(hM)\ll X^{-.006}\) and \(K\gg_\epsilon X^\epsilon\) at the extended level. Each integer in the product support has at most one prime divisor in \(U\) eventually, since the square of its smallest possible label exceeds \(8X\).

2. For every fixed \(F>0\) and \(|t|\le Y^3\), the short polynomial satisfies
\[
 \left|\sum_{k\ {\rm in\ box}}\lambda(k)k^{-1-it}\right|\ll_{F,\epsilon}\log^{-F}X .
\]
Indeed \(\lambda(k)=\sum_{j^2m=k}\mu(m)\). The terms \(j>\log^{F+2}X\) cost \(O(\log^{-F-2}X)\), by summing \(j^{-2}\) and a dyadic harmonic sum \(O(1)\), including \(m=1\). For smaller \(j\), apply Lemma 3.2 of Matomäki, Radziwiłł, Shao, Tao and Teräväinen to the cropped \(\mu(m)\) sum on scale \(K/j^2\), which exceeds a fixed positive power of \(X\). Its Möbius cutoff \(W_\mu=0\) covers \(t=0\). Choose the lemma's parameter large enough for both the frequency ceiling and the claimed logarithmic saving. [Primary source, Lemmas 3.2 and 3.3(ii)](https://doi.org/10.1007/s00222-026-01408-6)

3. For an interval of labels \(B\) in this box, put \(E_B=\sum_{\ell\in B,\ \ell\ {\rm prime}}\ell^{-2}\). Apply Lemma 3.3(ii) to the second moment of the **raw** length-\(h\) convolution divided by \(h\). Its right side is the supremum over \(T\ge Y/h\) of \((Y/hT)\int_{-T}^T|F_B(1+it)|^2dt\). For \(T\le Y^3\), step 2 and the Dirichlet-polynomial mean-value theorem on the prime factor bound this by
\[
 \ll \log^{-2F}X\,(Y/h+M)E_B\ll \log^{-2F}X\,M E_B .
\]
For \(T>Y^3\) apply the mean-value theorem to the complete convolution. Unique large labels give \(\sum_n|a_B(n)|^2/n^2\ll E_B/K\). The cost is \(O(M E_B/h)\). Both bounds also allow one predetermined family of bounded prime coefficients. This proof needs no separate long-interval approximation.

4. Construct a binary interval tree on the integer candidates in the prime box. At each depth the \(E_B\) sum to \(O(1/M)\). Every interval is a union of at most two nodes at each of \(O(\log X)\) depths. Take the \(L^2(dy/Y)\) norm of the maximal interval sum, bounding the squared maximum at each depth by the sum of its squared node sums. The losses from tree depths and factor boxes are absorbed by \(F\). For integer widths the convolution is constant on unit intervals of starts. Rounding the dyadic endpoints in \(y\) costs \(O(1/Y)\) in normalized second moments for the maximal row, since the complete sequence has coefficients bounded by 1. For varying \(h\) use an integer grid of spacing at most \(1+(\sqrt X/d)/\log^b X\); there are \(O(\log^b X)\) grid widths. Unique labels bound the change across one step by its integer length. Choose \(b\) first and \(F\) afterwards. This gives any prescribed logarithmic saving in the mean absolute row, divided by \(\sqrt X/d\).

5. Each integer \(y\) lifts to at most \(d\) original integer starts. Sum the mean absolute bounds with \(\sum_{d\le D}\tau(d)^C/d\ll_C\log^{O_C(1)}X\), then apply Markov with sufficient spare logarithms to obtain (1). The divisor estimate follows from the Euler product, since the first prime-power coefficient is \(2^C\) and the higher terms are summable. The power growth of \(h\) absorbs integer floor errors.

## Smaller labels in the B1_81 prime-partner sieve

There is a second proof at typical starts for any fixed single-prime slab \(2/5\le u_0<u_1<3/5\), with \(d\le p^r,\ r<.6-u_1\). This includes both orientations of the balanced semiprimes. After rescaling, \(h\asymp\sqrt X/d\gg Y^{1/3+\epsilon}\) for some fixed \(\epsilon>0\), since \(r<.2<1/4\). Apply MRSTT Lemma 3.5(i) on the two factors \(\ell,k\), anchoring the dyadic intervals at \(\sqrt Y\) in the central boxes to choose the shorter scale \(M\le\sqrt Y\). At least one variable is at most \(2\sqrt Y\). For \(W=\log^b X\) with \(b\) sufficiently large, both polynomials satisfy its bound \(W^{-1/3}\) on \(W\le|t|\le YW/h\). For the prime factor use Lemma 3.2 with \(\Lambda\) (choose its parameter so the cutoff is \(\le W\) and the bound beats \(W^{-1/3}\)), remove prime powers and partial-sum the logarithm. For \(\lambda\) use the square decomposition above. Crops on either factor are allowed. Choose the integer long width \(h_2=\lfloor Y/W^5\rfloor\). For each fixed prime the long inner \(\lambda(k)\) sum is \(O_F(K/\log^F X)\), uniformly on crops, by step 2 at zero and partial summation. Summing \(1/\ell\) and choosing \(F>6b\) absorbs the loss \(Y/h_2\). Lemma 3.5(i) gives arbitrary log savings off a log-negligible set. The number of admissible large labels per integer is bounded in terms of \(u_0\), including on exceptional starts, so this gives the mean absolute estimate needed in step 5. [Primary source, Lemma 3.5(i)](https://doi.org/10.1007/s00222-026-01408-6)

For uniform crops here, freeze prime endpoints to a geometric grid of ratio \(1+\log^{-b'}X\); enlarge \(b\) to absorb the polylog number of grid pairs. Approximate each desired crop from inside. In each of its two fringe cells use the genuine B1_81 positive counting theorem on the intersection with \([p^{u_0},p^{u_1}]\). Its reciprocal sum is \(O(\log^{-b'}X+X^{-u_0})\) by the integer bound. The divisor-weighted absolute change from the boundary labels is bounded by their positive count, \(O(H\log^{O_C(1)-b'}X)+O(X^{1/2-\sigma})\). This gives simultaneous crops in the form \(\sup_B\sum_d\tau(d)^C|\Delta_d(B)|\) on this wider range. Here the fringe estimate uses common endpoints across \(d\), whereas (1) permits separate endpoints. [Positive fringe estimate](b1_81_prime_partner_sieve.md)

## The complementary score under the same parity weight

Work on squarefree sixth-root-rough sites. Put \(z=1/6,\ v=.19\), and write \(L_v=A_v-R\) for marked weight minus rough mass. The ordinary phase-space coefficients for fixed ranks and piecewise smooth weights hold simultaneously on relative-density-one prime starts. Two ranks, 2 and 4, survive under \(\nu\). For quartets the simplex volume is \(1/162\) and AM–GM gives \(\prod_{i=1}^4t_i\le(1/4)^4\). Thus the unweighted quartet coefficient \(n_4\ge256/(24\cdot162)=16/243\). The rough parity coefficient is \(2(\log5+n_4)>3.3505\). Also \(Z_\nu/N\ge2(2\log(5/3)-17/108)+o(1)>1.728\) eventually, and \(P_\nu=0\). [Rank estimates and quartet debit](b1_56_rank_rows.md)

With a marked factor \(t\in[z,v]\), the remaining exponent \(s=1-t\) carries either one or three primes. Their density per mark is \(1/s+b_3(s)\), with
\[
 b_3(s)\le\frac{(s-3z)^2}{12 z^2(s-2z)}<.700 .
\]
Indeed the simplex area is \((s-3z)^2/2\), its denominator product is at least \(z^2(s-2z)\), and the unordered factor is \(1/6\). The mark weight \(w(t)=1+2t-f_{42}(t)\) is at most \(1+.19+.19(5/6)^{42}<1.191\). The coefficient of \(A_{v,\nu}/N\) is therefore at most \(2(1/.81+.700)\cdot1.191\log(1.14)<.61\). It follows that \(L_{v,\nu}/N<-2.74\) eventually on these starts. Every even-rank site has \(W_{42}=0\), so \(J_{v,\nu}=Z_\nu-L_{v,\nu}\), and \(T_\nu=0\). Both proposed \(3.05N\) uppers fail by more than \(1.41N\). [Minorant on even ranks](b1_59_missing_factor.md) · [Definitions of \(J_v,L_v\)](b1_62_quarter_divisors.md)

The balanced-strip parity **count** coefficient is \(2\int_{.480}^{.494}dt/[t(1-t)]<.113\), and its weighted debit is no larger. It passes both B1_81 count caps, .50935 and .62854, and the .49622 debit cap. All quartets have \(\lambda=1\), hence \(K_\nu=2K_{4,\mathrm{true}}\), whose coefficient is at most \(2(17/108-16/243)<.184\). The rank identity gives \(B_{0,\nu}=T_{0,\nu}=Z_\nu+K_\nu\), which passes .71626. The exterior debit bounds in B1_81 also hold: the loss from the upper .49 tail is at most \(4\log(.51/.50)<.080\), and the balanced strip costs less than .113. These scalar tests and the observed one-prime partner distribution at every fixed logarithmic precision admit the same parity weight on typical starts. The argument supplies no estimate uniform in start, no \(p^{-\sigma}\) relative gain, and no preservation of arbitrary signed individual labels, unit weights at primes or a general higher-order joint-prime distribution. In fact, eventually each \(\ell\in(p^{.506},p^{.520}]\) has at most one hit since \(\ell>H\). At \(d=1\) alone the sum with the absolute value **inside** the prime-label sum equals the unsigned number of hits, \(H(\log(.520/.506)+o(1))\), by the genuine B1_81 discrepancy and the prime reciprocal theorem. This discriminator works at every sufficiently large start. [B1_81 hypotheses and thresholds](b1_81_prime_partner_sieve.md)

## Direct finite test

The verifier includes all 141 historical starts, all nine designated gap records, and four separate stress peaks. For each \(d\le\lfloor p^{.078}\rfloor\), it compares the exact signed row obtained from full factorizations to an independent enumeration of multiples of \(\ell d\), with prime endpoints \((p^{.506},p^{.520}]\). The two finite calibrations use explicit constants 1, independent of the ineffective constants in (1). The shorter controls stop strictly before the next prime and use their own lengths \(h\). The 9-billion case still has \(D=5\); across these heights \(1\le D\le5\). The log-normalized comparisons all have enclosure width below \(10^{-14}\), with zero undecided rows. [Executable including individual cases](b1_83_parity_partner.py)

| Predicate, failures | Historical full / interior | Four peaks full / interior |
|---|---:|---:|
| \(\sum_d|\Delta_d|\le h/\log p\) | 0 / 28 | 0 / 1 |
| \(\sum_d\tau(d)|\Delta_d|\le h/\log^2p\) | 95 / 46 | 4 / 2 |
| Genuine \(J\le3.05h/\log p\) | 0 / 36 | 0 / 1 |
| Parity \(J\le3.05h/\log p\) | 133 / 74 | 4 / 2 |
| Parity \(P+Z>.5173h/\log p\) | 1 / 55 | 0 / 2 |

At \(p=9{,}000{,}000{,}001,\ h=189737\), the five signed differences are \((14,-2,4,39,30)\) on 11,899 incidences counted across \(d\). Their total absolute change is 89 after pooling the prime labels; taking absolute changes for individual \((d,\ell)\) first gives 10,163. Genuine \(J/N=2.70882458\), parity \(J/N=4.60852372\) and parity \((P+Z)/N=1.82755579\) to the precision shown. At the peaks \(287347,637883,638159,359761\), full-window parity \(J/N\) is respectively \(5.30216676,5.31867181,4.88815442,5.04791670\). Two historical full bands and 92 historical shorter bands have no incidences. The measured divisor levels and the shorter controls yield no onset for the asymptotic estimate or counterexample to Andrica.
