# B1_46. Persistent excess on coprime proper cofactors

Fix \(1/2<\theta<3/5\), \(Z=\lfloor p^\theta\rfloor\), \(J=\lfloor p/Z\rfloor\), and \(H=1+\lfloor2\sqrt p\rfloor\). For \(I=(a,b]\subset(p,p+H]\), put \(L=|I|\), \(T_j(I)=\sum_{q\ {\rm prime},\ jq\in I}\log q\), and \(E_j(I)=T_j(I)-L/j\). In particular \(T_1(I)=\vartheta(b)-\vartheta(a)\). The following paper deductions use no RH or GRH.

For some \(\eta>0\) depending on \(\theta\), and for **each** fixed error tolerance \(\epsilon>0\), there is a fixed \(\nu>0\) such that at every sufficiently large start, simultaneously for all \(L\ge p^{1/2-\eta}\),
\[
 \left|\sum_{\substack{2\le j\le J\\P^-(j)>p^\nu}}E_j(I)
             -\big(L-T_1(I)\big)\right|\le\epsilon L.                   \tag{1}
\]
A prime-free window would therefore sustain at least \((1-\epsilon)L\) of signed excess on these proper cofactors in every such crop. For two disjoint crops \(I,I'\) satisfying the length bound it would also sustain
\[
 \sum_{\substack{j,k\in\mathcal R\\(j,k)=1}}
 \frac{E_j(I)}{|I|}\frac{E_k(I')}{|I'|}
 \ \ge (1-\epsilon)^2-o(1),\qquad
 \mathcal R=\{2\le j\le J:P^-(j)>p^\nu\}.                               \tag{2}
\]
For example choose \(\epsilon=.05\); the lower bound eventually exceeds 0.90. Every observed pair in the product of prime masses on the left consists of two coprime physical sites. One failed gap would impose this requirement on all pairs among \(\gg p^\eta\) disjoint subintervals. B1_26 previously concentrated the full-window excess on rough cofactors through \(p^{2/3+o(1)}\). Here \(\theta\) can approach \(3/5\) from below, placing the upper cofactor exponent arbitrarily close to \(2/5\). Both crops, coprimality and the common starting prime are retained. [Earlier rough cofactor estimate](b1_26_divisor_balance.md) · [Uniform small-divisor power saving](b1_41_prime_divisor_cutoff.md)

## The divisor estimates at this cutoff

Choose \(\theta<\theta_1<3/5\). Equation (2) of B1_41 gives a power saving \(x^{1/2-\sigma}\) uniformly for the cropped floor discrepancy with any divisor cutoff \(Z\le x^{\theta_1}\); its proof sums dyadic pieces and permits a last partial block. It uses the size of \(x\) only, so real \(x\) and composite starts are allowed. Alternatively shift to \(\lfloor x\rfloor\), enlarging the allowed constant in the square-root width by one. For \(d\le D=\lfloor p^\kappa\rfloor\), put \(x=p/d\), \(K_d=\lfloor J/d\rfloor=\lfloor x/Z\rfloor\). Choose \(\kappa>0\) small enough that \(\theta<(1-\kappa)\theta_1\) and \(\kappa<\sigma/4\). The crop \((a/d,b/d]\) lies in a window of width at most a constant times \(\sqrt x\). The uniform estimate yields
\[
 R_d=\sum_{\substack{j\le J\\d\mid j}} E_j(I)
 = O_A\!\left(\frac{L}{d\log^A p}
 +p^{1/2-\sigma}+\frac{p^{1-\theta}}d\log^2p
 +(1+p^{\theta-1/2})\log p\right).                                    \tag{3}
\]
Indeed, sum \(\log m=\sum_{r\mid m}\Lambda(r)\) over the integers of this crop. The left side is \((L/d)\log x+O(\log p+(L/d)H/p)\). Small divisor powers give \((L/d)\sum_{r\le Z}\Lambda(r)/r\) plus the cropped discrepancy. For higher powers \(q^e>Z,\ e\ge2\), fix the complementary index \(u\le (p+H)/(dZ)\). Each exponent gives \(O(1)\) possible bases in the crop, by the spacing of squares and the mean value theorem for higher powers. This costs \(O((p^{1-\theta}/d)\log^2p)\). For primes \(q>Z\), the only uncounted indices \(u>K_d\) lie in a range of length at most \(1+H/(dZ)=O(1)\), and each has \(O(1+H/(dK_d))\) candidates. Finally use \(\sum_{r\le Z}\Lambda(r)/r=\log Z-\gamma+O_A(\log^{-A}p)\) from the classical PNT with zero-free-region remainder and \(\sum_{u\le K_d}1/u=\log K_d+\gamma+O(1/K_d)\). The cutoff error \((L/d)O(1/K_d)\) is \(O(p^{\theta-1/2})\); here \(\kappa\) is small enough that \(K_d\gg p^{1-\theta}/d\). [Divisor identity and PNT reference](b1_26_divisor_balance.md)

Choose \(\eta>0\) sufficiently small after fixing \(\kappa\), with \(\eta<\theta-1/2\) and \(\eta+\kappa<\sigma\). Reduce both small exponents further so \(\eta+\kappa<1-\theta\). Summing (3) with \(A=3\) proves \(\sum_{d\le D}|R_d|=o(L)\) uniformly in every eligible crop. For \(\theta=.595\), one may also take \(\eta\) small enough for the short-scale mean estimate in B1_45 at \(v=.41\). No numerical value of the asymptotic onset is claimed.

## Sieving the two nonnegative measures

Write \(z=p^\nu\), choose \(s=\kappa/\nu\) large and fixed, and use the dimension-one fundamental lemma with upper and lower weights \(\lambda_d^\pm\) of level \(D\) and modulus supported on primes at most \(z\). These have \(|\lambda_d^\pm|\le1\), their divisor sums sandwich the rough indicator pointwise, and \(\sum_d(\lambda_d^+-\lambda_d^-)/d\ll e^{-s}V(z)\) with \(V(z)=\prod_{\ell\le z}(1-1/\ell)\), allowing a fixed constant change for integer endpoints. The density function here is exactly \(1/d\). [Koukoulopoulos, Lemma 2.2](https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf)

Apply the sandwich to the nonnegative true mass \(T_j(I)\) and the harmonic reference \(L/j\). Each endpoint transfers by (3) at cost \(o(L)\). To bound the width on the reference, let \(g(j)=\sum_{d\mid j}(\lambda_d^+-\lambda_d^-)\ge0\). Factor \(j=mn\) with \(m\) supported on primes at most \(z\) and \(n\) with none of those primes. Then \(g(j)=g(m)\), and positivity gives
\[
 \sum_{j\le J}\frac{g(j)}j
 \le\prod_{z<\ell\le J}(1-1/\ell)^{-1}
       \sum_{m\,:\,P^+(m)\le z}\frac{g(m)}m
 \ll \frac{\log J}{\log z}\,V(z)^{-1}
          \sum_d\frac{\lambda_d^+-\lambda_d^-}{d}
 \ll_\kappa s e^{-s}.
\]
The infinite smooth-factor sum evaluates exactly by interchanging the finite divisor sum and the convergent Euler product over a finite set of primes. Mertens' product bound applies to the rough factor. This proves (1) by taking \(s\) sufficiently large for the chosen tolerance, including \(j=1\) in the initial sandwich and then removing its exact mass.

## Pairing distinct physical cells

For each \(j\le J\) the prime interval of length \(L/j\) exceeds a fixed power of \(p\). Brun–Titchmarsh therefore gives \(T_j(I)\ll_\theta L/j\) uniformly and \(|E_j(I)|\ll_\theta L/j\). In the product of the two signed sums in (1), the absolute contribution of pairs with a common prime factor is bounded after normalization by
\[
 O_\theta\!\left(\sum_{\ell>z}
       \left(\sum_{\substack{j\le J\\\ell\mid j}}\frac1j\right)^2\right)
 = O_\theta\big((\log p)^2/z\big)=o(1).
\]
This proves (2). It removes every diagonal \(j=k>1\) as well. For the observed-observed part, the partner primes exceed \(Z>H\), so one such prime cannot divide sites in both disjoint crops. Neither can divide a cofactor at most \(J<Z\). Thus \((jq,kr)=1\) whenever \((j,k)=1\). The two harmonic subtractions and the double reference in (2) are essential. Pair counts of composite sites alone have a large background even on ordinary windows. [Large-factor adjacency at ordinary starts](b3_06_large_prime_neighbors.md)

A model can put positive excess on one shared proper index in both cells. The two marginal excesses can each equal one while their coprime product is zero. Such a model violates the full budgets (3) for divisors of that index. A stronger control removes the terminal density \(1\) and redistributes it over prime indices \(D<j\le J\) in proportion to \(1/j\). Give every row its resulting constant density on the whole window. Each divisor budget (3) has **exactly zero error** in every interval: for \(d=1\) the changes cancel, and \(2\le d\le D\) divides none of the changed indices. The proper coprime product is \(1-\sum_{j>D}v_j^2=1-o(1)\), where \(v_j=(1/j)/\sum_{D<r\le J,\ r\ \mathrm{prime}}1/r\) on those prime indices. The denominator tends to the positive constant \(\log((1-\theta)/\kappa)\). In the finite control with divisor level 10 and indices through 3,000 the product was \(0.97749746\). This model respects the marginal arithmetic budgets and all its densities are nonnegative. Its row masses are continuous: it leaves unverified the actual prime partners and the prescribed factorizations of integer sites. [Model and exact divisor checks](b1_44_buchstab.py)

## Finite gate and next arithmetic test

The verifier computed the left side of (1) before taking its absolute value, using \(\theta=.59\), and tested the normalized linear error at tolerance 0.25. It compared both the unrestricted and the coprime products for (2) against 0.8. The nine specified maximum-gap starts, 129 distributed prime starts in \([1000,10^7]\), and \(9{,}000{,}000{,}001\) gave 139 distinct starts. Each used its full window, the actual shorter prime-free gap interior and eight nearly equal cells (omitting cells of zero length). The finite cutoff \(p^{.05}\) excludes at most the primes 2 and 3 at these heights. The paper argument chooses an exponent only after the tolerance has been fixed.

| Linear comparison within 0.25 | Total | No cutoff | Exclude 2 and 3 | Exclude prime divisors \(\le p^{.05}\) |
| --- | ---: | ---: | ---: | ---: |
| Full window | 139 | 136 | 137 | 136 |
| Actual gap interior | 139 | 18 | 8 | 16 |
| Eighths | 1,110 | 671 | 765 | 691 |
| Prime-free eighths | 42 | 11 | 5 | 11 |

For \(z=p^{.05}\), the coprime product reached 0.8 for 8 of 970 adjacent eighth pairs, for 3 of the 13 with both cells prime-free, and for 32 of 119 pairs of nonempty opposite gap halves. The respective unrestricted products reached 0.8 in 4, 2 and 32 cases. At the nine record starts every gap-half pair tested fell below 0.8 at both \(z=p^{.05}\) and the fixed cutoff through 3. At \(9{,}000{,}000{,}001\), the gap interior's two 20-site halves gave 1.72266075 for the coprime product and 0.80044466 without the restriction. Prime incidences were independently counted, and the Möbius expression for the coprime product agreed with explicit gcd enumeration on 144 pairs per cutoff. The product and linear enclosures had widths below \(10^{-13}\) and \(10^{-15}\), respectively. The nine records and the other actual gap interiors are shorter than the required asymptotic window. Their results cannot serve as an effective tail threshold. [Genuine-row and pair verifier](b1_46_rough_excess.py)

For the next test, expand \(T_j(I)T_k(I')\) by the actual differences \(h=kr-jq\). Compare its signed excess with the two mixed terms and the double harmonic reference on adjacent cells. Separate the regime \(jk\le |I|\), where the residue \(jq\bmod jk\) may recur, from \(jk>|I|\), where a fixed difference allows at most one site per ordered coprime pair (use half-open cells of width at most \(|I|\)). Also measure how much of (2) comes from prime cofactor indices on both sides. First sum the actual incidences and the full subtractions over the two regimes and verify that they reconstruct the original product. The continuous model above explains why a bound from marginal divisor sums alone would fail.
