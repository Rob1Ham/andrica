# B1_71–72. Concentration on small complementary indices with no small prime divisor

Let \(E_j\) be the signed contribution on the full window from B1_69, normalized only when divided by \(N=H/\log p\). Let \(J_*=\lceil p^{.403}\rceil\), \(y=p^{.0001}\), and write \(P^-(j)\) for the least prime factor of \(j\ge2\). At **every** sufficiently large start we obtain the unconditional paper estimate
\[
 \limsup_{p\to\infty}\frac1N
 \left| (U-S_0)-\sum_{\substack{2\le j<J_*\\P^-(j)>y}}E_j\right|
 <0.000000153 .                                                     \tag{1}
\]
In particular a limiting upper bound of \(.0012198N\) for the displayed residual sum suffices for the earlier \(.00122N\) upper trial. The separate upper estimate for \(J_{.19}+T\) at the same start is still required. The harmonic reference for the surviving indices is \(O(N)\), with a limiting upper coefficient below 126. The observed surviving sum is also \(O(N)\). The original unrestricted composite sum has scale \(H\). [Scale and composite sum](b1_68_partner_powers.md) · [Complementary indices](b1_69_complementary_rows.md)

## What testing a multiple measures exactly

For \(m\ge2\) write \(U_m\) for the observed large-divisor mass with \(m\mid j\), and \(R_m\) for its harmonic reference. If \(m\mid c\), write \(c=mk\). Divisors \(d\mid c\) for which \(m\mid c/d\) are exactly the divisors of \(k\). In particular
\[
 \sum_{d\mid c,\,m\mid c/d,\,d>D}\Lambda(d)
     =\log k-\sum_{d\mid k,\,d\le D}\Lambda(d).
\]
All these \(c\) are composite when a term occurs. This identity includes higher powers and moduli sharing primes with them. The two finite statements giving the divisor set and its weighted sum are kernel-checked without RH or GRH. [Lean theorems](../../Andrica/ComplementaryDivisorSum.lean)

For arbitrary \(|a_m|\le1\), \(2\le m\le p^{.003}\), insert \(a_m\) in this identity and sum over the window. The site count with \(d\mid k\) is the ordinary floor count at \(qbmd\). In the low middle-prime band, the combined exponent of \(md\) is at most \(.193<.195\); outside it the exponent is at most \(.023<.03\). Group the coefficients of \(md\) by their product, bounded by a divisor function times \(\log p\). Apply the corresponding B1_64/B1_68 floor estimate with arbitrary signs, including the \(d=1\) count for the log term. Freeze \(\log k=\log(Y/m)+O(H/p)\), \(Y=p/(qb)\). Smooth partial summation and the extra divisor multiplicities cost at most \(p^{o(1)}\) in the power-saving error. The main term on a row is
\[
 \frac{H w_0}{qbm}
 \left(\log(Y/m)-\sum_{d\le D}\frac{\Lambda(d)}d\right).
\]
The corresponding harmonic factor in \(R_m\) is \(H_{\lfloor Y/(Dm)\rfloor}\). Their difference inside the brackets is \(O_A((\log p)^{-A})+O(Dm/Y)\) by partial summation of the classical prime number theorem with its error term. This absorbs \(\sum_{m\le p^{.003}}1/m=O(\log p)\). Therefore \(\sum_{2\le m\le p^{.003}}|U_m-R_m|=o(N)\). This is the analogue for two prescribed prime factors of the unmarked B1_26 calculation. [Earlier unmarked argument and reciprocal prime-power estimates](b1_26_divisor_balance.md)

B1_70 gives the same pooled estimate *restricted* to \(j\ge J_*\) for every \(m\le p^{.00295}\), since \(.403>.4+.00295\). Subtracting yields it for \(j<J_*\) and \(m\ge2\) in this range. The high-index term for \(m=1\) is itself \(o(N)\). [Proof for the high range and varying moduli](b1_70_large_indices.md)

## An explicit bound for the small-prime sieve

The following argument bounds the absolute *signed sum* on low \(j\) having a prime factor at most \(y\). Fix \(T_0\) large enough that every prime band \((\sqrt a,a]\) with \(a\ge T_0\) has reciprocal sum at most one, by Mertens' theorem. Test primes through \(T_0\) exactly. Divide the remaining primes through \(y\) into blocks \((y^{2^{-i-1}}, y^{2^{-i}}]\), \(i\ge0\), intersected with \((T_0,y]\). In block \(i\) let \(X_i\) count the prime divisors of the tested integer and let \(k_i=6+i\). Write
\[
 V_i^+(X_i)=\sum_{h=0}^{2k_i}(-1)^h\binom{X_i}{h},\qquad
 B_i(X_i)=\binom{X_i}{2k_i+1}.
\]
Bonferroni gives \(0\le 1_{X_i=0}\le V_i^+\) and \(0\le V_i^+-1_{X_i=0}\le B_i\). An upper bound for the rough indicator is the product of all \(V_i^+\), times the exact small-prime indicator. A lower bound is the upper bound less \(G\), the same small-prime indicator times \(\sum_i B_i\prod_{h\ne i} V_h^+\). This follows by telescoping the product one factor at a time.

Both bounds expand in \(1_{m\mid j}\), with constant coefficient one and remaining coefficients bounded by one in absolute value. The extra term in a lower-bound monomial can arise in only one block, the one with exactly \(2k_i+1\) selected primes. The modulus is at most a fixed primorial times \(y^{1+\sum_i 2(6+i)2^{-i}}=y^{29}\) times a fixed constant, eventually below \(p^{.00295}\). The resulting bounds for the indicator of having a small prime divisor both have constant coefficient zero. The pooled estimate above applies to each. The absolute difference of the observed and reference sums for that indicator is therefore bounded by \(o(N)\) plus the width \(G\) on the positive reference.

To bound that width, use independent prime divisibility with probabilities \(1/\ell\). Write \(v_i=\prod_{\ell\in i}(1-1/\ell)\), so \(v_i\ge e^{-2}\) by the reciprocal sum bound. Independence gives \(\mathbb E B_i\le1/(13+2i)!\), and \(\mathbb E V_i^+\le v_i+\mathbb E B_i\). With \(V(y)=\prod_{\ell\le y}(1-1/\ell)\) this yields
\[
 \mathbb E G\le V(y)\epsilon e^\epsilon,\qquad
 \epsilon=e^2\sum_{i\ge0}1/(13+2i)!,\qquad
 \epsilon e^\epsilon<1.21\cdot10^{-9}.
\]
For the last inequality one may bound the factorial tail by a geometric series with ratio \(1/(14\cdot15)\) and use \(e^2<7.4\). Each row reference has factor \(\sum_{2\le j<J_*,j\le Y/D}G(j)/j\). By positivity this is at most the full reciprocal sum over all integers with prime divisors at most \(J_*\), weighted by \(G\). Expanding the finite Euler product gives exactly \(\prod_{\ell\le J_*}(1-1/\ell)^{-1}\mathbb E G\). Indeed the exponents of the primes then have independent geometric distributions; the probability of a positive exponent is \(1/\ell\). The Mertens product ratio tends to \(.403/.0001=4030\). Finally \(\sum_{q,b}H w_0/(qb)=(\mathcal M+o(1))N\), with \(\mathcal M<.031229\). Hence the normalized width is at most \(.031229\cdot4030\cdot1.21\cdot10^{-9}<1.53\cdot10^{-7}\). Counting the high range first means this width is paid only once. Applying the same Euler-product domination to the rough indicator bounds its reference by \((.031229\cdot4030+o(1))N\). The self-divisor and endpoint corrections are \(o(N)\), proving (1). [Two actual prime labels and their weight](b1_64_triple_rows.md)

For an explicit bound on the observed positive sum, discard the negligible higher prime powers above \(D\) as in B1_68. A surviving prime \(d>D>y\) and rough \(j\) force \(c=dj\) to be rough through \(y\). At each such partner its total charge is at most \(w\log c=A<.20\) eventually, using the elementary bounds for \(e\) in B1_64. Apply the upper linear sieve to the genuine integer partners at level \(y^2=p^{.0002}\), inside the proved distribution range. Its limiting coefficient for the number of such incidences is at most \(\log(.19/(1/6))\log(.39/.19)/.0001<943\) in units of \(N\), by the \(s=2\) upper sieve and Mertens. Thus the positive surviving observed sum is below \(189N\) eventually. The signed target still requires a much smaller difference between the two sides.

## Finite controls

Throughout the 141-start panel \(\lfloor p^{.0001}\rfloor=1\), so the asymptotic moving cutoff has no nontrivial small prime there. Test instead the contribution of proper \(j\) divisible by at least one prime through each fixed cutoff shown below, keeping self-divisors and the harmonic correction separate. All 282 recompositions passed for every cutoff, with normalized widths below \(10^{-15}\). [Full-window and shorter-interior verifier](b1_71_rough_complements.py)

| Fixed prime cutoff | Full small-divisor excess \(\le .00122N\) | Full absolute excess \(\le .00122N\) | Short absolute excess \(\le .00122N\) |
| --- | ---: | ---: | ---: |
| 2 | 135/141 | 41/141 | 30/141 |
| 5 | 136/141 | 35/141 | 31/141 |
| 13 | 136/141 | 35/141 | 32/141 |
| 31 | 135/141 | 33/141 | 33/141 |

At tolerance \(.000001N\) the only absolute passes for either width were the 30 starts with empty prime-label ranges. The exact even-index divisor identity passed on all 18,563 even full-window partner incidences and 88 shorter ones. At \(p=9{,}000{,}000{,}001\) the even-index excess was \(-.0063258591N\) against its harmonic reference and \(-.0003380113N\) against the direct divisor reference on \(c/2\). This finite difference matters when \(D=1\). The estimates above give no certified starting height.
