# A1_10. A fixed fifth moment for a balanced prime factor

Consider the high-frequency integral at the square-root scale in Järviniemi's Proposition 2.1. Put $S=\exp((\log\log x)^{17})$, $T=x^{1/2}S^2$, and take a dyadic subinterval of $T_0\le |t|\le T$. Let $M$ have the paper's $R$ distinct positive grid labels and unit-bounded coefficients, with $R\asymp x^{0.07+\nu}$ and fixed $0<\nu<0.01$. Consider $F=ABC$, where the same letters denote the scales of the three Dirichlet polynomials. Assume $ABC\asymp x$, each polynomial is supported in a fixed constant multiple of its scale, the coefficients of $A,B$ are $S^{o(1)}$ in magnitude, and
\[
   a=\log_x A,\quad b=\log_x B,\quad 0.447\le a,b\le0.453 .
\]
Take $C(it)=\sum_{C<p\le C'}p^{-it}$ for $C'\le2C$. Write $c=\log_x C=1-a-b+O(1/\log x)$. These hypotheses include products of the paper's non-zeta factors obeying its coefficient bound and a single genuine prime factor in the specified length range. At every such dyadic time interval,
\[
  \int |A(it)B(it)C(it)M(it)|\,dt
   \ll Rx\exp\bigl(-\tfrac12(\log x)^{1/5}\bigr).
\]
On the portion where $|C(it)|\le C^{4/5}$, the argument gives the stronger $O(Rx^{1-0.0008})$. These are unconditional deductions on paper. This is a subcase of the published sufficient factor ranges. The explicit margins and the split by the size of the prime factor explain which estimate supplies the saving. The argument uses Huxley's large-value theorem and the Vinogradov–Korobov estimate for the genuine prime sum. Neither estimate has been formalized here. [Järviniemi, Lemmas 5.2, 5.3 and 5.10 and Proposition 6.1(i)](https://arxiv.org/pdf/2212.10965#page=26)

## Counting the large values

Denote the measure of a cell $V_A\le |A(it)|<2V_A, V_C\le |C(it)|<2V_C$ by $Z$. A fixed number of powers of $\log x$ suffices for the count of cells after discarding values below $x^{-2}$. For example, if $|C|<x^{-2}$, the integral there is at most $x^{-2}T A B R S^{o(1)}$; the case of tiny $A$ follows the same way. All upper amplitude cutoffs follow from the finite supports and coefficient bounds. At negative times conjugate all coefficients and reflect the integration interval.

Huxley's estimate for $A$, using $\sum |a_n|^2\ll A S^{o(1)}$, gives
\[
 Z\ll S^{o(1)}\left(D+\min(P,Q)\right),\quad
 D=A^2/V_A^2,\quad P=T A/V_A^2,\quad Q=T A^4/V_A^6.
\]
Constant-factor changes of Dirichlet polynomial length do not affect these inequalities. For $C^5$, unique prime factorization identifies each coefficient with a multinomial coefficient at most $5!$. For $h$ primes in the interval the sum of coefficients is $h^5$, so the sum of their squares is at most $5!h^5$. The ordinary mean-value theorem at length at most $(2C)^5$ consequently gives
\[
 Z\ll E+G,\qquad E=C^{10}/V_C^{10},\quad G=T C^5/V_C^{10}.
\]
This argument still bounds $C^5$ for arbitrary coefficients of magnitude at most one on those prime sites. [Mean-value theorem in the repository](../../Andrica/DirichletPolyMVT.lean)

If the first Huxley term dominates, use $Z\ll S^{o(1)}D$. Otherwise $Z\ll S^{o(1)}\min(P,Q)$. Apply the two $A$ estimates and the $C^5$ estimate with exponents $7/10,1/10,2/10$. After division by $(AC/(V_A V_C))^2$ this gives the three terms
\[
 Z(V_A V_C/(AC))^2\ll S^{o(1)}
 \left[(V_C/C)^2+T^{4/5}A^{-9/10}+T A^{-9/10}C^{-1}\right].
\]
For example $P^{7/10}Q^{1/10}E^{2/10}=T^{4/5} A^{11/10}C^2/(V_A^2 V_C^2)$, while $G$ replaces $T^{4/5}C^2$ by $T C$. The two off-diagonal exponents save respectively at least $0.9a-0.4\ge0.0023$ and $0.9a+c-0.5\ge0.0017+O(1/\log x)$. This bound holds for all amplitudes of $A$ and $B$.

A1_05 bounds $\int |B(it)M(it)|^2\ll S^{o(1)}B^2R^2$. Indeed $R^3<T$ and $BR/T\ge x^{0.017+\nu-o(1)}$, enough to absorb the fixed epsilon loss on the $BRT$ term. The dyadic estimate follows by restricting the full integral of the nonnegative square. The grid labels meet A1_05's support condition. Apply Cauchy–Schwarz on each cell, using its upper amplitudes in $\int |AC|^2$, then sum the logarithmically many cells. The diagonal term costs at most $Rx S^{o(1)}\sup |C(it)|/C$. For the genuine prime factor, Lemma 5.2 bounds that ratio by $\exp(-(\log x)^{1/5})$; here $C\ge z_1$ for sufficiently large $x$ because $c\ge0.094+o(1)$. This absorbs the fixed logarithmic factors and the $S^{o(1)}$ loss. On the moderate slice the diagonal measure gain is at least $2c/5\ge0.0376+o(1)$, so after the square root any exponent below $0.0017/2$ works. [Kernel-checked sparse mean square](../../Andrica/SparseDirichletMeanSquare.lean) · [Published prime-sum estimate](https://arxiv.org/pdf/2212.10965#page=26)

## What can defeat the argument

Huxley's estimate and the fifth moment allow aligned twists. To test the full-interval implication with only the support and coefficient-size hypotheses, take $A,B,C$ all supported on the primes of their respective dyadic intervals and twist each coefficient by $p^{it_*}$. On the sparse grid use the matching phases. On a fixed time interval about $t_*$ the phases of each polynomial remain in an arc shorter than a radian after a common rotation. The prime number theorem gives an integral $\gg Rx/(\log x)^3$, which violates the full-interval target. The twisted prime sum keeps the fifth-moment coefficient bound, but fails the untwisted pointwise hypothesis. Its peaks fall outside the moderate-value slice. This distinguishes the two conclusions. Taking $a=b=0.46, c=0.08$ makes the third margin negative with $w=5$; it defeats this fixed-moment verification only. [Earlier alignment control](a1_06_interval_transfer.md)

## How many grid labels are needed

The sparse mean square introduces the factor $1+T x^\epsilon/(BR)$ in the squared normalized bound, with an arbitrarily small fixed $\epsilon>0$ and $R^3\le T$. Thus for a fixed length profile the full prime estimate still holds for $R\ge x^{1/2-b+\delta}$, for any fixed $\delta>0$ in that range. Uniformly over the displayed box it suffices to have $R\ge x^{0.053+\delta}$. At its center $a=b=0.45$, the two off-diagonal gains are both $0.005$. On the moderate slice the remaining saving in the squared bound is positive as soon as $\log_x R>0.045$ with fixed slack. This is a bound on how many labels this part of the argument needs. It does not change the exponent in the published full exception theorem. For one label, the loss of order $x^{1/2-b}$ is larger than either power saving at the center.

The remaining exceptional-gap argument requires products having other length profiles and products with no single prime factor of this size. A new case needs either a different usable moment or a bound for the actual coefficients in the factor that supplies the diagonal saving. No statement here bounds an isolated gap.

## Exact checks of the estimate

The verifier checks the interpolation identities as rational coefficient vectors and verifies the three linear margins at all four vertices of the length box. It also evaluates the underlying minimum of the two moment bounds on 49 length profiles and 1,470 amplitude configurations. The smallest measure-exponent margin is exactly 0.0017. At $a=b=0.453, c=0.094, \sigma_A=3/4, \sigma_C=1393/1880$, the two off-diagonal Huxley terms and the time term of the fifth-moment bound agree and attain that margin. At $a=b=4/9, \sigma_A=\sigma_C=3/4$, the minimum has zero margin. [Reproduction script](a1_10_balanced_moments.py)

At 16 support scales including all nine designated records, the program computed the fifth-product coefficient energy for the actual primes of the dyadic interval. Five supports were singletons and nine contained two primes. At $x=10^{20}$ all 53,130 distinct products of 21 primes were enumerated, giving energy 384,449,121 against an upper bound of 490,092,120. At $x=10^{30}$ the exact multiplicity calculation over 135 primes gave 5,184,602,954,685 against 5,380,840,125,000; an independent enumeration checked a 12-prime subset. Across all rows it enumerated 57,557 products. A five-term composite geometric progression in one dyadic interval has energy 856,945, exceeding the prime-support upper bound of 375,000. These exact tests concern the coefficient energy and the exponent calculus. The bound on the continuous integral uses the analytic theorems above.
