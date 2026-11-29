# B1_45. Simultaneous short-interval estimates for the remaining proper cofactors

Let \(X\le p\le2X\), \(H_p=1+\lfloor2\sqrt p\rfloor\), and let \(v<11/26\) be fixed and positive. For a real interval \(I\), put
\[
 d_j(I)=\sum_{q\ \mathrm{prime},\ jq\in I}\log q-|I|/j.
\]
There is an unconditional paper bound for the **sum of separately maximized absolute errors**
\[
 D_v(p)=H_p^{-1}\sum_{2\le j\le p^v}
             \sup_{I\subset(p,p+H_p]}|d_j(I)|.
\]
All intervals here are half-open. In any collection of starts spaced at least \(\sqrt X/4\) apart, at most
\(O_v(\sqrt X\exp[-c(\log X)^{1/4}])\) have \(D_v(p)>\exp[-c(\log X)^{1/4}]\), for an absolute sufficiently small \(c>0\). The total number of exceptional integer starts in the dyadic block is \(O_v(X\exp[-c(\log X)^{1/4}])\). The estimate allows the interval and the sign to depend on \(j\). In particular \(v=.41\) covers the proper cofactors in B1_41 with cutoff exponent .595. Summing over an arbitrary subset, such as the adjacent bands or their prime-indexed rows, is also allowed. [Proper cofactor reduction](b1_41_prime_divisor_cutoff.md)

## Counting separated bad starts

Write \(S=\sqrt X,\ t=(\log X)^{1/4}\), and take a grid width \(b=\lfloor S e^{-t/4}\rfloor\). Fix \(j\le(2X)^v\). The prime interval in one grid cell has length \(y=b/j\) at heights of order \(U=X/j\). The condition \(1/2-v>(2/15)(1-v)\) holds precisely for \(v<11/26\). Consequently \(U^{2/15+\epsilon}\le y\le U^{0.99}\) with fixed slack for all these \(j\), on each of the bounded number of dyadic intervals covering the endpoints. The first constraint is tightest at the largest \(j\).

Apply Corollary 1.4 of Guth and Maynard with this fixed \(y\), separately at each \(j\). Away from \(O_\epsilon(U\exp[-(\log U)^{1/4}])\) integer row starts it gives the expected prime count with absolute error \(O_\epsilon(y\exp[-(\log U)^{1/4}])\). Passing from an integer start to a real start in its unit interval changes at most two terms. Multiplying the count by the logarithm of the start changes the error by at most a logarithmic factor. Replacing this common logarithm by the actual prime logs costs \(O((y+1)y/U)\) by the elementary count of sites. On the exceptional unit intervals the bound \(O((1+y)\log X)\) suffices. The change of variable \(u=x/j\) multiplies exceptional measure by \(j\). Since \(U\gg X^{1-v}\), these estimates give, uniformly for \(x\) integrated over \([X/2,3X]\),
\[
 \int_{X/2}^{3X}|d_j((x,x+b])|\,dx
       \ll_v X(b/j)e^{-0.6t}.
\]
The endpoint rounding term is negligible because the shortest \(y\) grows as a fixed power of \(X\). These constants use \( (1-v)^{1/4}>0.86\). The argument takes a first moment in \(x\) before summing over \(j\). [Guth–Maynard, Corollary 1.4 and §13.2](https://ora.ox.ac.uk/objects/uuid%3Aad11b8bf-ad2b-4ebf-a627-647f023c378f/files/s73666708v)

For each mesh origin \(x\in[X-S,2X]\), sum the absolute cell errors over all these \(j\) and \(0\le m\le\lceil5S/b\rceil\), for the cells starting at \(x+mb\). Denote the nonnegative sum by \(G(x)\). The harmonic sum over \(j\) is \(O(\log X)\). Translation of the integral and summation over the cells give
\[
 \int G(x)\,dx \ll_v XS e^{-t/2}.
\]
For every \(x\in[p-S/4,p]\), these cells cover the whole prime-start window. Each tested interval uses whole cells and at most two partial cells. Uniformly over their locations, the latter cost at most \(O((b/j+1)\log X)\) per row, including their reference. Summed over the rows this is \(O(b\log^2X+X^v\log X)=o(Se^{-t/10})\). Thus \(D_v(p)>e^{-t/10}\) forces \(G(x)\gg S e^{-t/10}\) on an entire origin interval of length \(S/4\). Markov's inequality bounds the measure of those origins by \(O_v(Xe^{-2t/5})\). Disjoint origin intervals prove the first assertion, for example with \(c=1/10\); a maximal separated subset and its \(O(S)\)-neighborhoods prove the second.

The proof works on a shorter physical scale \(S=X^\lambda\) for \(v<\lambda<0.99\) and \(\lambda-v>(2/15)(1-v)\), with \(p\)-windows of length comparable to \(S\) and separation comparable to \(S\). The exceptional packing bound then has factor \(X/S\). This allows tests of sustained errors on shorter cells at the same prime start. Corollary 1.4 already bounds empty intervals directly by taking the prime row itself. The additional conclusion here is simultaneous control of arbitrary selections and crops of the **proper** rows. An isolated exceptional start is allowed by both bounds.

## Adversarial and numerical tests

A common-interval estimate cannot be inverted to recover the individual row errors. On two equal half-windows take reference densities \(1/2,1/3\) on rows 2 and 3. Change row 2 by \(+1/3,-1/3\) and row 3 by the opposite changes. The densities stay nonnegative, all pooled intervals have their exact expected mass, and both full rows have their expected mass. The sum of the two separately maximized discrepancies divided by the full width is \(1/3\). Actual prime incidences and divisibilities are unverified in this model. A bound allowing one exceptional start is consistent with assigning a failure there even when every other start is good.

The finite gate measured \(D_{.41}(p)\) with integer crop endpoints, against \(1/4\). It covered the nine records, 129 distributed primes in \([1000,10^7]\), and \(9{,}000{,}000{,}001\). On each of the full window and the actual prime-free interior it processed 42,177 proper rows. Two enumerations agreed on every prime incidence. Brute force checked all subintervals of 856 row instances. Directed error enclosures had width below \(10^{-14}\); the pass at \(p=7\) is exactly \(1/4\).

| Predicate at tolerance \(1/4\) | Full-window passes out of 139 | Shorter-interior passes out of 139 |
| --- | ---: | ---: |
| Sum of independently maximized absolute row errors | 1 | 0 |
| Sum of absolute complete-row errors | 2 | 1 |
| Absolute value of pooled complete-row error | 131 | 12 |
| Pooled error maximized over one common subinterval | 98 | 0 |

At \(p=9{,}000{,}000{,}001\), the full signed error was \(+0.00231817\), the sum of complete-row absolute errors was \(1.23280984\), and separately maximizing each row yielded \(2.42190492\), all normalized by the window length. The theorem's asymptotic exceptional count gives no effective finite onset. The pointwise route now tests what actual prime-free crops force on proper cofactors after removing those with small prime factors. [Verifier](b1_45_exceptional_rows.py) · [Rough proper cofactors](b1_46_rough_excess.md)
