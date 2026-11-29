# B1_70. The large complementary indices have a uniform signed estimate

Write \(n=qbdj\), with \(q,b\) in the B1_64 prime rectangle, \(d>D\) a prime power, and \(D=\lfloor p^{.19}\rfloor\) for \(b\le p^{.23}\) or \(\lfloor p^{.02}\rfloor\) for larger \(b\). Use \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), \(w=A/\log(dj)\), and the frozen \(w_0=A(t,u,1-t-u)/\log(p/(qb))\) from B1_68. For any fixed \(2/5<\kappa<1/2\), set \(J=\lceil p^\kappa\rceil\). Unconditionally at every sufficiently large integer start,
\[
 \sum_{\substack{qbdj\in I\\d>D,\ j\ge J}}w\Lambda(d)
 =
 \sum_{q,b}\frac{H}{qb}\,w_0
 \sum_{J\le j\le \lfloor p/(qbD)\rfloor}\frac1j+o(N).
\]
The prime labels and moving endpoints are genuine. At \(\kappa=.403\), on the subrectangle \(.17<t<.18,\ .25<u<.27\) alone the main term exceeds \(0.00012H\) eventually. Its coefficient is the integral of \(A(t,u,1-t-u)(1-t-u-.02-.403)/(tu(1-t-u))\) by reciprocal prime summation. Here \(A>.16\), the last linear factor is at least .127, and the area is .0002. This removes a positive fraction of the full-window scale with an error smaller than \(H/\log p\). [Composite-partner reduction](b1_68_partner_powers.md) · [Harmonic indices and finite reference corrections](b1_69_complementary_rows.py)

## Uniform proof, including small divisors of \(j\)

Replace \(j\ge J\) by \(qbd\le p/J\), after which \(j\) is the free integer in a floor difference. Terms kept only by the former condition have \(p/J<qbd\le(p+H)/J\). There are \(O(1+H/J)\) possible integer products in this strip. Each has \(p^{o(1)}\) factorizations and \(O(1+HJ/p)\) possible \(j\)'s. Since \(w\Lambda(d)\ll1\), the difference is \(o(N)\), including integral endpoints. Replacing \(w\) by \(w_0\) costs \(o(N)\): exponents change by \(O(H/(p\log p))\), logs by \(O(H/p)\), and the scaled weights \(w\log p\) have bounded derivatives in normalized coordinates.

More generally attach any coefficient \(a_m\), \(|a_m|\le1\), on each \(m\mid j,\ m\le p^\rho\). Suppose \(\kappa>2/5+\rho\) with \(0\le\rho\le.003\). The boundary and freezing costs grow by at most a divisor-function factor. The floor denominator is \(qmbd\), with coordinates \(qm,b,d\), each carrying a separate divisor-bounded coefficient. The physical cut \(qbd\le p/J\) can be removed by truncated Perron inversion in that product at \(\lfloor p/J\rfloor+1/2\). Its twists separate, including inside the convolution for \(qm\). The integral over height \(p^B\) costs \(O_B(\log p)\) and the truncation error is \(O(p^{-B+O(1)})\). The cut \(d>D\) separates on each of the two \(b\)-ranges. Remove the smooth \(w_0\) by partial summation in the prime-label coordinates.

Let \(\beta=\log_p(qmbd)\) on a dyadic box, up to \(O(1/\log p)\) endpoint variation. Intersecting the physical cut gives \(\beta\le1-\kappa+\rho+O(1/\log p)<.6\) with fixed slack. When \(\beta\) is materially below \(1/2\), the unit floor discrepancy suffices. Otherwise let \(A_*\) be the largest exponent among \(qm,b,d\). Each is at most \(.39+o(1)\): the first is at most .193 and the third at most \(.6-1/6-.19+o(1)\). Group the other two as one variable and distinguish the side of exponent \(s=\min(A_*,\beta-A_*)\). Then
\[
                  2\beta-1<s<1.5-2\beta,\qquad \beta<3/4 .
\]
Indeed \(s\le\beta/2\), giving the right inequality. If \(A_*\le\beta/2\), then \(s\ge\beta/3>2\beta-1\). Otherwise \(s\ge\beta-.39+o(1)>2\beta-1\). The margins are uniform, including a neighborhood of \(\beta=1/2\). These are the separated short-interval floor estimates, giving a power saving below \(p^{1/2}\) after divisor losses and the dyadic ranges in all coordinates. The box for \(q,m\) is chosen before their convolution. [Robert–Sargos, Theorem 1](https://doi.org/10.1515/CRELLE.2006.012) · [Four frequency terms and endpoint difference](b3_04_factorable_sieve.md) · [Half-integer completion](b1_41_prime_divisor_cutoff.md)

For a fixed \(q,b\) the resulting reference is \(Hw_0/(qb)\) times
\[
 \frac1m\sum_{D<d\le p/(qbJ)}\frac{\Lambda(d)}d .
\]
The prime number theorem gives \(\sum_{d\le Z}\Lambda(d)/d=\log Z-\gamma+O_B(\log^{-B} Z)\) for every fixed \(B\). Since \(D\gg p^{.02}\), subtraction yields \([\log(p/(qbDJ))]_+/m+O_B(\log^{-B}p/m)\) uniformly. Replacing this by \(\sum_{J\le j\le p/(qbD),\ m\mid j}1/j\) costs \(O(1/J)\) per \(m\) by integral comparison. Both errors give \(o(N)\) on summing, since \(\sum_{q,b}1/(qb)=O(1)\), \(w_0\ll1/\log p\), and \(p^\rho/J=o(1)\). Uniformity in the signs \(a_m\) bounds the **sum of absolute discrepancies over \(m\)** after pooling the other variables. Higher powers \(d\) are included throughout.

The threshold \(2/5\) is sharp for this unsplit grouping test on the whole rectangle with \(m=1\). At \(\beta=.60\) choose exponents \((t,u,\log_p d)=(.18,.30,.12)\). Their six proper subset sums are \(.12,.18,.30,.30,.42,.48\), none strictly between \(.20\) and \(.30\). With \(u=\beta/2,\ t=.18\) the gap persists in an open neighborhood on the side \(\beta>.60\). These \(d\)'s exceed the local cutoff. A Vaughan split of \(b\) yields usable Type II pieces here, but also a Type I term with outer variable one. The existing one-variable second-derivative bound for that smooth side has upper exponent \(.30+.25=.55\).

## Joint application with a roughness test on \(j\)

For \(\kappa=.403\), the pooled estimate holds at \(\rho=.0029+o(1)\). Thus a pooled control for \(m\mid j,\ 2\le m\le p^{.0029+o(1)}\) over all \(j\) gives the same control below \(J\) by subtraction. Apply any positive upper/lower sieve for \(P^-(j)>p^{.0001}\) only on \(2\le j<J\). If its independent-model bracket gap is at most \(1.21\cdot10^{-9}\prod_{\ell\le p^{.0001}}(1-1/\ell)\), its harmonic gap below \(J\) is at most \((.403/.0001+o(1))1.21\cdot10^{-9}\) per row. For proof, relax the positive sum to all integers with prime factors below \(J\); their reciprocal weights give independent geometric valuations times \(\prod_{\ell\le J}(1-1/\ell)^{-1}\). Mertens' theorem gives the ratio of prime products. Multiplying by the B1_64 row constant \(<.031229\) costs less than \(1.53\cdot10^{-7}N+o(N)\), once. Small rough \(j\) may still carry a signed excess. [B1_64 row constant](b1_64_triple_rows.md)

## Finite gate at \(J=\lceil p^{.403}\rceil\)

The verifier compares complete factorizations with an independent enumeration of prime-power divisors \(d>D\) using cropped floor counts. It separates the cutoff boundary, higher powers, moved weights, the pooled floor discrepancy, and replacement of the prime-power reference by the harmonic reference. The tolerance is \(0.00122\) times the actual test length over \(\log p\). It uses all nine record starts, the distributed B1_64 sample and holds up to \(9{,}000{,}000{,}001\). The optional flag --failures prints individual discrepancies. [Run the finite gate](b1_70_large_indices.py)

| Test | 141 full windows | 141 shorter prime-free interiors |
|---|---:|---:|
| Prime-power incidences / higher powers | 40,503 / 9,668 | 138 / 25 |
| Incidences with \(j=J\) omitted by the product cut | 45 | 1 |
| Excluded incidences at \(d=D\) | 137 | 4 |
| Actual minus harmonic reference at most the tolerance | 141 | 115 |
| Absolute actual minus harmonic reference within tolerance | 30 | 34 |
| Absolute pooled floor error within tolerance | 104 | 31 |
| Absolute difference between references within tolerance | 30 | 30 |

Thirty starts have no prime-label rows. All 111 remaining full windows fail the two-sided harmonic trial, and all 111 fail the two-sided comparison of references. The five record full windows with positive row counts are \(31{,}397,\ 370{,}261,\ 492{,}113,\ 1{,}357{,}201,\ 2{,}010{,}733\); each passes the one-sided trial. At the largest hold \(J=10{,}270\), the normalized observed high-\(j\) weight is \(0.0434882908\), the prime-power reciprocal reference \(0.0433849436\), and the harmonic reference \(0.0552623440\). All enclosure widths are below \(10^{-15}\). These finite differences give no onset for the uniform \(o(N)\) replacement. The unpriced part includes \(j=2\), whose genuine typical contribution is \((\mathcal M/2+o(1))N\) by the weighted three-prime simplex estimate at start \(p/2\) and width \(H/2\). Rounding an endpoint costs \(p^{o(1)}\), and the inverse map from rounded starts to \(p\) has multiplicity at most two. [Typical weighted products in short intervals](b1_56_rank_rows.md)
