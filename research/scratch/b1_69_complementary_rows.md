# B1_69. The signed excess by complementary divisor

Keep the B1_68 notation. For each genuine prime pair \((q,b)\) let \(Y=p/(qb)\), \(J=\lfloor Y/D\rfloor\), \(h=H\) on the full window, and \(N=h/\log p\). For \(j\ge2\) define \(E_j\) as the observed \(w\Lambda(d)\) over \(qbdj\in(p,p+h]\), \(d>D\), less the sum of \(h w_0/(qbj)\) over pairs with \(j\le J\). A single factorization can contribute at several prime powers. At \(j=1\) retain just the observed \(w\Lambda(c)\) for composite prime powers \(c\). Then the composite excess in B1_68 is exactly the sum of this last term, all \(E_j\), and
\[
 K=\sum_{q,b}\frac{h w_0}{qb}
 \left(H_J-\log Y+\sum_{d\le D}\frac{\Lambda(d)}d\right),
 \qquad H_J=\sum_{i=1}^J\frac1i .
\]
Uniformly as \(p\to\infty\), \(K=o(N)\). The harmonic and von Mangoldt sums give \(\log J+\gamma+O(1/J)\) and \(\log D-\gamma+o(1)\), respectively. Both cutoffs grow by fixed powers and \(\log(JD/Y)=o(1)\). The composite self-divisor also contributes \(o(N)\) by B1_68. These estimates have no finite onset attached. [Exact composite identity](b1_68_partner_powers.md) · [Von Mangoldt reciprocal estimate](b1_26_divisor_balance.md)

## The finite correction changes the interpretation

We tested the signed excess itself on the B1_68 panel of 141 full windows and their 141 shorter prime-free interiors, including the nine required record starts. The strict cutoff excludes 151 full and five shorter incidences with a prime power exactly equal to \(D\). Recomposition with the original composite excess passed on all 282 intervals. The common upper trial \(.00122N\) failed on 47 full windows and 40 interiors. Among the 47 full failures the largest positive excess among the four proper-index groups came from \(j=2\) in 12, from \(3\le j\le7\) in 19, from \(8\le j\le31\) in 16, and from \(j\ge32\) in zero. In the 40 shorter failures those counts were 6, 12, 12 and 10. The underlying factor tests and the reciprocal cutoffs are exact. The numeric comparisons use directed rational enclosures. [Reproduce the panel and failure lists](b1_69_complementary_rows.py)

| Contribution divided by \(N\) | Mean on the 47 full failures | Full window at \(p=9{,}000{,}000{,}001\) |
| --- | ---: | ---: |
| \(j=2\) | 0.00027830 | 0.00009269 |
| \(3\le j\le7\) | 0.00319972 | −0.00022418 |
| \(8\le j\le31\) | 0.00157748 | −0.00028507 |
| \(j\ge32\) | −0.01075745 | −0.01240431 |
| Composite self-divisor | 0.00103620 | 0.00004411 |
| \(K\) | 0.01275063 | 0.01197569 |

The \(j\ge32\) excess on its own was nonpositive on every full failure. Adding \(K\) takes that pair of terms above \(.00122N\) in 30 of the 47 failures. The combined excess for \(2\le j\le31\) crosses the same threshold in 31. At the largest start, \(0.0144651N\) of the harmonic reference even lies beyond the largest possible \(j\) for integer \(d>D\) because the smaller divisor cutoff is still 1. Dropping the broad tail on the strength of its finite sign would give the wrong next test. A scale-dependent tail, with both sides compared to the same range, does admit a uniform estimate. [Large complementary indices](b1_70_large_indices.md)
