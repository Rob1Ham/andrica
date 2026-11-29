# B1_75. Genuine crossings of the complementary upper scores

Of the 664,579 prime starts \(2\le p\le10^7\), **3,644** have \(J/N>2.796\), and **5,278** have \(R/N>2.796\), where \(R=J+T_{\rm all}\). The previous 141 full windows all had \(R/N\le2.796\). Their 138 in-range starts and three larger controls still pass when independently recomputed. All the new threshold crossings contain genuine primes. They provide finite tests of an eventual estimate, with no conclusion about its onset or about Andrica at an isolated failed window. [Previous 141-window test](b1_73_switch_check.py) · [Composite score](b1_63_marked_composites.md)

## Scores and populations

The interval is exactly \((p,p+H]\), \(H=1+\lfloor 2\sqrt p\rfloor\), \(N=H/\log p\), and \(P\) is the number of primes in that interval. Keep squarefree sites \(n\) with all prime factors greater than \(p^{1/6}\). A factor is marked when it is at most \(p^{.19}\). For \(t_q=\log q/\log n\), put \(e(x)=x(1-x)^{42}-(1-x)x^{42}\). At a composite the local \(J\) equals \(1+Z+D-\sum_{q\ \mathrm{marked}}(1+t_q+e(t_q))\). The semiprime coefficient is \(Z=2t_{\min}\), the quartet coefficient is \(Z=-1-K_4\), and \(Z=0\) otherwise. Here \(K_4=\sum_{i<j}(1-2t_i-2t_j)_+\). The odd-composite missing-label debit \(D\) equals \(2\sum_qe(t_q)\) on triples. On quintuples the verifier uses the full missing-label inclusion–exclusion formula. Even ranks have \(D=0\). Primes contribute zero. \(T_{\rm all}\) reverses the negative score on every single-mark triple, so its local \(R\) is exactly zero. Every other site contributes equally to \(R\) and \(J\). [Missing-label formula](b1_59_missing_factor.md)

Counts in the table use strict inequalities on scores divided by \(N\). The two prime-deficit filters exclude \(p<1000\) and overlap. The mark-available filter asks whether the exponent interval contains a prime, regardless of its occurrence in the physical window.

| Prime starts | Windows | \(J>2.796N\) | \(R>2.796N\) | \(R>2.826N\) |
|---|---:|---:|---:|---:|
| All | 664,579 | 3,644 | 5,278 | 2,415 |
| At least 1,000 | 664,411 | 3,643 | 5,277 | 2,414 |
| At least 1,000 and \(P\le.90N\) | 7,952 | 1,600 | 1,951 | 1,278 |
| At least 1,000 and \(P\le.80N\) | 325 | 115 | 123 | 101 |
| No available mark prime | 16,921 | 1,098 | 1,098 | 660 |
| An available mark prime | 647,658 | 2,546 | 4,180 | 1,755 |
| At least 1,000,000 | 586,081 | 2,279 | 3,723 | 1,535 |
| At least 5,000,000 | 316,066 | 47 | 104 | 8 |
| At least 9,000,000 | 62,090 | 0 | 0 | 0 |

There are 1,701 starts with \(J>2.826N\). Of the 2,863 starts with \(2.796<R/N\le2.826\), 1,632 pass \(J/N\le2.796\) after including the actual triple credit. Of the 2,415 starts with \(R/N>2.826\), exactly two pass the \(J\) trial, at 1,413,551 and 1,759,729. The last observed crossings of the lower decimal threshold are at 5,346,883 for \(J\) and 5,347,157 for \(R\). The last \(R>2.826N\) is at 5,281,163. Windows at nearby starts overlap, so the counts describe starts and cannot be interpreted as independent trials.

The first \(J\) and \(R\) crossings occur at \(p=193\), with three primes in 28 sites and both scores approximately \(2.9583504461N\). For \(p\ge1000\) the deepest relative prime deficit is at 1,321, with five primes in 73 sites, \(P/N=0.4922016647\), and both scores approximately \(2.4699397520N\). The maximal scores above five million are \(J/N=2.8237337154\) and \(R/N=2.8354404751\), at 5,281,049 with 270 primes in 4,597 sites. Above nine million both maxima occur at 9,452,341 with \(J/N=2.7328578887\) and \(R/N=2.7581837139\).

## Where the excess occurs

Both global maxima occur at 287,347, with 69 primes in 1,073 sites and \(P/N=0.8082225180\). At this height no prime lies in the mark band. Among starts for which the mark band contains a prime, both maxima occur at 637,883. Here the available mark is 11 and \(P/N=0.7862300094\). The nearest start passing the \(R\) trial is 638,159, 276 integers away. It has exactly the same width and the same prime cutoffs, but more primes. A second passing comparison at 359,761 has the same cutoffs and \(P/N=0.7889137041\).

Each rank entry below gives the exact site count followed by its contribution to \(R/N\), rounded to nine decimal places. Primes and rank five contribute zero at these four starts. The last column is a subset of the semiprime entry and includes the full local \(J\), including the unit contribution. Either the height or the site logarithm in the exponent cutoff selects exactly the same strip sites at these four starts.

| \(p\) | \(H,P\) | \(J/N\) | \(R/N\) | Rank 2 | Rank 3 | Rank 4 | Rank 2, smaller exponent in \((.480,.494]\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 287,347 | 1,073 / 69 | 3.025919262 | 3.025919262 | 136 / 2.658128039 | 32 / .374835880 | 2 / −.007044657 | 6 / .138839836 |
| 637,883 | 1,598 / 94 | 2.967544434 | 2.985544377 | 207 / 2.700251232 | 51 / .326208472 | 3 / −.040915326 | 7 / .115231728 |
| 638,159 | 1,598 / 108 | 2.750795357 | 2.770295152 | 192 / 2.472766373 | 52 / .326217942 | 2 / −.028689164 | 6 / .098758756 |
| 359,761 | 1,200 / 74 | 2.761846556 | 2.779825366 | 152 / 2.545003643 | 33 / .255867019 | 3 / −.021045295 | 5 / .105261911 |

Between the two nearby windows the semiprime contribution differs by \(0.227484859N\) in normalized units. The triple contributions differ by less than \(0.000010N\) and the quartet credit partly offsets the semiprime difference. Removing every strip semiprime at 637,883 would still leave \(R/N>2.8703\). This finite pair motivates testing the remaining semiprime bands against pointwise prime deficiency. A conclusion about isolated failures would require a uniform estimate for those remaining bands.

The nine required maximal-gap starts are below both thresholds.

| \(p\) | \(H\) | \(P\) | \(J/N\) | \(R/N\) |
|---:|---:|---:|---:|---:|
| 7 | 6 | 2 | .519577466 | .519577466 |
| 23 | 10 | 2 | 1.271106169 | 1.271106169 |
| 113 | 22 | 2 | 1.761436163 | 1.761436163 |
| 1,327 | 73 | 5 | 2.635229192 | 2.635229192 |
| 31,397 | 355 | 30 | 2.257295291 | 2.273726650 |
| 370,261 | 1,217 | 87 | 2.554621044 | 2.580227644 |
| 492,113 | 1,404 | 98 | 2.647090127 | 2.672699932 |
| 1,357,201 | 2,330 | 155 | 2.610283533 | 2.647723086 |
| 2,010,733 | 2,837 | 188 | 2.638457878 | 2.653821847 |

## Reproduction and error bounds

Run `python3 -B research/scratch/b1_75_upper_scan.py --limit 10000000 --sanitize`. The optional `--dump new_path` preserves every prime, width, prime count and six integer endpoints. Each score endpoint has units of \(10^{-12}\). The default uses a temporary directory. The driver needs Python 3 and a C++17 compiler with signed 128-bit integer support. The sanitizer run uses runtime undefined-behavior checks. [Driver and independent checks](b1_75_upper_scan.py) · [Native interval implementation](b1_75_upper_scan.cpp)

- An independent Python prime sieve verifies the total number of distinct increasing starts. A least-factor sieve supplies every site through 10,006,325. The native scan advances a deque as the physical window moves and rebuilds it whenever either prime cutoff changes. The driver computes these changes through exact integer powers and bisection. Removing a deque element subtracts its stored lower bound from the accumulated lower bound and likewise for the upper bound. This preserves the current-window enclosure without accumulating subtraction error from old sites.
- Logs have integer scale \(L=2^{55}\). Write \(n=2^k m\), \(1\le m<2\), and \(x=(m-1)/(m+1)\le1/3\). The 16 positive terms of the series for \(2\operatorname{atanh}(x)\) bound \(\log m\) from below, and the same computation at \(x=1/3\) bounds \(\log 2\). With downward integer arithmetic the error in each odd power is below two units of \(1/L\). Indeed the error in the squared base is at most \(1+2/3\) units. The next odd power gains at most \(2/9+(1+2/3)/3+1<2\) units. Each divided series term loses less than three units including division, and the remaining series tail is bounded by \(2L/[33\cdot3^{33}(1-1/9)]<1\) unit. The log interval therefore allows \(100(k+1)\) units.
- The other arithmetic uses width-enclosing integer operations on the \(10^{12}\) scale. Products of nonnegative intervals round each endpoint outward. Signed sums and differences use the corresponding endpoint signs. Accepted squarefree factorizations have rank at most five on every enumerated site, including starts \(2,3,5\). The implementation checks ranks and scales during the scan. For the bounded domain, prime logarithms are below 17. A site score is bounded in magnitude by 50 grid scales, even using the coarse bounds of one for each clipped probability, at most six quartet pairs, and at most five marks. Therefore each 64-bit window endpoint is below \(6325\cdot50\cdot10^{12}<3.2\times10^{17}\) in magnitude. Its product with the scaled log is below \(2\times10^{35}\), inside signed 128-bit range. Mantissa products are bounded by \(L^2\). Sieve indices and square-root loop products stay below \(4.1\times10^7\).
- Across the census the maximum observed normalized interval width was \(1.6\times10^{-11}\). The nearest of the four score thresholds still had clearance at least \(8.24081\times10^{-7}\). The driver certifies strict decisions by separation from the interval, and maxima by separation from all runner-up upper bounds. The independent Python check recomputes the 138 previous in-range windows, extrema, first crossings and selected diagnostic cases from full factorizations, directed logarithms and the B1_59 coupon formula. It separately recomputes the three former large controls at 10,000,019, 1,300,000,003 and 9,000,000,001. These checks concern finite arithmetic.
