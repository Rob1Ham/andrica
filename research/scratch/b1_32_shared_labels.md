# B1_32. Can one shared prime label conceal a terminal deficit?

Across nine prime starts, one shared prime label and its single-hit compensators deleted every terminal prime weight **only at \(p=7\) with the sole constraint \(k=1\)**. Its partner-weighted middle semiprime mass was below the relaxed \(0.48N\) target. Under the stronger finite cutoff \(K=\lfloor Y/H\rfloor\), all nine one-label maxima were strictly below full deletion. Several partial changes were substantial. Three explicitly observed columns together delete the entire terminal mass at two larger starts with \(K=\lfloor p^{1/4}\rfloor\) and yield \(W_m>0.48N\). Each construction preserves the specified finite cofactor sums at an ordinary prime start. [Gate script](b1_32_shared_labels.py) · [Signed target and frozen semiprime weights](b1_30_factorable_richert.md)

## Exact scope and the one-column optimum

Let \(H=1+\lfloor2\sqrt p\rfloor,\ Y=p+H,\ z=\lfloor p^{1/5}\rfloor,\ M=\lfloor p/z\rfloor\). A prime label \(r\) carries log mass \(\nu(r)\log r\) in every occurrence \(p<jr\le Y\), \(j\le M\). Initially \(\nu=1\). The frozen data are the sums of these masses over \(k\mid j\), for every \(1\le k\le K\). Because their harmonic references are fixed, preserving these sums exactly also preserves the corresponding B1_31 errors. B1_31 proves an \(o(H)\) sum of absolute errors for actual weights at \((\gamma,\kappa)=(1/5,1/4)\). Equality to the observed data is the stronger model test used here. The second choice \(K=\lfloor Y/H\rfloor\) is a finite boundary test beyond that asymptotic statement. [Harmonic row theorem and its scope](b1_31_visible_cofactor_rows.md)

Select one prime \(r\le H\) with at least two integers in
\[
J_r=\{\lfloor p/r\rfloor+1,\ldots,\min(M,\lfloor Y/r\rfloor)\}.
\]
Give each occurrence the same change \(\delta\) in log mass. The only other move allowed is to change actual labels greater than \(H\) with their unique index \(j\le K\). Write \(G_j\) for this pool and \(L_j=\sum_{q\in G_j}\log q\). In particular \(G_1\) contains the ordinary terminal primes. All other prime labels keep their original mass. Final weights must be nonnegative. This finite optimization allows an arbitrarily large positive multiplier on an occupied pool.

For \(C_k=\#\{j\in J_r:k\mid j\}\), the total compensating change in pool \(G_j\) must be \(v_j\delta\), where
\[
v_j=-\sum_{m\le K/j}\mu(m) C_{jm}.
\]
Indeed \(\sum_{j\le K,\ k\mid j}v_j=-C_k\). The system is triangular and invertible, including its first row. A missing pool with \(v_j\ne0\) forbids any nonzero move in either direction. When \(v_1=0\) the terminal change is zero. Otherwise take \(\sigma=-\operatorname{sign}(v_1)\), \(\delta=\sigma u\), \(u\ge0\). The maximal step is

\[
u_*=\min\left(\left\{\frac{L_j}{-\sigma v_j}:1\le j\le K,\ \sigma v_j<0\right\}
        \cup \left\{\log r:\sigma<0\right\}\right).
\]

The first set includes the terminal capacity. The optimum deletes \(|v_1|u_*/L_1\) of the ordinary terminal **log mass**. It is attained by distributing each change in proportion to the original log masses of an occupied pool. Terminal weights then have a common multiplier, so the same fraction of the terminal prime count is removed. Disjoint pools and the single global value of \(\delta\) ensure that every label has a consistent final weight.

## Gate 0 on the one-label family

The script enumerates candidates twice, by full factorization of every site and by the interval defining \(J_r\). It checks each integer column equation for every \(k\le K\), even if the corresponding transfer has a missing pool. It encloses logs by adjacent multiples of \(10^{-18}\), compares capacities with exact prime-product arithmetic when enclosures overlap, and uses zero decision tolerance. Brackets below have both endpoints rounded outwards in millionths. Counts in each cutoff column give positive optima out of all candidate labels, alongside the largest feasible fraction.

| Actual prime start | \(z\) | \(K=\lfloor p^{1/4}\rfloor\) | Positive / eligible | Maximum fraction | \(K=\lfloor Y/H\rfloor\) | Positive / eligible | Maximum fraction |
| ---: | ---: | ---: | ---: | --- | ---: | ---: | --- |
| 7 | 1 | 1 | 2/2 | 1 | 2 | 0/2 | 0 |
| 23 | 1 | 2 | 3/3 | [0.377127, 0.377128] | 3 | 1/3 | [0.188563, 0.188564] |
| 113 | 2 | 3 | 3/6 | [0.769058, 0.769059] | 6 | 1/6 | [0.263900, 0.263901] |
| 1327 | 4 | 6 | 8/12 | [0.930995, 0.930996] | 19 | 5/12 | [0.248435, 0.248436] |
| 31397 | 7 | 13 | 35/49 | [0.528663, 0.528664] | 89 | 14/49 | [0.528663, 0.528664] |
| 370261 | 12 | 24 | 92/136 | [0.587136, 0.587137] | 305 | 26/136 | [0.019542, 0.019543] |
| 492113 | 13 | 26 | 104/163 | [0.246370, 0.246371] | 351 | 33/163 | [0.013927, 0.013928] |
| 1357201 | 16 | 34 | 156/246 | [0.576681, 0.576682] | 583 | 34/246 | [0.015214, 0.015215] |
| 2010733 | 18 | 37 | 174/296 | [0.547033, 0.547034] | 709 | 43/296 | [0.547033, 0.547034] |

There were 913 candidates at each cutoff. At the quarter-power cutoff 336 had \(v_1=0\), and all 577 other candidates admitted a positive transfer. At the boundary cutoff 198 had \(v_1=0\), 558 further candidates required a missing pool, and 157 admitted a positive transfer. There were no undecided comparisons. [Exact columns, binding rows and maximizing labels](b1_32_shared_labels.py)

**The two full one-label examples.** At \(p=7,\ H=6,\ K=1\), the terminal pool is \(\{11,13\}\). For \(r=2\), \(J_r=(4,5,6)\) and \(v_1=-3\). Take \(\delta=\log(143)/3\). For \(r=3\), \(J_r=(3,4)\), \(v_1=-2\), and \(\delta=\log(143)/2\). In both examples the only marked semiprime is \(10=2\cdot5\). The marked row with smaller prime 2 and prime partner 5 stays fixed. Using the B1_30 weight on the smaller factor and the modeled weight on the prime partner, \(W_m/N\in[0.240948,0.240949]\) in both examples. If both prime labels are multiplied at a semiprime, the \(r=3\) value is unchanged while the \(r=2\) value is in \([0.816001,0.816002]\). The latter uses a different statistic. At \(K=2\) the required one-hit pool for \(j=2\) is empty, stopping both.

**A feasible partial witness.** At \(p=1327,\ K=6\), the label 11 has \(J_{11}=\{121,\ldots,127\}\). Increasing it by \(u=\log(269\cdot271\cdot277)\) in log mass requires \(-2u\) in the terminal pool and \(-u\) in each of pools \(2,3,4,5,6\). The indicated three primes exhaust pool 5 at this step. All other pools have enough mass. This removes more than 93% of the terminal weight while keeping all six sums exact.

At \(p=2010733\), \(r=1399\) has two cofactors \(1438=2\cdot719\) and \(1439\) prime. For every \(K\) from 2 through 709 the only nonzero compensators are \(v_1=v_2=-1\). The pool \(G_2\) limits this direction to the same 54.70% at both tested cutoffs. Shared prime labels can therefore produce a large finite transfer even when many cofactor rows are fixed.

## Gate −1 for sums of columns

At each of the following starts, three of the enumerated columns have disjoint negative proper rows. For each shared label its only nonzero \(v\)'s are \(-1\) at \(j=1\) and \(-1\) at the indicated proper row.

| Start and cutoff | Shared prime labels | Corresponding cofactor intervals \(J_r\) | Negative proper rows |
| --- | --- | --- | --- |
| \(31397,\ K=13\) | 163, 193, 311 | 193–194, 163–164, 101–102 | 2, 4, 6 |
| \(370261,\ K=24\) | 811, 677, 1049 | 457–458, 547–548, 353–354 | 2, 4, 6 |

At the first start \((L_2+L_4+L_6)/L_1\in[1.040503,1.040504]\), at the second it lies in \([1.084376,1.084377]\). Let \(\rho=L_1/(L_2+L_4+L_6)\). For each proper row \(j\in\{2,4,6\}\), give its associated shared label an increase \(\rho L_j\) in log mass, multiply every weight in \(G_j\) by \(1-\rho\), and set all terminal weights to zero. The three column identities guarantee equality of every stated \(k\)-row. All multipliers remain nonnegative.

Testing the marked products explicitly gives the following. In \(W_{m,\nu}\) each actual marked semiprime \(qs\), \(q<s\), contributes \(w(\log_p q)\nu(s)\). The last column reports the alternative symmetric product with a further factor \(\nu(q)\).

| \(p\) | Altered marked cofactor rows \(q\) | \(W_{m,\nu}/N\) with just the partner weighted | Both prime labels weighted |
| ---: | --- | --- | --- |
| 31397 | 101, 163 | [1.708095, 1.708096] | [20.397249, 20.397250] |
| 370261 | 353, 457, 547 | [2.645102, 2.645103] | [2.645102, 2.645103] |

Thus both examples exceed \(0.48\) after modeled terminal deletion. The original prime sites remain in the window and the affected marked cofactor rows have changed. The first higher detecting row is \(k=17\) at \(p=31397\) and \(k=59\) at \(p=370261\). These \(k\)'s divide a shared cofactor and lie above all four compensating indices \(1,2,4,6\). The peak label multipliers are approximately 32.005 and 91.184. No claim of a uniform bound across increasing heights follows from these two finite witnesses.

## What a bounded model would require at large heights

Möbius inversion gives a bound uniform in \(K\le M\) for the effect of **each** shared label.

\[
|v_1|=\left|\sum_{j\in J_r}\ \sum_{\substack{k\mid j\\k\le K}}\mu(k)\right|
 \le \sum_{j\in J_r}\tau(j)
 \le (H/r+1)p^{o(1)}.
\]

The last bound is uniform since \(j\le p\) and \(\tau(j)\ll_\epsilon j^\epsilon\). Every occurring \(r\) exceeds \(z\), since \(jr>p\) and \(j\le p/z\). If \(\nu(r)\) is bounded independently of \(p\), the change at each appearance is \(O(\log p)\). Consequently \(L\) shared labels, with all other changes confined to the single-hit pools \(j\le K\), can erase at most

\[
L\,(H/z+1)p^{o(1)}
\]

of terminal log mass. This follows by linearity even if some of their compensating rows overlap. Allowing total absolute \(k\)-row error \(o(H)\) adds at most \(o(H)\) to the result, by applying the same inversion to the row errors and using \(|\mu|\le1\). At ordinary-density starts with \(L_1\asymp H\), deleting a fixed positive fraction therefore requires at least \(p^{1/5-o(1)}\) distinct shared labels under a uniform multiplier bound. The lower bound on the number of labels uses the ordinary-density hypothesis on the starting mass.

**Decision.** Switch from repeated single-label searches to testing whether many actual shared labels can supply distinct proper rows while their changes cancel at all higher detecting indices. The finite examples identify those indices explicitly, and the counting bound specifies the necessary scale. The question of an actual prime-free Andrica window remains open.
