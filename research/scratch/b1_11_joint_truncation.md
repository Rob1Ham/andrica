# B1_11. The cost of truncating the tiny cofactor for the same signed weight

The denominator-90 incumbent with rough-only margin **0.05909629664987** fails Ford–Maynard’s composite sign after the hard divisor cutoff. An open neighborhood of a five-factor pattern has weight **+1**, and arbitrarily large squarefree integers realize that neighborhood. On the lattice, reoptimizing every rough weight and every allowed tiny correction to the excluded coefficients gives a rational upper bound **below −0.046265** once the mixed-factor signs and masses are restored. This second result is about the finite model. Neither conclusion depends on RH or GRH. [Incumbent coefficients](b1_11_weight.tsv) · [Finite certificate](b1_11_joint_truncation.py) · [Prime-window test](b1_11_gate.py) · [Original weight search](b1_09_weight_search.md)

## The identity and the remaining signed term

Use \(\gamma=13/23,\ \theta=7/15,\ \nu=1/30\). In Ford–Maynard (7.12)–(7.14), decompose a divisor of \(m\) into a rough part \(d\) with prime factors at least \(m^\nu\), and a tiny part \(e\) with prime factors below \(m^\nu\). Put \(P_t(m)=\prod_{q\mid m,\ q<m^\nu}q\), over distinct primes. With \(g_d=g(v(d;m))\), including \(g_1=1\), their hard-cut divisor sum is

\[
 H_{\rm cut}(m)=\sum_{d\mid m,\ P^-(d)\ge m^\nu}g_d
       \sum_{e\mid P_t(m),\ de\le m^\gamma}\mu(e).
\]

Define \(H_{\rm full}\) by removing only the cutoff from the inner sum, with the rough weights still zero for \(d>m^\gamma\). Exact inclusion–exclusion gives

\[
 \Delta_g(m)=H_{\rm cut}(m)-H_{\rm full}(m)
 =-\sum_d g_d\sum_{e\mid P_t(m),\ de>m^\gamma}\mu(e).
\]

In particular \(H_{\rm full}=0\) on each mixed integer. The identity groups all signs before taking any positive part. No packet from the restored least-prime expansion is subtracted again. For a nonnegative short-window sequence, dropping these mixed integers from a lower bound can cost \(\sum_m a_m[\Delta_g(m)]_+\). The comparison side also has its signed contribution. Lemma 7.18 makes the defect vanish on residual integers when the weight is supported in \(\mathcal G_1\). Proposition 7.19 also assumes that support and Type I/II and controls terms outside the prime and residual sets; extending the weight to \(\mathcal G_2\) does not import that proposition. [Ford–Maynard, pp. 35–37 and 51–52](../../prime-producing-sieves.pdf) · [Earlier cancellation check](b1_10_baker_harman_coverage.md)

There is a direct range obstruction to pricing the bare terms by Baker–Harman Lemma 2. In any ordering of tiny primes, at the first crossing the previous total is at most \(\gamma\), and the appended exponent is strictly less than \(\nu\). The resulting divisor exponent is less than \(\gamma+\nu=413/690=3/5-1/690\), below the lower endpoint of both ranges of that lemma. Additional Selberg divisors or a new grouping would require a fresh estimate. The Robert–Sargos calculation in B1_10 prices particular rectangles and signs; none of those bounds repairs a failed composite sign. [Range and coefficient checks](b1_10_baker_harman_coverage.md)

## A continuous obstruction for the displayed incumbent

The supplied table freezes the B1_09 denominator-90 primal that permits excluded coefficients of orders up to three. Its 1,538 nonzero entries have common denominator 22,620 and absolute value at most 9. Unlisted nonempty entries are zero. Off the lattice, assign each rough prime exponent its nearest multiple of \(1/90\) (midpoints upwards), look up the sorted tuple, and impose the actual rough divisor cutoff. This gives one explicit extension.

Consider \(p=(1,9,10,30,40)/90\). Splitting the last part into \(20/90+20/90\) gives a refinement with each part below \(1-\gamma\) and no subset sum in \([42/90,48/90]\). The closest subset sums on either side are \(41/90\) and \(49/90\). There is one tiny part, \(1/90\). Among rough subsets, only \((10,40)/90\) crosses \(\gamma\) when this part is appended. Its coefficient is exactly +1. Hence \(H_{\rm cut}=+1\), contradicting the lower-sieve requirement \(H\le0\) on this residual.

The same conclusion holds on the open sum-one neighborhood with every coordinate displaced by less than \(10^{-4}\). Keep the last part split equally. All rounding labels are preserved; all relevant subset sums move by less than \(5\cdot10^{-4}\). The nearest threshold distance for integer multiples of \(1/90\) to \(\gamma\) is \(51/90-\gamma=1/690\). Band avoidance and cutoff classifications persist. For arbitrarily large \(Y\), choose one prime in each \([Y^{p_i},2Y^{p_i}+2]\) by Bertrand’s postulate. Their sizes are distinct for large \(Y\); in their product \(m\), the normalized prime exponents tend to \(p_i\). These are genuine residual composite integers where the proposed sign fails. They do not imply a prime-free Andrica window.

## Restoring all mixed sign constraints on the lattice

The finite model retains all the [B1_09 definitions](b1_09_weight_search.md) of the residual set, tiny-completion test, multiplicities and rational permutation masses. It now includes **3,711 rough and 18,029 mixed** composite patterns. Mixed patterns have at least one tiny part of size 1 or 2 in units of \(1/90\). On every mixed pattern the stipulated full Möbius factors cancel all lattice-\(\mathcal G_1\) columns. Every excluded rough key has total 49 or 50. For a key of total 50, no positive tiny part fits under \(90\gamma\). For a key of total 49, just one tiny part of size 1 fits. Write \(M_y\) for the rough subset multiplicity and \(k_1\) for the number of tiny parts of size 1. Therefore *all* remaining mixed terms are the linear form

\[
 H(p)=\sum_{y\in\mathcal G_{2,N}} M_y(p)g_y+
           k_1(p)\sum_{y\in\mathcal G_{2,N},\ |y|=49} M_y(p)c_y .
\]

Hard truncation sets \(c_y=-g_y\). The free test gives each \(c_y\) its own unlimited real coefficient. For the original primal, hard truncation gives positive signs on 3,013 mixed patterns and negative signs on 1,367. The discrete mass-weighted sums of positive and negative magnitudes are 1.4018723989 and 0.7026349021, respectively. A positive mixed term violates the sign even if its contribution to the comparison integral would be positive. With the original rough coefficients fixed, 16 positive mixed patterns have **no adjustable correction** in the singleton/pair/triple model. The five-factor pattern above is one of them.

| Reoptimized family | Real variables | Exact-certification upper bound, rounded upward |
| --- | ---: | ---: |
| Excluded keys of size at most 3, hard Möbius truncation | 1,574 | −0.097156 |
| Same keys, independent admissible tiny corrections | 1,630 | −0.046271 |
| Excluded rough keys of every size, independent admissible tiny corrections | 1,690 | −0.046265 |

Here “size” means the number of rough factors. Lattice-\(\mathcal G_1\) coefficients of every size are optimized in every row, with their ordinary tiny Möbius factors retained. The sign constraints are \(A_i g\le-1\) on rough rows and \(A_i g\le0\) on mixed rows. The modeled objective is \(1+\sum_{\rm rough}\mu_i+(A^T\mu)\cdot g\). Duplicate mixed linear forms are aggregated with their exact masses. For each family the verifier recovers rational \(z\ge0\), checks \(A^T z=A^T\mu\) in every coordinate and obtains the upper bound \(1+\sum_{\rm rough}\mu_i-\sum_{\rm rough}z_i\). The bound holds for arbitrary real coefficients in each specified family. A different treatment of the admissible \(\mathcal G_1\) tiny coefficients, or a continuum dual, lies outside these certificates.

## Gate 0 on actual integer windows

For the same nearest-bin extension test \(D(p)=(\log p/H)\sum_{p<m\le p+H}[\Delta_g(m)]_+ < 0.05909629664987\ldots\), using the exact rational incumbent value internally and \(H=1+\lfloor2\sqrt p\rfloor\). This checks the positive arithmetic debit over all integers; selecting only residual integers could reduce it. The reference margin comes from the rough *finite* model. Passing this benchmark does not verify a continuous main term.

Every prime start in \([10^3,10^7]\) and the nine required maximal-gap starts were included, with overlapping starts counted once. All **664,414** windows have zero eligible tiny-prime events and zero failures because their right endpoints are below \(2^{30}\). The normalized debit at 7, 23, 113, 1327, 31397, 370261, 492113, 1357201 and 2010733 is individually zero.

To get a nonvacuous test, use the first prime above each of \(2^{30},2\cdot10^9,10^{10},10^{11},10^{12}\). At these heights \(2\) is the only possible tiny prime. The defect is identically zero at odd integers. At even \(m\) it equals the sum of \(g_d\) over odd divisors with \(d^{23}\le m^{13}<(2d)^{23}\). The program enumerates these divisors with integer endpoints, includes repeated powers as a single divisor each, and sums the coefficients before splitting signs.

| Starting prime | \(H\) | Nonzero-coefficient divisor hits | Integers with positive defect | Integers with negative defect | Normalized positive debit | Normalized negative magnitude |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,073,741,827 | 65,537 | 2,172 | 75 | 1,974 | 0.02415801 | 1.42119318 |
| 2,000,000,011 | 89,443 | 3,097 | 107 | 2,815 | 0.02681338 | 1.54198946 |
| 10,000,000,019 | 200,001 | 7,547 | 542 | 6,461 | **0.11237390** | 1.82497692 |
| 100,000,000,003 | 632,456 | 23,761 | 3,161 | 18,708 | **0.25805639** | 1.88641442 |
| 1,000,000,000,039 | 2,000,001 | 68,453 | 4,760 | 58,360 | **0.10874160** | 1.94773629 |

Three of the five extra windows exceed the benchmark. Exponent bins are verified by exact integer powers on the window endpoints and, if a boundary moves, on the individual integer. All sums use rational coefficients. Outward-enclosed 55-digit decimal logarithms decide comparisons with zero tolerance. The test does not evaluate an eventual uniform bound above these heights.

Reproduce with Python including NumPy, SciPy and SymPy:

```sh
python3 research/scratch/b1_11_joint_truncation.py
python3 research/scratch/b1_11_gate.py
```

The fixed hard-cut weight fails a necessary sign on infinitely many integers. The lattice certificates also reject an entire class of repairs. Deriving an admissible positive continuous margin for a different candidate and a uniform signed comparison within that margin is still open.
