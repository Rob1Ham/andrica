# B1_40. Semiprime pairs and prime partners at the same start

Let $I=(p,p+H]$, $H=1+\lfloor2\sqrt p\rfloor$, $N=H/\log p$. Give each marked semiprime $s=qr$ its B1_30 weight $w_s$ at label $t_s=\log_p q$, where $q\le r$ are primes and $1/6<t_s\le0.499999$. Write $W=\sum w_s$, let $P$ count the primes in $I$, and put $\Delta=1/512$. In both sums require $H/4<|s-n|<3H/4$. Define $A$ by counting each coprime marked pair once, with weight $w_s w_n$ and $|t_s-t_n|\ge\Delta$. Define $M$ by taking one mark and one genuine prime, with weight $w_s$, in either order. The signed statistic is $E=(A-3M)/N^2$.

Before the test we fixed the candidate upper bound $E\le0.00043$ from the B1_39 block estimate. The arithmetic below raises the necessary lower bound on $A/N^2$ at a sufficiently large failed start to **more than 0.01394879**. Thus the weaker ceiling 0.01394 also suffices for an eventual prime theorem. Both upper bounds at arbitrary prime-deficient starts remain open. The deductions here are on paper and unconditional. [Marked weights](b1_30_factorable_richert.md) · [Earlier lower bound and localization](b1_39_separated_semiprimes.md)

## Two different distributions of smaller factors

For each of two positive atomic measures of total mass $w_i$, let $a_i$ bound the mass in any interval of label length $\Delta$. In their product measure the mass of pairs with label difference of magnitude at least $\Delta$ is at least
\[
  (w_1-a_1)_+(w_2-a_2)_+.
\]
To prove this, order each measure by label, including fractions of tied atoms, and let $Q_i(u)$ be the label at cumulative rank $u$. With $b_i=a_i+\epsilon$, any two ranks $b_i$ apart have labels at least $\Delta$ apart, up to null endpoints. For $0<u<w_1-b_1$ and $0<v<w_2-b_2$, consider
\[
 Q_2(v+b_2)-Q_1(u),\qquad Q_1(u+b_1)-Q_2(v).
\]
Their sum is at least $2\Delta$. Each successful comparison gives a rank pair via a translation with unit Jacobian. The two images counted as successes have opposite signs of the label difference, so they are disjoint. Integrate over the rank rectangle, then let $\epsilon\downarrow0$. A nonpositive side gives the trivial bound zero.

Partition the physical window into a fixed number of equal cells. For a cell of relative length $|J|$, B1_39 localizes the two paper estimates
\[
 W_J+P_J\ge (c-o(1))|J|N,\qquad
 a_J\le (128\Delta+o(1))|J|N,\qquad c=0.48621.
\]
B1_30 provides strict limiting slack in the first constant. Put $r=c-128\Delta=0.23621$. At large height every separated pair is coprime by B1_39. Apply the rank bound in each pair of distinct cells whose Cartesian product lies fully inside the ordered band. The area of that band is $1/4$. Each point has total degree $1/2$ if either order is allowed, since the allowed displacements are exactly a semicircle modulo $H$. For prime densities $x,y$ in two cells use $(r-x)_+(r-y)_+\ge r^2-r(x+y)$. Each cell enters the loss with total partner length at most $1/2$. First pass to the limit in height at fixed mesh, then refine the mesh. Uniformly along sequences of prime starts this gives
\[
 A/N^2\ge r^2/4-(r/2)P/N-o(1),\qquad r^2/4=0.013948791025.
\]
In particular at an empty start the coefficient has strict limiting slack. The bound gives more than 32 times the previous $0.000435125$ band coefficient. Ordinary starts can supply this much too. B1_30 gives local marked mass at least $0.52633-o(1)$ per unit length on a relative-density-one set of prime starts, as justified cellwise in B1_39. Replacing $c$ by this number yields $A/N^2>0.019$ there eventually. [Local sieve estimates](b1_39_separated_semiprimes.md)

## How much the prime partner contributes

Write $B_s$ for the partner semicircle and $U=3.437889$. The B1_24 upper bound for $W+P$ applies on each fixed physical cell with its length normalization. Its rough-count upper sieve and its least-factor lower sieve both have main terms proportional to physical length. Their endpoint estimates and positive exceptional-square errors localize as in B1_39. To make the result uniform for moving semicircles, cover each by cells on a fixed fine mesh and send the mesh width to zero. This gives $W(B_s)+P(B_s)\le (U/2+o(1))N$. The analogous lower bound is $(c/2-o(1))N$. Endpoint rounding contributes $O(1)$ for each fixed cell. [Upper bound and sieve slack](b1_24_prime_deficit.md) · [Uniform localization](b1_39_separated_semiprimes.md)

Consequently $M\le (U/2+o(1))PN$. Combining with the first calculation gives
\[
 E\ge r^2/4-\tfrac12(r+3U)P/N-o(1).
\]
An eventual ceiling at the original 0.00043 would imply $\liminf P/N>0.0025628$. An eventual ceiling at 0.01394 still implies a strictly positive lower prime density. Both require further arithmetic and an onset that can be joined to a finite prefix.

Conversely $2A\le(U/2+o(1))WN-M$, by summing the local upper bound at each mark and removing the prime contribution. Thus $E\le0+o(1)$ when $M\ge (U/14)WN$. At a relative-density-one set of prime starts, the actual prime count in each semicircle is $(1/2+o(1))N$, uniformly in its center. This follows by the fine-cell prime estimates in B1_25. It proves the proposed bound on that set. For any start, summing the lower bound on $W(B_s)+P(B_s)$ at each *prime* also gives
\[
 M\ge (c/2-o(1))PN-2P^2/3.
\]
Indeed, four cyclically ordered positions cannot have all six pair distances in the band, since all four successive cyclic gaps would exceed $H/4$. Turán's bound for the resulting graph on the $P$ prime positions gives at most $P^2/3$ unordered edges. This controls $M$ in terms of the true prime count in severe deficits, while still allowing $P=M=0$. [Fine-cell arithmetic](b1_25_candidate_positions.md)

## Which interpretations fail

* The B1_25 construction deletes terminal prime labels and retains every actual marked site. It preserves each cell's total mass, the specified rough counts, composite-divisor rows and the marked-factor incidences documented there. The normalized $A$ is unchanged and $M=0$, so the model violates even the 0.01394 ceiling on ordinary starts. Actual unit weights and the full prime-divisor balances are additional conditions. [Exact model scope](b1_25_candidate_positions.md)
* The limiting position and label constraints alone allow a homogeneous example with mark density $128\,dx\,dt$ on $0<x<1, 0.495<t<0.495+c/128$ and zero prime measure. It attains $A/N^2=(c-128\Delta)^2/4$. Taking $c+\epsilon$ accommodates a strict lower input. The example concerns continuous measures. It does not certify integer factorizations.
* Even the scalar condition $W-3P\le0.48N$ need not imply the signed pair ceiling for abstract local distributions at **positive** prime density. An eight-cell calculation satisfies that scalar constraint and all the preceding cell mass and factor-cap inequalities, but has $E>0.1077$. The arithmetic relations between different cells remain unverified in this example. [Exact models and constants](b1_40_rank_bounds.py)

## Finite tests

The two predicates were tested independently using rational log enclosures and zero decision tolerance. The detailed set contains the nine specified maximal-gap starts, all 2,094 primes in $[1000,20000]$, the earlier 68 starts with $P/N<0.73948$ from the stated screen, the 121-prime ten-million holdout, and $9,000,000,001$. Overlaps leave 2,231 distinct prime starts. The shorter intervals are actual prime-free interiors ending one before the next prime, with the width and normalization recomputed and factor cutoffs frozen at the original start. [Detailed verifier](b1_40_mixed_pairs.py)

| 2,231 distinct starts | Failures at 0.00043 | Failures at 0.01394 |
| --- | ---: | ---: |
| Actual full windows | 0 | 0 |
| Full windows with the prime labels deleted | 2,230 | 2,229 |
| Actual shorter prime-free interiors | 616 | 615 |

The full windows yielded 51,300,551 eligible unordered marked pairs and 67,890,894 mixed pairs, counted per window. Direct factor and pair enumeration checked 2,103 full windows and every shorter interior. At $p=9,000,000,001$ the full counts are 40,749,611 and 53,235,047, respectively. The fixed finite graph and translated-rank controls include 19,684 synthetic cases. [Exact pair and rank checks](b1_40_mixed_pairs.py)

A separate complete census certified \(E\le0\) at all 664,414 prime starts in \([1000,10^7]\) together with the nine records, after deduplication. For 663,482 starts, each possible half-circle has at most six times as many semiprimes as primes. To certify this with integer arithmetic, place its opening point in one of 16 cells. Bound the semiprime count above by the enclosing nine closed cells and the prime count below by the inner seven cells with endpoints excluded. This implies \(2A\le6M\) by summing the bound against the actual marks. The other 932 starts were all evaluated with the exact signed-pair algorithm. Independent enumeration checked all 173,880 combinations of center, site and width through width 80 for the inner and outer containments. [Full-range verifier](b1_40_full_range.py) · [Boundary checks](b1_40_rank_bounds.py)

**Decision.** The mixed comparison distinguishes the genuine full-width data from the deletion experiment. A model preserving the marginal sieve data still violates it. The next test uses the genuine identity $\log m=\sum_{d\mid m}\Lambda(d)$ on each partner semicircle, then bounds the part with small prime-power divisors uniformly in the actual start. [Divisor cutoff and remaining cofactor sum](b1_41_prime_divisor_cutoff.md)
