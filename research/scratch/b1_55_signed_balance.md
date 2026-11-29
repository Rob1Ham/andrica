# B1_55. A uniform signed lower bound and a single debit for triples and quintuples

Let \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), and \(P\) count the primes in \(I\). Use only squarefree sites whose primes exceed \(p^{1/6}\). On a semiprime site let \(t_{\min}\) be the logarithm of its smaller prime divided by \(\log n\); write \(S_2=\sum_{\Omega(n)=2}2t_{\min}\) on these sites. Let \(N_4\) count four-factor sites. Define \(K_4\) by charging, on each such four-factor site, every unordered pair of prime factors \(q,r\) the nonnegative weight \((1-2\log(qr)/\log n)_+\). The following worst-window **paper inequality** uses no RH or GRH:
\[
 \liminf_{p\to\infty}\frac{P+S_2-N_4-K_4}{N}>0.255.                \tag{1}
\]
Thus a failed window would need enough semiprime mass to pay for both the four-factor count and its pair weights, as well as 0.255 itself. The pointwise upper estimate \((S_2-N_4-K_4-P)/N\le0.25\) eventually is open. In conjunction with (1) it would give a positive eventual prime-count coefficient exceeding 0.0025. It has no proved onset. The cubic divisor identities and actual cofactor signs determine the combination used here. [Cubic calculation](b1_54_cubic_minorant.md)

## Separating the untwisted and Liouville terms

For \(0\le a\le1\) write
\[
 k_a(t)=(1-2t)[1+2at(1-t)],\quad
 B_a(n)=1-\sum_{r\mid n,\ r\ {\rm prime},\ r^2<n} k_a(\log r/\log n).
\]
Let \(B_a\) and \(T_a\) be the sums of \(B_a(n)\) and \(\lambda(n)B_a(n)\) on the specified squarefree rough sites. Primes give 1 in \((1-\lambda(n))B_a(n)/2\). For odd \(\Omega(n)\ge3\) we have \(B_a(n)\le B_0(n)\le0\). In fact, if all factors lie below \(\sqrt n\), then \(B_0(n)=3-\Omega(n)\), while with a larger factor of exponent \(u>1/2\) it is \(4-\Omega(n)-2u\). Even sites contribute zero to the odd part. Hence \(2P+T_a\ge B_a\) at every start. At \(a=1\) this recovers the one-sided folded cubic test. At \(a=0\) the complementary-divisor identity is the ordinary von Mangoldt identity. The lower bound below uses the actual distribution of rough sites in a square-root window.

Put \(z=1/6\), \(c=5/8\), \(b=3/8\). The factorable lower sieve from B3_04 at level approaching \(p^c\) gives at least \((R-o(1))N\) rough sites, with \(R=(2/c)\log(c/z-1)=3.2\log(11/4)\) from the linear sieve function at \(c/z=15/4\). Removing nonsquarefree rough sites costs \(o(N)\) by the square-divisor bound in B1_54, including the pure powers. For the single-prime debit, the pooled upper sieve for a fixed exponent slab uses the cofactor level ceiling
\[
 L(t)=\begin{cases}c-t&z\le t\le b,\\1-2t&b<t<1/2.\end{cases}
\]
The first branch is the well-factorable marked estimate of B1_30. In the second branch use a separate bounded coefficient on the cofactor divisor of exponent \(u\). At \(t>3/8\), \(u<1-2t\) gives \(2(t+u)-1<u<3/2-2(t+u)\) and \(t+u<3/4\) when the product exceeds the trivial range. The separated exponential-sum proof therefore extends throughout each compact subinterval of this branch. The first branch has \(L/z<3\); the upper linear-sieve main coefficient is \(2/L\). If necessary sift to the smaller cutoff with exponent just below \(L/2\). Use a fixed level slack and finitely many slabs first. The strip within \(\delta\) of \(1/2\) costs \(O(\delta N)\) because \(k_a=O(\delta)\) there, there are \(O(N)\) rough sites by a fixed upper sieve, and each has a bounded number of labels. The single join at \(3/8\) can be covered by the fixed-margin older estimate on a shrinking strip. Freezing \(\log n\) at \(\log p\) produces negligible error. After passing to the limits this gives
\[
 \liminf B_a/N\ge c_a=R-D_a,\qquad
 D_a=2\int_z^{1/2}\frac{k_a(t)}{tL(t)}\,dt .
\]
The certified values are \(c_0=0.5516907234\ldots\), \(c_{1/4}=0.2864673439\ldots\), and \(c_1=-0.5092027946\ldots\). In particular the untwisted linear and interpolated bounds are positive, even though the single-prime estimate with the original cubic coefficients would not prove this. [Marked and full factorable sieve](b1_30_factorable_richert.md) · [Separated sum and levels](b1_24_prime_deficit.md) · [Unconditional factorable remainder](b3_04_factorable_sieve.md) · [Directed integral certificate](b1_55_signed_balance.py)

The linear choice is the more forgiving one for this method. On each site write \(B_a(n)=B_0(n)-aJ(n)\), where \(J(n)\ge0\) sums the difference of the two prime debits. The same sieve upper bounds its summed mass by \((D_1-D_0+o(1))N\), by linearity of the integrand and nonnegativity of the weight. It follows that \(T_0/N-c_0\le T_a/N-c_a+o(1)\) in the sense of a uniform limiting upper bound on the difference. A uniform improvement using interpolation would have to exploit the actual signed \(\lambda(n)J(n)\).

## How the two positive exceptional terms are paid

For these squarefree sites \(\Omega(n)\le5\) eventually: six distinct integers exceeding \(p^{1/6}\) already have product greater than \(p+H\). Further, a product of three such distinct integers exceeds \(\sqrt n\). Thus a site with four or five factors has no factor prime above \(\sqrt n\). The preceding explicit evaluation of \(B_0(n)\) gives the exact identity
\[
 T_0=-P+S_2
     +\sum_{\Omega(n)=3}(2t_{\max}-1)_+
     -N_4+2N_5 .
\]
Let \(K\) charge the above pair weight on **every** squarefree rough site. On a triple the weight equals \((2t_{\max}-1)_+\). On a five-factor site each pair has a complementary three-factor product larger than \(\sqrt n\), so all ten weights are positive. Their sum is exactly \(10-2\cdot4=2\), since each prime occurs four times among the pairs. Primes and semiprimes pay zero. Therefore
\[
 T_0=-P+S_2-N_4-K_4+K.                                             \tag{2}
\]
The negative four-factor credit and the weight on the smaller products in each partition survive (2); triples and quintuples now share a single nonnegative upper estimate.

## Uniform upper bound for the pair weight

Group each marked pair of distinct primes as \(d=qr\), of exponent \(s=\log_p d\) between \(1/3\) and \(1/2+o(1)\). For the upper bound keep its genuine unordered factor labels and sieve its remaining cofactor from above for primes up to \(p^{1/6}\). On a fixed slab in \(s\) the coefficient of \(d\) is bounded, since it is either zero or has a unique unordered two-prime factorization. With a bounded coefficient on the expanded sieve divisor of exponent \(u\), distinguish that divisor in the B1_24 separated discrepancy. Its upper exponent ceiling is
\[
 A(s)=\min(1-2s,1/2-2s/3).
\]
Indeed these are the two strict conditions \(2(s+u)-1<u<3/2-2(s+u)\). The full product also stays below exponent \(3/4\). The ranges of small \(u\) for which the product exponent is less than \(1/2\) with slack use the elementary floor bound. By keeping fixed slack on compact subintervals, the two arguments overlap. One may take the Selberg square radius just below \(p^{A(s)/2}\), strictly below the roughness cutoff. The comparison coefficient per row is at most \(2/A(s)\) in units of \(N/d\). For example the normalizing sum over squarefree divisors of size at most the radius is at least its harmonic series, by grouping positive integers by their radical. The expanded coefficients are divisor bounded and fit the power-saving discrepancy with fixed slack. The endpoint \(s\ge1/2-\delta\) costs \(O(\delta N)\) before passage to the limit, by the same rough-site upper bound and bounded number of factor pairs per site.

Integrating over the two prime labels gives a factor of \(1/2\) for their order and the inner reciprocal density \((2/s)\log((s-z)/z)\). Thus
\[
 \limsup K/N\le\int_{1/3}^{1/2}
     \frac{1-2s}{A(s)}\,\frac2s\log(6s-1)\,ds<0.29665.           \tag{3}
\]
The apparent singularity at the upper limit cancels: the first ratio is identically 1 on \([3/8,1/2)\). A 4,096-rectangle outward rational sum certifies (3); below \(3/8\) the ratio is decreasing. Combining (2), (3) and \(2P+T_0\ge B_0\) proves (1). [Integral certificate](b1_55_signed_balance.py) · [Factorwise bounds for pooled divisor sums](b1_24_prime_deficit.md)

## What would distinguish a failed start

Simply deleting terminal prime labels can defeat the proposed upper bound while leaving all true semiprime positions, four-factor positions, pair weights and their divisibility relations intact. In a long interval \(S_2/N\) has mean \(2\int_{1/6}^{1/2}dt/(1-t)=2\log(5/3)\). The long four-factor count coefficient is at most \(1/3\). Indeed its integral is over the three-dimensional exponent simplex, with density \(1/(24t_1t_2t_3t_4)\), giving an upper bound \(6^4(1-4/6)^3/(24\cdot 6)=1/3\). On a four-factor site let \(a\le b\le c\le d<1/2\) be the ordered logarithmic exponents. The three complementary partitions contribute \(|1-2(a+b)|+|1-2(a+c)|+|1-2(a+d)|\). The first two sums of exponents are at most one half. Splitting at \(a+d=1/2\) gives the exact weight \(\max(1-4a,4d-1)<1\), so \(0\le K_4\le N_4\). The same long coefficients hold in the mean of normalized full windows over prime starts by reversing the incidences as in B1_23. The backward square-root interval has the expected number of prime starts outside the short-interval prime number theorem exceptional set; all the site weights are bounded, and Brun–Titchmarsh controls the remaining starts. Thus the uncancelled mean \((S_2-N_4-K_4)/N\) exceeds 0.35. The mean with the terminal prime count subtracted is at most \(2\log(5/3)-1<0.022\). This control changes the prime-site weights and does not satisfy unit counting measure, or a theorem using the actual terminal deficit as an arithmetic input. [Reverse prime-start incidence calculation](b1_23_richert_semiprime.md)

Numerically, on all 141 tested full windows the untwisted lower trials \(B_0/N>0.5516\) and \(B_{1/4}/N>0.2864\) passed. The corresponding proposed signed upper bounds \(T_0/N<0.55\) and \(T_{1/4}/N<0.28\) each passed on 140/141. Both failed at 1,327, with respective observed values 0.56667855 and 0.51455048. On true shorter gap interiors the linear lower trial passed on 74/141, the upper trial on 65/141, and the two together on zero. The interpolated counts were 82/141, 54/141 and zero. At the largest prime the full-window linear values were 1.91019405 and −0.03773026, while the 41-site interior gave 1.05507574 and +1.23444392. All factorization checks used genuine sites; the asymptotic argument supplies no numerical onset. [Signed cofactor gates](b1_55_signed_balance.py) · [Four-factor and joint debit gates](b1_55_pair_debit.py)

The final comparison in (1) passed its lower threshold of 0.255 on all 141 full windows. The proposed upper bound of 0.25 passed on 138, failing at \(p=113,1327,8317\). Deleting only the terminal primes made the upper bound fail in 140 windows. On the 141 genuine shorter prime-free interiors, 86 passed the lower bound, 55 passed the upper bound and none passed both. The inventory covered 84,728 squarefree rough-site incidences in full windows and 386 in the shorter interiors. At \(p=9{,}000{,}000{,}001\) the normalized signed upper expression was about −0.08730 with primes present and +0.91378 after deletion. [Reproducible thresholds and exact factor checks](b1_55_pair_debit.py)

The next question is the upper side of (1). Express each four-factor site by its three partitions into two semiprime products, ordered so the smaller product is below \(\sqrt n\). Use the same reciprocal positions to compare the true prime-partner count in \(S_2\) with the true semiprime partners and \(K_4\) in those partitions. Retain the terminal prime count at this start. A bound of 0.25 for the normalized signed difference would leave strict slack in (1). Test the accessible product-exponent ranges against the deletion control before seeking a bound for the complement.
