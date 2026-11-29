# B1_25. Can a unique factor partner detect a prime-deficient window?

**Deprioritize the unique-partner argument as a route to a uniform prime bound.** It identifies every eligible product precisely. On the fixed factor range tested below, 284 of the 351 genuinely low-prime-count windows exceeded the proposed cap. A second obstruction applies at arbitrarily large heights on paper. At true prime starts one can retain the positions and weights of all marked products, the total mass in short cells and the rough-count reference, yet violate both proposed bounds after redistributing the mass of primes. The ordinary arithmetic estimate for a genuinely empty window of Andrica width remains open.

## The estimate and the attempted factor switch

For a prime start $p$ put $H=1+\lfloor2\sqrt p\rfloor$, $I=(p,p+H]$, $N=H/\log p$, and $P=\pi(p+H)-\pi(p)$. For semiprimes $qr\in I$ with $q\le r$ use $t=\log_p q$ and $w(t)=\max(0,\min(1,(t-b)/(a-b)))$, with $a=117/274$, $b=8307/54800$. Write $W_m$ for the sum of these weights on $1/6<t\le0.499999$. B1_24 gives $\liminf(P+W_m)/N>0.2417$ and proves the target $(W_m-3P)/N\le0.23$ eventually when $P/N\ge0.803$. A uniform tail in the remaining regime, together with the lower bound, would force primes in every sufficiently large window. [B1_24 derivation](b1_24_prime_deficit.md)

Choose $S=(1/4,3/10]$ and $W_S$ its contribution. This lies inside the factor range with a distinct large prime for each eligible product. Its long-interval mean coefficient is
$$
L_S=\int_S\frac{w(t)}{t(1-t)}\,dt=0.112180507636\ldots .
$$
This wave tests a **chosen 25% reduction** at $P/N<0.803$, namely $W_S/N\le0.75L_S=0.084135380727\ldots$. For that allocation the sufficient complementary estimate at the **same start** is $(W_m-W_S-3P)/N\le0.23-0.75L_S=0.145864619272\ldots$. Other allocations could still prove the combined target. [Integral evaluator](b1_23_richert_bounds.py)

On $S$, $r>p^{0.70}>H$ eventually. For each prime $r$ its contribution comes from the single integer $q_0=\lfloor p/r\rfloor+1$, subject to $q_0r\le p+H$, $q_0$ prime and $\log_p q_0\in S$. Switching the order gives the exact sum $\sum_q w(\log_p q)C_q$, where $q$ runs over primes in the slab and $C_q=\pi((p+H)/q)-\pi(p/q)$. Put $B_q=H/(q\log(p/q))$. Prime partial summation gives $\sum_q w B_q=(L_S+o(1))N$. To attain the tested reduction, at least a $1/6-o(1)$ fraction of this weighted reference would have to occur at $C_q<0.9 B_q$. Indeed, if that fraction is $f$, the other terms alone supply $0.9(1-f)\sum_q wB_q$. The switch provides no implication from a deficit of terminal primes to this deficit among the cofactor counts. The other factors matter numerically too. Their long-interval coefficient is about $0.93007019-L_S=0.81788969$, well above the entire allowance of $0.23$. [Full middle-band mean](b1_23_richert_semiprime.md)

## Genuine prime-free intervals at other lengths

Let $p^+$ be the next prime, $h=p^+-p-1$, and use $h/\log p$ for this calculation. These interiors partition the composites. For $X<p\le2X$ the sum of $W_S$ over the interiors divided by $\sum_p h/\log p$ tends to $L_S$. The denominator is asymptotic to $X/\log X$ by telescoping and the prime number theorem. For the numerator freeze the factor exponents at $X$, sum the macroscopic prime number theorem for the cofactor and apply prime partial summation to $q$. Moving either factor cutoff by a bounded multiplier costs $o(X/\log X)$, and $w(\log_p q)-w(\log_X q)=O(1/\log X)$. The two end gaps fit in macroscopic boundary strips of arbitrarily small relative width. The same prime count bounds their contribution. [Macroscopic incidence calculation](b1_23_richert_semiprime.md)

Baker–Harman–Pintz gives $h\ll p^{0.525}$. Thus every slab hit satisfies $r>h$ and the exact floor-partner formula at all sufficiently large starts. The length-weighted mean above forces $W_S/(h/\log p)>0.75L_S$ in genuinely prime-free interiors at arbitrarily large heights. Any proof valid for *every* width on the basis of prime absence and the singleton formula would fail this test. Whether such an interior ever contains a full Andrica window remains precisely the issue. [Baker–Harman–Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

## Full-width model with local mass and divisor data fixed

Consider nonnegative bounded weights $\nu(n)$ on the actual integers of $I$. Write $P_\nu$ and $W_{m,\nu}$ for the corresponding weighted counts. The following paper construction tests the implication from $P_\nu=0$ and the data listed below to either cap. It uses the ordinary primes as factor labels everywhere. Those same genuine primes still occur as integers in the underlying window.

**Supply of sites at the required positions.** Work in $X<p\le2X$. Choose $L=\lfloor\sqrt X/\log^2 X\rfloor$ and a second marked slab $C=(0.30,0.36]$. Use recipient semiprimes $\ell s$ whose smaller prime satisfies $X^{0.147}<\ell\le X^{0.150}$. For a proportion $1-o(1)$ of the prime starts in the shell, every full cell $(p+jL,p+(j+1)L]$ up to and including the one covering the right endpoint has the following estimates, uniformly in $j$:

| Sites counted in the cell | Count in units of $L/\log X$ |
| --- | ---: |
| Primes | $1+o(1)$ |
| Recipient semiprimes | $c_D+o(1)$, where $c_D=\int_{0.147}^{0.150}dt/[t(1-t)]=0.0237259053\ldots$ |
| Semiprimes in $S$, with weight $w$ | at least $L_S-o(1)$ |
| Semiprimes in $C$, with weight $w$ | at least $L_C-o(1)$, where $L_C=\int_C w(t)\,dt/[t(1-t)]=0.175696874158\ldots$ |

Here is the transfer from the short-interval prime theorem to these statements. For fixed $q\le (2X)^{0.36}$ use scale $Y=X/q$ and length $h=L/q$. The minimum limiting exponent of $h$ relative to $Y$ is $(0.5-0.36)/(1-0.36)=7/32>1/6$. For any fixed $A$, the sum of $\Lambda-1$ on $(y,y+h]$ has error $O(h/\log^A Y)$ outside measure $O_A(Y/\log^A Y)$ on $[Y,2Y]$. The bound $O(h\log X)$ on the exceptional set gives an integrated absolute error $O_A(Yh/\log^A X)$ by increasing the input exponent. A bounded number of dyadic intervals covers translated endpoints. [Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Higher uniformity II*, §1.1, equation (1.5)](https://link.springer.com/article/10.1007/s00222-026-01408-6)

Change variables $x=qy$ and add the absolute errors over the smaller primes, also allowing $q=1$ for prime sites. The cost is $O_A(XL\sum 1/q\,/\,\log^A X)$, with $\sum 1/q=O(\log\log X)$. Markov's inequality gives an aggregate error $O_A(L/\log^A X)$ outside measure $O_A(X/\log^A X)$ after increasing the input exponent again. Rounding $x$ to an integer changes the aggregate by $O(X^{0.36}\log^2 X)$, negligible here. Higher prime powers contribute at most the same order: for each $q$ the cofactor cell is shorter than the spacing of squares at height $\asymp X/q$, and each fixed higher exponent has at most $O(1)$ values there. Dividing the prime logs by $\log(X/q)$ incurs relative error $O(1/\log X)$ uniformly, since cofactor heights differ from $X/q$ by a bounded factor. For a moving slab $(\alpha,\beta]$ restrict to $(2X)^\alpha<q\le X^\beta$ and use the lower weight $w(\log q/\log(2X))$. Prime partial summation in the resulting main term $L\sum w/[q\log(X/q)]$ gives the tabulated coefficients. The recipient range is fixed in $X$ and has unit weight for this site count. The union over $O(\log^2 X)$ cell translations still omits only $o(X/\log X)$ integer starts, hence a vanishing fraction of the prime starts.

**Construction.** Merge the final partial cell, if present, into the preceding full cell. In each resulting cell $J$, give prime sites weight zero, add $P_J/D_J$ to the original unit at each of its $D_J$ recipient sites, and give all other sites weight one. Here $P_J$ is the actual number of primes removed in $J$. Each merged cell has at least one full cell's supply of recipients and at most two full cells' supply of primes. Thus $D_J>0$ and $0\le\nu\le1+3/c_D$ eventually. The following data agree with ordinary counting measure:

- The mass in every cell is exactly its length. Any interval within $I$ meets at most two partial cells, so its mass error is $O(L/\log X)=O(N/\log^2 X)$.
- Every divisor indicator on every offset has the original weighted value for **composite** divisors $2\le m\le p$. A recipient $\ell s$ has only $1,\ell,s,\ell s$ as divisors, and $\ell s>p$. A removed prime also exceeds $p$.
- Every multiple of a prime in the marked smaller-factor range or its possible larger-factor range retains unit weight, including multiples with a composite partner. Indeed $\ell<p^{1/6}$ and $s>(p+H)/p^{1/6}$ eventually. Both factors lie outside both marked ranges. The same disjointness from positive Richert semiprimes follows from $0.150<b$. In particular every marked semiprime, floor partner and offset is kept.
- The canonical rough count at $z=\lfloor p^{117/800}\rfloor$ and the empirical B1_24 background $\sum R(n)(3-\sigma(n))$ agree **in each cell**. Both changed site types are $z$-rough since $117/800<0.147$. Both have $R=1,\sigma=0$ eventually, since $U=\min(\lfloor\log p\rfloor,\lfloor p^{1/6}\rfloor)<X^{0.147}$. Consequently the explicit reference $B_p$ approximates this background to the original $o(N)$. [Definitions and inclusion–exclusion bound](b1_24_prime_deficit.md)

Summing full cells gives $W_{S,\nu}/N\ge L_S-o(1)$ and $(W_{m,\nu}-W_{S,\nu})/N\ge L_C-o(1)$. Thus at the **same** full width and modeled $P_\nu=0$, both allocated bounds fail and $W_{m,\nu}/N\ge0.28787738-o(1)>0.23$. This works on a relative-density-one set of prime starts in each sufficiently large shell.

There is a concrete arithmetic discrepancy. Summed over recipient primes $\ell$ in the specified range, the change on their divisor rows is exactly
$$
\sum_\ell\sum_{\substack{n\in I\\\ell\mid n}}(\nu(n)-1)=P=(1+o(1))N.
$$
Every recipient has exactly one such factor. A pooled bound forcing agreement to $o(N)$ on those rows detects the redistribution. The construction neither supplies all the original sieve discrepancy hypotheses nor makes an ordinary prime-free window. It rules out implications for the specified weighted data. A theorem using further arithmetic information, including the unit mass of every integer, is outside its scope.

## Gate 0 on actual integer windows

The density screen covered every prime in $[1000,10^7]$ plus $7,23,113,1327,31397,370261,492113,1357201,2010733$ (664,414 starts after deduplication), and every prime in $[10000001,11000000]$ (61,938). All 351 with $P/N<0.803$ were in the first population. Every selected full window contained primes. The verifier also tested two unfiltered samples and their genuine gap interiors. Each row below counts strict exceedances, with the signed complement and combined expressions using the **actual** prime count. Gap rows use $h=p^+-p-1$ for the count scale and leave factor cutoffs frozen at $p$. [Floor-partner and independent factorization verifier](b1_25_candidate_gate.py)

| Population and width | Evaluated | Slab above $0.75L_S$ | Complement above allowance | Both | Combined above $0.23$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| All low-density starts, full | 351 | 284 | 0 | 0 | 0 |
| All primes in $[1000,10000]$ plus nine records, full | 1,069 | 600 | 0 | 0 | 0 |
| Same sample, low-density subset | 123 | 81 | 0 | 0 | 0 |
| All primes in $[10000001,10002000]$, full | 121 | 121 | 0 | 0 | 0 |
| Primary sample, gap interiors of widths 1–147 | 1,069 | 177 | 554 | 128 | 575 |
| Holdout sample, gap interiors of widths 1–83 | 121 | 24 | 72 | 21 | 72 |

Among the 351 low starts, 154 exceeded even the *full* mean $L_S$. All 3,833 slab products had $r>H$ and $q=\lfloor p/r\rfloor+1$. At $p=14033$, $H=237$ and $P=19$, the density is $0.765545032$ rounded. The 13 slab products include $11\cdot1277=p+14$ and $11\cdot1297=p+234$. Their normalized total is $0.219516927$ rounded. The signed complement is $-1.513486324$ and the combined value is $-1.293969397$. The verifier also enumerates later multiples when $r\le H$ outside the slab. There were 1,340 such complementary hits in the primary full sample and 1,275 in the holdout. Band cuts use integer powers. All normalized mass enclosures used for threshold decisions had width below $10^{-17}$.

### Finite check of the redistribution

A separate verifier uses a single cell equal to the whole window, the local recipient range $p^{0.147}<\ell\le p^{0.150}$, and complete factorization. Among the 351 low starts, 29 have a recipient. All 29 transfers preserve total mass, the canonical rough count and all the marked products. At these small heights the original cutoff $U$ includes the recipient prime. The empirical background consequently falls by exactly $3P$ in each case. The modeled slab exceeds its cap in 25 of the 29 and both the complement and the combined expression exceed their caps in all 29. All 121 starts in the smaller holdout have recipients and exhibit the same finite cutoff issue. These small cases verify only part of the model's hypotheses. [Transfer verifier](b1_25_transfer_gate.py)

At the independently factored prime start **$p=1{,}300{,}000{,}003$**, all the whole-window conditions hold with the original cutoff. Here $H=72{,}112$, $P=3{,}408$, $U=20$ and $z=21$. The 184 recipient semiprimes all have smaller factor 23. Moving $426/23$ units to each recipient preserves both the total and the original empirical background exactly. With weighted prime count zero, the normalized slab, complement and total are $0.10925314$, $0.81178960$ and $0.92104274$ rounded. All three exceed their proposed caps. This verifier uses rational enclosures of width below $10^{-17}$ for the comparisons. The short-cell version at arbitrarily large heights follows from the paper proof above.

To replay the two checks from the repository root, run

~~~sh
python3 -Bu research/scratch/b1_25_candidate_gate.py
python3 -Bu research/scratch/b1_25_transfer_gate.py
~~~

## Research decision

Retire further tuning of the slab cap as a standalone proof strategy. Reopen the switch only with an independent pointwise estimate linking a shortfall of ordinary primes in $I$ to the marked cofactor counts at that same $p$, with a bound on the rest of $W_m-3P$. The direct target is the signed sum with its actual arithmetic coefficients. If no such input is available, the existing unconditional exceptional-gap track offers a separate milestone with an explicit count of possible failures. Even a power-saving exception count can still admit one isolated gap. The results of this wave are paper arguments and reproducible finite calculations.
