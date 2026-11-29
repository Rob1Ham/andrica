# B1_26. What can divisor counts tell us about a missing prime?

**Unconditional paper results.** A sufficiently large prime-free Andrica window would need more than $0.24338026N$ middle semiprimes, improving $0.2417N$. It would also force a total excess of prime cofactors, measured in logarithmic weight, of at least $(0.93939187-o(1))H$ **outside** the small-prime rows changed by the B1_25 model. A proof of Andrica would need to control how that excess is distributed among the other cofactors. The paper bounds have no effective joint starting height.

Throughout, $p$ is prime, $H=1+\lfloor2\sqrt p\rfloor$, $I=(p,p+H]$, $Y=p+H$, $N=H/\log p$, and $P=\pi(Y)-\pi(p)$. For a semiprime $qr\in I$ with $q\le r$, put $t=\log_p q$ and $w(t)=\max(0,\min(1,(t-b)/(a-b)))$. Here $d=117/800$, $a=117/274$, $\lambda=0.645$, $b=a(1-\lambda)=8307/54800$, and $v=0.499999$. Let $W_m$ be the weighted count restricted to $1/6<t\le v$. The signed target is $(W_m-3P)/N\le0.23$ in the limsup. The previous upper bound settles it on starts with $P/N\ge0.803$. [B1_24 bounds and thresholds](b1_24_prime_deficit.md)

## Small-prime rows recover the mass removed in the model

For any weight $\nu$ on the actual sites of $I$, let $A_j^\nu=\sum_{j\mid n,\ n\in I}\nu(n)$, and write $A_j$ for unit weights. Suppose that the total mass is $H$, the rows for every composite $2\le j\le p$ agree, and all semiprime sites of positive weight $w(t)>0$ retain unit mass. These are data preserved by the B1_25 construction. For all sufficiently large $p$ they give the exact identity
$$
P-P_\nu=\sum_{\ell\le p^b,\ \ell\ {\rm prime}}(A_\ell^\nu-A_\ell).
$$
Indeed, each $n$ with at least three prime factors counted with multiplicity has a composite proper divisor $j=n/P^-(n)\ge n^{2/3}>H$ and $j\le Y/2<p$. Its row singles out that site, forcing $\nu(n)=1$. Every remaining composite whose weight can change has exactly two factors and exactly one prime divisor $\ell\le p^b$. The original and weighted prime sites have no divisor in this range. Summing the changes and using the exact total proves the identity, with no bound on individual weights needed. [Original model and its hypotheses](b1_25_candidate_positions.md)

For unit weights $|A_\ell-H/\ell|<1$. The sum of these absolute errors up to $p^b$ is $o(N)$ even with the trivial bound $p^b$. Agreement with the same main terms to total absolute error $o(N)$ therefore prevents the removal of $(1+o(1))N$ prime mass from a typical start in this model. These hypotheses include the actual values at all positive semiprime sites. They do not give a lower bound for the baseline $P$ at an exceptional start.

## A stronger lower bound for the ordinary window

Start with the B1_24 signed Richert score on integers without a prime factor below $\lfloor p^d\rfloor$. In units in which a prime has score one, the old debit for a distinct prime factor of exponent $t$ is $(1-t/a)_+/\lambda$. Cap this debit at one and call it $c(t)$. If a debit was capped then the resulting score $1-\sum c(t)$ is at most zero. Otherwise the old score applies. The same prime-plus-weighted-semiprime majorant and the same square-divisor and endpoint errors from B1_24 thus still apply. In each exponent slab the pooled upper sieve works with arbitrary bounded nonnegative coefficients on the marked divisors. Applying it directly with the capped coefficients saves
$$
G_1=\int_d^b\frac{4(b-t)}{(a-b)t(1-t)}\,dt
=\frac4{a-b}\left[b\log(b/d)+(1-b)\log((1-b)/(1-d))\right]
=0.001640515175\ldots
$$
in the *upper bound on the debit*. The two semiprime endpoint charges have the same values as in B1_24. [Pooled sieve and endpoint derivation](b1_24_prime_deficit.md)

There is a second credit when two distinct small factors occur at the same site. Let $k$ be the number of its distinct prime factors with $d<\log_p\ell\le0.15$. All have $c=1$, and $k\le6$ eventually since $7d>1$. Adding $\binom{k}{2}/3$ to the score preserves its majorant: at $2\le k\le6$ this adds at most $k-1$ to a score already at most $1-k$. For $k=0,1$ it adds zero.

Pool unordered pairs of distinct primes in this range by their product $m$. Unique factorization makes the coefficient on $m$ at most one. Its exponent $T$ lies in $[2d,0.30]$, where the B1_24 distribution argument with $m$ distinguished gives cofactor level exponent $3/4-3T/2\ge0.30$. That argument permits arbitrary bounded coefficients on $m$. Use a fixed level exponent $\xi<0.30$ with $\xi>2d$, sieve the cofactor from below at $p^d$ and then let $\xi\uparrow0.30$. The factors of $m$ already exceed the cutoff. In this range the lower linear sieve has normalized coefficient $(2/\xi)\log(\xi/d-1)$. The reciprocal sum over pairs tends to $\tfrac12\log^2(0.15/d)$ by prime partial summation, with the diagonal square terms vanishing. The gain from the pair score is therefore at least
$$
G_2=\frac{\log^2(0.15/d)}{6}\,\frac{2}{0.30}\log(0.30/d-1)
=0.000035618055\ldots .
$$
The square exceptions already discarded in the pointwise Richert comparison have total cost $o(N)$, also with this bounded score. [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf) · [Matomäki–Zuniga-Alterman, §2.3](https://arxiv.org/html/2405.19063v3#S2.SS3)

Adding the two gains to the prior certified lower coefficient gives **$\liminf(P+W_m)/N>0.24338026$**. Each counted semiprime has weight at most one, so a sufficiently large empty window would contain more than $0.24338026N$ distinct middle semiprimes. The prior limsup below $3.437889$ still applies. For example, the slightly looser comparison $(W_m-3P)/N\le0.243$ now has strict separation from the lower bound and holds eventually on $P/N\ge0.79873$. The original $0.23$ comparison would give $\liminf P/N>(0.24338026-0.23)/4$ if extended uniformly. [Arithmetic certificate and finite score check](b1_26_richert_gate.py)

## The prime deficit fixes two sums over genuine divisor rows

Use $z=\lfloor p^{1/3}\rfloor$, $M=\lfloor p/z\rfloor$, and $\vartheta(x)=\sum_{r\le x,\ r\ {\rm prime}}\log r$. Define the centered proper-prime divisor and cofactor sums by
$$
D=\sum_{z<r\le p,\ r\ {\rm prime}}\log r\,(A_r-H/r),\qquad
E_j=\vartheta(Y/j)-\vartheta(p/j)-H/j\quad(2\le j\le M).
$$
On ordinary counting measure we have, **uniformly at every sufficiently large prime start**,
$$
\frac{D}{H}=\gamma-\frac P N+o(1),\qquad
\frac1H\sum_{j=2}^M E_j=1-\frac P N+o(1).
$$
A subscript $j$ denotes the integer cofactor, which may be composite. Both identities keep the dependence between counts arising from the same prime. The $o(1)$ in either is $O(1/\log^2 p+p^{-1/6}\log^2 p)$. The first formula uses the reciprocal-prime-power estimate at $p$, the second at $z$. [Ramaré, equation (1.1) and corollary to Theorem 1.1](https://ramare-olivier.github.io/Maths/PsiTildeSimple-Acta-2.pdf)

To see this, sum $\log n=\sum_{r^k\mid n}\log r$ over $I$. The left side equals $H\log p+O(1)$, and primes in $I$ contribute $P\log p+O(1)$. Write $\Lambda$ for the von Mangoldt function. The sum with $r^k\le z$ equals $H\sum_{s\le z}\Lambda(s)/s+O(z\log p)$ by the floor counts. All higher powers $r^k>z$, $k\ge2$, have total observed mass $O(p^{1/3}\log^2 p)$. In detail, their reciprocal main terms are $O(H\log z/\sqrt z)$: split at $r=\sqrt z$, use a geometric tail for each smaller base and sum $\log r/r^2$ over the larger bases. Unit floor errors for $k\ge3$ cost $O(p^{1/3}\log^2 p)$ over all powers up to $Y$. Squares with $r\le p^{1/3}$ cost $O(p^{1/3}\log p)$ beyond their main term. For $r>p^{1/3}$ write $n=jr^2$ with $j\le Y/p^{2/3}$. For each $j$ the possible $r$ occupy an interval of length $O(1/\sqrt j)$ and contribute $O(\log p)$. This also covers prime powers lying in $I$ itself.

For $D$, subtract the prime reciprocal main terms through $p$. All terms combine into $H\sum_{s\le p}\Lambda(s)/s$ up to the error for powers just bounded. Ramaré's estimate gives $\log p-\gamma+O(1/\log^2 p)$ for that sum. For the other identity, switch $z<r\le p$ in the observed sum to $j=n/r\ge2$. When $j\le M$, every prime in $(p/j,Y/j]$ satisfies $r>z$ and $r\le p$. The remaining $M<j\le Y/z$ comprise $O(1+H/z)$ rows of length $O(H/M)<1$ eventually. Their total cost is $O(p^{1/6}\log p)$. Finally $\sum_{j=2}^M1/j=\log M+\gamma-1+O(1/M)$, and $\log z+\log M=\log p+O(1/M)$. The constants give the second formula. Earlier canonical work treats sums of $\psi$-remainders at a different cutoff. Here the prime-only cofactors allow us to insert the semiprime weights in the same identity. [Canonical cofactor reduction](../../Andrica/FloorFreeChebyshevRemainderGateway.lean)

The all-cofactor balance also admits a reference with a power-saving error. If $T=\sum_{z<r\le p,\ r\ {\rm prime}}\log r\,A_r$ and $B=H(\log p-\sum_{s\le z}\Lambda(s)/s-1)$, the same convolution before inserting the reciprocal-sum asymptotic gives $T-B=H(1-P/N)+O(p^{1/3}\log^2p)$. Every term of $B$ is independent of the observed primes in $I$.

## How much excess can the donor rows carry?

Fix $d\le\alpha<\beta\le1/5$ and let $\mathcal D$ consist of the prime cofactors $j$ with $p^\alpha<j\le p^\beta$. The true prime-cofactor excess on this band satisfies
$$
-\log(\beta/\alpha)-o(1)\ \le\ H^{-1}\sum_{j\in\mathcal D}E_j\
\le\ 3\log(\beta/\alpha)+o(1).
$$
The lower estimate follows from nonnegative prime masses. For the upper estimate, partition the band into fixed exponent slabs and apply the B1_24 pooled upper sieve to the prime partners $r$. For a cofactor exponent $t$ the available level ceiling is $A(t)=(1-t)/2$. Sift up to the square root of a level taken a fixed power below the slab minimum. All genuine prime partners in these intervals survive. The normalized upper count per reciprocal $j$ tends at most to $2/A(t)$ as the slabs and level loss shrink. A partner has logarithmic weight $(1-t)\log p+O(H/p)$. Thus the upper coefficient for observed weight divided by $H$ is $\int_\alpha^\beta 2(1-t)\,dt/[tA(t)]=4\log(\beta/\alpha)$. The subtracted reciprocal sum contributes $\log(\beta/\alpha)+o(1)$. This bounds prime partners on the actual window. Merely counting all multiples of $j$ does not make this distinction. [Pooled discrepancy and prime-cofactor upper sieve](b1_24_prime_deficit.md)

In particular B1_25's band $(\alpha,\beta]=(0.147,0.150]$ absorbs at most $(0.060608122+o(1))H$ in signed excess. Every sufficiently low-density start therefore satisfies
$$
\frac1H\sum_{\substack{2\le j\le M\\ j\notin\mathcal D}} E_j
\ \ge\ 1-P/N-3\log(0.150/0.147)-o(1).
$$
At $P/N<0.803$ this leaves at least $(0.13639187-o(1))H$ on other cofactors, and at $P=0$ at least $(0.93939187-o(1))H$. Even the whole rough zero-weight band $(d,b]$ can account for at most $(0.10753840+o(1))H$. The complement here includes both prime and composite cofactors.

## Concentration on cofactors with no small prime factor

Set $E_1=\vartheta(Y)-\vartheta(p)-H$. For every $1\le k\le D_0=p^{1/10}$ there is the uniform estimate
$$
\left|\sum_{\substack{j\le M\\k\mid j}}E_j\right|
\ll \frac{H}{k\log^2p}+p^{1/3}\log^2p.
$$
Apply the preceding factorization to the integers in $(p/k,Y/k]$, now including cofactor one. Put $h=H/k$. The total log weight is $h\log(p/k)+O(\log p)$, allowing for the fractional endpoints. The divisors $s\le z$ contribute $h\sum_{s\le z}\Lambda(s)/s+O(z\log p)$. Each higher-power occurrence $s>z$ in these integers also occurs at the corresponding multiple in $I$, so its observed log weight is covered by the same uniform $O(p^{1/3}\log^2p)$ bound as before. Switching the primes $r>z$ to cofactors $j=k\ell$ gives the rows up to $M$ and a fringe of $O(1+H/(kz))$ rows of length less than one. Subtract $h\sum_{\ell\le M/k}1/\ell=h(\log(M/k)+\gamma)+O(H/M)$. Ramaré's estimate gives the assertion. In particular, **summing the absolute row errors over every $k\le D_0$ still gives $o(H)$**. The same proof works at each fixed level exponent less than $1/6$. Fixed $k\ge2$ therefore carry zero normalized limiting excess in aggregate over their multiples, even at a prime-free start.

Let $\mathcal R_y$ be the indices with no prime divisor below $y$, including 1, and put $s=\log D_0/\log y$. For $s\ge6$, uniformly for $2\le y\le D_0^{1/6}$,
$$
\frac1H\left|\sum_{j\le M,\ j\in\mathcal R_y}E_j\right|
\ll s^{1-s/2}+o(1).
$$
Here the $o(1)$ can be taken independently of $y$. To justify sieving these signed errors, write the two nonnegative sequences as $a_j=\vartheta(Y/j)-\vartheta(p/j)$ and $b_j=H/j$. Dimension-one upper and lower beta-sieve weights $\lambda^\pm$ of level $D_0$, with sieve parameter 5, sandwich the rough indicator after convolution with 1. Testing either against $a-b$ costs $o(H)$ by the summed errors above and $|\lambda_d^\pm|\le1$. It suffices to bound the width of the sandwich on $b$. Its convolution difference $g_j=((\lambda^+-\lambda^-)*1)(j)$ is nonnegative. At $\sigma=1+1/\log M$,
$$
\sum_{j\le M}g_j/j\le e\,\zeta(\sigma)\sum_d(\lambda_d^+-\lambda_d^-)d^{-\sigma}.
$$
The fundamental lemma bounds the final sum by $O(s^{-s/2}\prod_{\ell<y}(1-\ell^{-\sigma}))$. For the dimension bound use $\ell^{-\sigma}\le1/\ell$. The product is $O(1/\log y)$ by Mertens, since the change in its logarithm from the ordinary Mertens product is $O((\sigma-1)\sum_{\ell<y}\log\ell/\ell)=O(1)$. Finally $\zeta(\sigma)\ll\log M$ and $\log M/\log y\ll s$. This gives the asserted error with an absolute implied constant. [Fundamental lemma and pointwise sieve bounds, §2.1 and Theorem 2.2](https://kurlberg.github.io/eprints/2dscar.pdf#page=9)

Removing $j=1$ adds $1-P/N+o(1)$ to the normalized sum. Thus any growing cutoff with $\log y=o(\log p)$ gives
$$
H^{-1}\sum_{2\le j\le M,\ j\in\mathcal R_y}E_j=1-P/N+o(1).
$$
More strongly, for **every fixed tolerance $\varepsilon>0$** one can choose a fixed $\delta>0$ sufficiently small that at $y=p^\delta$ the limsup absolute difference from $1-P/N$ is at most $\varepsilon$. The order is to choose the tolerance, then the exponent, then let $p$ grow. Such cofactors have at most $(2/3+o(1))/\delta$ prime factors counted with multiplicity. No conclusion here forces their indices to be prime.

## Where the compensation must occur

For a marked prime $j$ with $1/6<t=\log_p j\le v$, set $c_j=w(t)/(1-t)$. Give all other integer cofactors $c_j=0$. Write
$$
L_m=\int_{1/6}^v\frac{w(t)}{t(1-t)}\,dt=0.9300701944\ldots,\qquad
R=\frac1H\sum_{j=2}^M(1-c_j/2)E_j .
$$
The reference sum $\sum c_j/j$ tends to $L_m$ by prime partial summation. Each marked hit $jr\in I$ has $\log r=\log(p/j)+O(H/p)$, so $H^{-1}\sum c_j E_j=W_m/N-L_m+o(1)$. Each marked integer has at most one smaller marked prime for such a semiprime; the floor rounding and the logarithm error cost $o(1)$ uniformly. Combining this with the unweighted cofactor formula gives
$$
R=1+\tfrac12(L_m-W_m/N)-P/N+o(1).
$$
Thus the signed upper target is equivalent, in the one-sided asymptotic sense, to the lower target $R\ge 1+(L_m-0.23)/2-2.5P/N-o(1)$. At an empty start the required level is **$1.3500350972\ldots$**. The unweighted sum supplies $1+o(1)$. All multipliers $1-c_j/2$ are nonnegative, while $E_j$ can have either sign. Equivalently the marked sum $\sum c_j E_j/H$ would need to be at most $-0.7000701944\ldots+o(1)$ there. This is the missing pointwise correlation. The second form of the same comparison is $W_m/N+3D/H\le0.23+3\gamma+o(1)$.

**Gate −1 with a common weight on actual primes.** The even rows cannot absorb the entire surplus because their aggregate is $o(H)$. A model can put it instead on semiprime indices $j=st$ with $s<t$ prime and $X^{0.17}<s<t\le X^{0.18}$ for $X<p\le2X$. Their reciprocal sum tends to $K=\tfrac12\log^2(0.18/0.17)>0$. On a relative-density-one set of these prime starts, their total observed $\vartheta$-mass $T_{\mathcal J}$ is at least $(K-o(1))H$. To see this apply the cell argument of B1_25 with bounded coefficient $1_{\mathcal J}(j)$. The composite indices satisfy $j\le X^{0.36}$, their reciprocal sum is bounded, and summing the errors from the almost-all short-interval prime theorem uses neither primality of $j$ nor independence between the different prime intervals. For this lower bound the complete cells suffice. At the same starts $P/N\to1$ and two ordinary marked semiprime slabs supply at least $(0.28787738-o(1))N$. [Cell estimates and slab constants](b1_25_candidate_positions.md)

Give primes in $I$ weight zero. Increase the weight of each prime $r$ counted by $T_{\mathcal J}$ from one to $1+P\log p/T_{\mathcal J}$ and give every other prime weight one. Use these bounded weights on a **single** set of prime locations in every occurrence of $\vartheta$. For each altered proper prime $r\gg X^{0.64}>H$ there is exactly one multiple $jr$ in $I$. Its index $j$ is a semiprime in $\mathcal J$. Thus every prime-indexed proper row and every terminal semiprime product has its original mass. The added log weight is exactly $P\log p$. Including row 1, its difference from the removed prime-log sum is $O(1)$. For $2\le k\le p^{1/6}$ none of the altered proper indices is divisible by $k$. Consequently the model retains the summed row estimates through level $D_0$, the donor-band cap and the rough-cofactor balance for every cutoff used above (all recipient indices are rough). Yet its weighted $P$ is zero and its normalized middle semiprime mass exceeds $0.2878$, violating the signed target. This model changes the prime weights and the rows indexed by those particular semiprimes. Full coefficient identities with unit prime weights are additional arithmetic data. Ordinary prime-free windows of Andrica width remain unrepresented.

## Gate 0 on the actual arithmetic

The density screen covered 664,414 prime starts from $[1000,10^7]$ plus the designated records $7,23,113,1327,31397,370261,492113,1357201,2010733$ after deduplication, and 61,938 starts in $[10000001,11000000]$. All 351 with $P/N<0.803$ belonged to the first population. The detailed primary sample consists of $[1000,10000]$ plus the nine records, deduplicated. The smaller holdout consists of $[10000001,10002000]$. In the gap-interior tests $h=p^+-p-1$ replaces $H$ in every count and reference, with exponent cutoffs frozen at $p$. The paper error estimates above assume the full width.

Each entry below counts failures of the stated comparison **with the asymptotic error omitted**. The donor column tests $\sum_{\mathcal D}E_j/h\le3\log(0.150/0.147)$. Its complement tests $\sum_{j\notin\mathcal D,\ 2\le j\le M}E_j/h\ge1-P\log p/h-3\log(0.150/0.147)$. The last two columns test the lower target for $R$ and the original signed upper target. All cofactor-test enclosures had width less than $4.48\cdot10^{-16}$. [Cofactor verifier](b1_26_cofactor_gate.py)

| Population | Evaluated | Nonempty donor index set | Donor upper | Complement lower | $R$ lower | Original signed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Full width, low-density filter | 351 | 29 | 1 | 351 | 6 | 0 |
| Full width, primary sample | 1,069 | 35 | 1 | 1,069 | 6 | 0 |
| Full width, smaller holdout | 121 | 121 | 0 | 121 | 0 | 0 |
| Primary gap interiors, widths 1–147 | 1,069 | 35 | 8 | 980 | 1,010 | 575 |
| Holdout gap interiors, widths 1–83 | 121 | 121 | 11 | 75 | 94 | 72 |

At $p=1759$ the donor excess was $0.123582970H$ rounded, above the limiting cap of $0.060608122H$. The six full-width failures for $R$ occurred at $7,23,113,1321,1327,2477$. Finite centering matters. On the low starts, $\sum E_j/H+P/N-1$ ranged from $-0.963204$ to $-0.078961$ rounded outwards. The separate marked-row error $\sum c_jE_j/H-W_m/N+L_m$ ranged from $0.057212$ to $0.441869$. These measured errors explain why the two finite signed comparisons differ. Every full window tested here contained actual primes.

To test the concentration estimate, take $U=\lfloor\log p/4\rfloor$ and remove indices divisible by primes $\le U$ (equivalently $y=U+1$). The finite tolerance below is a diagnostic choice. It tests the size of the normalized error against $0.10$. For the rough class the error is its excess divided by $H$ minus $1-P/N$; for the even and removed classes it is just their excess divided by $H$. The arithmetic enclosures have width below $10^{-14}$. [Rough-cofactor verifier](b1_26_rough_cofactor_gate.py)

| Population | $U<2$ | Even error above $0.10$ in absolute value | Removed-class error above $0.10$ | Rough-class error above $0.10$ |
| --- | ---: | ---: | ---: | ---: |
| 351 low-density starts | 51 | 198 | 196 | 215 |
| Nine records | 4 | 5 | 2 | 5 |
| 121 smaller holdout starts | 0 | 0 | 0 | 0 |

The divisor check independently tests $W_m/N+3D/H-3\gamma\le0.23$ with the same cubic cutoff. There were zero failures on the 351 low full windows, the 1,069 primary full windows, the 121 smaller holdout full windows, and the additional prime start $1{,}300{,}000{,}003$. Failures numbered 398 and 60 on the two gap-interior samples. On the low starts the centered ordinary **multiple-count** discrepancy $\sum_{\ell\in\mathcal D}(A_\ell-H/\ell)/N$ ranged from $-0.014903$ to $0.001344$ rounded outwards. This is a separate statistic from the prime-partner excess above. The $D$-statistic enclosures had width below $3.79\cdot10^{-17}$ in the ordinary samples and below $0.003354$ at the additional start, where the prime reciprocal sum used a segmented enclosure. The latter signed result was between $-2.058184$ and $-2.054830$. [Divisor and prime-power verifier](b1_26_divisor_gate.py)

The improved Richert score and the lower threshold $0.24338$ were checked on all 351 low starts, all nine records, the 121 smaller holdout starts, and the two additional prime starts $1{,}300{,}000{,}003$ and $9{,}000{,}000{,}001$. All passed the threshold. On the 351 low windows every one of the 1,766 positive scores on integers with three or more prime factors was covered by the prescribed square-divisor error. At $9{,}000{,}000{,}001$ the full window had 33 genuine sites earning the pair credit, including $29\cdot31\cdot10{,}011{,}163=p+35{,}536$. The normalized count enclosures had width below $10^{-17}$. [Richert certificate and verifier](b1_26_richert_gate.py)

That last window also gives a finite realization of the common-prime model. Freezing its exponents at $p$, there are eight recipient primes with cofactor indices $53\cdot59$, $53\cdot61$ or $59\cdot61$. Each recipient divides just one integer of the window. With the original 8,287 terminal primes assigned zero weight, increasing the weight on those eight prime labels to between 1,607 and 1,608 moves exactly $P\log p$ into the proper rows. The ordinary marked semiprime mass exceeds $0.9N$ and is preserved. This example demonstrates the difference between overlap consistency and unit weights. [Finite reweighting check](b1_26_richert_gate.py)

## Next estimate and stopping rule

For a growing subpower cutoff $y$, all marked prime indices exceed $y$ eventually. The omitted nonrough rows have total excess $o(H)$ by the concentration estimate. Thus the exact next analytic target can be written using only proper rough indices:
$$
\limsup_{p\to\infty,\ P/N<0.803}\ \frac1H
\sum_{\substack{2\le j\le M\\ j\in\mathcal R_y}}(3+c_j)E_j
\ \le\ 3.23-L_m=2.2999298055\ldots .
$$
Test the contribution from $j=st$ with $s,t$ prime at the same start as the marked prime-index rows. Any proposed estimate needs the signed contribution of the remaining rough indices in the same budget. The common-prime model identifies specific rows which can absorb the missing mass. Another estimate depending only on the balances for $k\le D_0$ would also hold in that model. A successful direct argument needs an arithmetic input that detects the changed log weights. If that input remains unavailable, the separate exception-count milestone in the strategy still offers a way to quantify possible failures.

From the repository root the four checks run with the Python standard library:

~~~sh
python3 -Bu research/scratch/b1_26_richert_gate.py
python3 -Bu research/scratch/b1_26_divisor_gate.py
python3 -Bu research/scratch/b1_26_cofactor_gate.py
python3 -Bu research/scratch/b1_26_rough_cofactor_gate.py
~~~
