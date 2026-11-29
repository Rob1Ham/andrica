# B1_24. Semiprimes required in a prime-deficient Andrica window

For a prime $p$, let $I=(p,p+H]$, $H=1+\lfloor2\sqrt p\rfloor$, $Y=p+H$, and let $P$ count the primes in $I$. Use $N=H/\log p$ as the count scale. Write $a=117/274$, $b=8307/54800$, $d=117/800$, $\lambda=0.645$ and $v=0.499999$. Each semiprime $qr\in I$ with smaller factor $q$, $p^{1/6}<q\le p^v$, contributes $w(t)=\min(1,(t-b)/(a-b))$ at $t=\log_p q$ to $W_m$.

**Unconditional paper results.** The liminf of $(P+W_m)/N$ exceeds **0.2417** and its limsup is below **3.438**. In particular a sufficiently large empty window needs more than $0.2417N$ distinct semiprimes in this band, since each weight is at most one. The previous paper bound was $0.0044N$. A target of $(W_m-3P)/N\le0.23$ holds eventually whenever $P/N\ge0.803$. At a threshold of $0.24$ the covered range extends to $P/N\ge0.800$. A single arbitrarily prime-deficient window remains possible. The estimates have no effective starting height or Lean formalization. [Previous derivation and kernel-checked starting point](b1_23_richert_semiprime.md) · [Constant certificates](b1_24_sieve_bounds.py)

## Pool the marked primes before sieving the cofactor

Let $R_d$ count integers in $I$ with no prime factor below $z=\lfloor p^d\rfloor$. The canonical product sieve gives asymptotic normalized bounds
$$
\frac{39}{40}\frac{e^{-\gamma}}d\ \le\ \liminf R_d/N
\ \le\ \limsup R_d/N\ \le\ \frac{41}{40}\frac{e^{-\gamma}}d .
$$
For completeness, take the fixed large-prime level $p^{0.585}$ and the small-prime level $p^{0.0005}$ from the canonical assembly. Divide each of the two sieve main terms by its own prime product; denote the upper and lower factors by $U_s,L_s,U_h,L_h$. The lower split is $U_sL_h-(U_s-L_s)U_h$ and the upper split is $U_sU_h$. At each fixed barrier tolerance choose a sufficiently small mesh $\eta$ and an exponent $c_z$ for the small-prime cutoff satisfying all assembly hypotheses. As $p\to\infty$ the small and large sieve arguments tend to $0.0005/c_z$ and $4/(1+\eta)$ for the box barrier. Sending the fixed mesh to zero brings the large-prime argument to four. The elementary upper and lower small-prime factors sandwich one and tend to it as the tolerance and $c_z$ go to zero. The large factors have the lower and upper barriers $\Phi^-(4)=39/40$ and $\Phi^+(4)=41/40$ in this limit. The discarded discrepancy costs at most $3H/\log^2p$ in the lower split. The two prime products multiply to $V(z)$, with $V(z)\log p\to e^{-\gamma}/d$. Take the large-start limit before sending the fixed tolerances to zero. [Product assembly](../../Andrica/UnconditionalP2AndricaWindow.lean) · [Sieve barriers](../../Andrica/LinearSieveBarriers.lean) · [Discrepancy](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean)

For $d\le t\le a$, the available cofactor-divisor level exponent is

| Smaller-prime exponent $t$ | Level ceiling $A(t)$ | Distinguished variable |
| --- | --- | --- |
| $[d,1/4]$ | $(1-t)/2$ | prime $q$ |
| $[1/4,3/10]$ | $3/4-3t/2$ | prime $q$ |
| $[3/10,3/8]$ | $1/2-2t/3$ | cofactor divisor $e$ |
| $[3/8,a]$ | $1-2t$ | cofactor divisor $e$ |

Here is the discrepancy argument for this application. In a fixed exponent slab pool the nonnegative sequence $\sum_q c(q)1_I(qn)$ with $0\le c(q)\le1$. Its size is $H\sum_q c(q)/q$ and its divisor density is one. For each squarefree divisor $e$, form the multiple-count error after summation over all $q$. Choosing the bounded coefficient on $e$ to be its sign controls the sum of absolute errors in $e$. On dyadic ranges $q\asymp p^t,e\asymp p^u$, put $\beta=t+u$ and let $s$ be the exponent of the distinguished variable. For $\beta\ge1/2$ the conditions are $2\beta-1<s<3/2-2\beta$ and $\beta<3/4$. Below $1/2$ with a fixed margin, the floor errors cost $O(p^\beta)$. To check the boundary, approximate each endpoint sawtooth by Vaaler's polynomial with height $L\asymp p^\eta\max(1,p^\beta/H)$. Robert–Sargos Theorem 1, with phase $hx/(qe)$ and distinguished exponent $-1$, permits the required separated coefficients. For $h\asymp k\le L$, after division by $p^\beta$ its four contributions at top frequency have exponents $(2\beta-1-s)/4,(2\beta-3/2+s)/4,\beta-1/2-s/2,\beta-3/4$, up to $O(\eta+\epsilon)$. For the main Fourier terms integrate between the two endpoints in $x$. The derivative removes $1/h$ and supplies $O(H/p^\beta)$. The Fejér error uses $O(1/L)$ per frequency and $O(p^\beta/L)$ for its constant. This yields $O(p^{1/2-\delta})$ after summing dyadic blocks on closed interior ranges. Near $\beta=1/2$ the strict dyadic estimate persists on both sides. Solving for $u$ with $s=t$ or $s=u$ gives the table. Choose a level a fixed power below the minimum on each slab, take $p\to\infty$, then shrink the slabs and the level loss. [Robert–Sargos, Theorem 1, equation (1.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf)

Let $W$ include all semiprimes, with weight clipped to $[0,1]$. In the Richert lower estimate one subtracts the marked-divisor sum $S$ from $R_d$ with coefficient $1/\lambda$. A prime divisor $q$ at exponent $t\in[d,a]$ has charge $1-t/a$. Its cofactor must be $z$-rough. Distinct prime divisors are marked separately. Square-divisor errors in passing from the signed weight to $P+W$ cost $O(H/z+p^a)=o(N)$. Replacing a floored endpoint changes at most one prime's charge at cost $O(H/p^d+1)$. Thus $P+W\ge R_d-S/\lambda-o(N)$. In a fixed slab use the upper linear sieve on the pooled cofactors. One may lower the sifting cutoff to the smaller of $z$ and the square root of the chosen level. The resulting sieve argument is between two and three in the limit since $\max A(t)<3d$. In this range the upper sieve and Mertens give a coefficient $2/A(t)$ per reciprocal prime. Prime partial summation then gives
$$
\limsup S/N\le \int_d^a\frac{2(1-t/a)}{tA(t)}\,dt<2.25037148 .
$$
The four pieces contribute approximately $1.449130,0.384473,0.340935,0.075834$. This calculation uses the same starting count and the same Richert weight throughout. [Pointwise Richert criterion](../../Andrica/RichertWeightedSieveIdentity.lean) · [Matomäki–Zuniga Alterman, Lemma 2.5 and equations (2.4)–(2.5)](https://arxiv.org/html/2405.19063v3#S2.SS3)

For $b<t\le1/6$, a marked semiprime has a prime cofactor. The same upper sieve at half the level exponent gives a cost $\int_b^{1/6}4w(t)\,dt/[t(1-t)]<0.01218945$. For $v<t$, the two-coordinate upper sieve gives a further $0.000128$. Subtract both once. The one-sided arithmetic certificate gives
$$
\liminf (P+W_m)/N\ \ge\ 3.74296961-2.25037148/0.645-0.01218945-0.000128>0.2417 .
$$
[Upper endpoint proof](b1_23_richert_semiprime.md) · [Rational certificates](b1_24_sieve_bounds.py)

## How many distinct prime factors must occur?

There is room to discard more of both ends. Restrict $W_m$ to $p^{1/5}<q\le p^{999/2000}$ and call the resulting weight $W_*$. The additional low-end charge is $4\int_{1/6}^{1/5}w(t)\,dt/[t(1-t)]<0.101608$. Reapply the two-coordinate upper sieve at $999/2000$ to the **whole** upper endpoint. Its new charge is $128(1/2-999/2000)=0.064$ in place of $0.000128$. The lattice remainder for sieve radius $p^\rho$ is $p^{o(1)}(p^{1/3+4\rho/3}+p^{2\rho}(1+p^{1/2000}))=o(N)$ for every $\rho<1/8$, exactly as in B1_23. Together these estimates give $P+W_*>0.0762N$ eventually. [Arithmetic certificate](b1_24_sieve_bounds.py) · [Lattice estimate](b1_23_richert_semiprime.md)

In a sufficiently large empty window, the narrower band therefore supplies more than $0.0762N$ distinct larger prime factors $r$. Indeed $r>p^{1-999/2000}$ eventually exceeds $H$, so $r$ divides at most one integer of the window. It also supplies more than $0.0114p^{1/5}$ distinct smaller primes. For fixed $q$ the Brun–Titchmarsh upper count is $2(H/q)/\log(H/q)\le(20/3+o(1))N/p^{1/5}$, since $H/q$ grows uniformly and $x/\log x$ is increasing there. Divide the required count by this maximum. [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

This gives a specific alternative way to search for cancellation. For each large prime $r$ in this narrower band there is a single candidate $q_0=\lfloor p/r\rfloor+1$. It contributes precisely when $q_0$ is prime, lies in the stated band and $q_0r-p\le H$. The last condition retains the actual locations of the products. In the Vaughan approach the narrower band also permits the common cutoff $U=p^{1/5000}$ (rounded down), since $999/2000+2/5000<1/2$ suffices for the Type I floor errors. The sign of the remaining joint Type II sum is unresolved. [Vaughan reduction](b1_23_richert_semiprime.md)

## An upper bound in prime-deficient windows

Every prime and middle semiprime is counted by $R_d$. To bound the slack in that count, partition some of its other integers by their unique least prime $q$. For $d<t<1/5$ the cofactor has no prime factor strictly below $q$, allowing repeated $q$. In an exponent slab sieve the pooled cofactors from below using the upper endpoint of the slab as the roughness cutoff. All surviving cofactors meet the required least-prime condition. The level $A(t)=(1-t)/2$ and the lower linear sieve on $2<s=A(t)/t<3$ give density
$$
h(t)=\frac{4}{t(1-t)}\log\frac{1-3t}{2t}.
$$
One can stop an arbitrarily small fixed distance short of $1/5$ before taking limits. For $t\le1/6$ each such integer is absent from $P+W_m$. Above $1/6$ it leaves slack at least $1-w(t)$. The resulting lower credit is $\int_d^{1/6}h(t)\,dt+\int_{1/6}^{1/5}(1-w(t))h(t)\,dt>0.49722558$. The integrands are nonnegative and decreasing. The certificate uses 1,024 lower rectangles on each interval. Subtracting from the upper rough coefficient gives $\limsup (P+W_m)/N<3.437889$. In particular the $0.23$ signed comparison follows for $P/N\ge0.803$, and the $0.24$ comparison for $P/N\ge0.800$, eventually. If the $0.23$ bound held at all remaining starts, the lower bound above would force $\liminf P/N\ge(0.2417-0.23)/4$.

## The remaining fluctuation can be measured using only composites

Take $U=\min(\lfloor\log p\rfloor,\lfloor p^{1/6}\rfloor)$, let $R(n)$ indicate that all prime divisors of $n$ exceed $U$, and put $\sigma(n)=\sum_{q\mid n,\ p^{1/6}<q\le p^v}w(\log_p q)$ over distinct prime divisors. Let $\Omega$ count prime factors with multiplicity. Define
$$
F(n)=R(n)\left(3\,1_{\Omega(n)=2}+(3-\sigma(n))1_{\Omega(n)\ge3}\right).
$$
Every prime in $I$ survives $R$. On a semiprime in $I$, at most one factor lies in the marked band because $p^{2v}<p$. Each marked semiprime survives $R$. Separating primes, semiprimes and the other composites gives the **exact identity**
$$
\sum_{n\in I}F(n)-\sum_{n\in I}R(n)(3-\sigma(n))=W_m-3P .
$$
Each rough composite has $1\le F(n)\le3$ eventually. Indeed, two marked primes contribute at most two, and for $k\ge3$ marks the sum is at most $(\log_p Y-kb)/(a-b)<2$ eventually because $2a+b>1$. Put $V_U=\prod_{\ell\le U,\ \ell\ \mathrm{prime}}(1-1/\ell)$. Exact inclusion–exclusion over the prime divisors of this primorial gives the reference
$$
B_p=HV_U\left(3-\sum_{p^{1/6}<q\le p^v,\ q\ \mathrm{prime}}\frac{w(\log_p q)}q\right).
$$
The empirical background differs from $B_p$ by $O((3+p^v)2^{\pi(U)})=o(N)$ uniformly. Each floor error is at most one and every marked prime is coprime to the primorial. Consequently the normalized excess $(\sum_I F-B_p)/N$ differs from $(W_m-3P)/N$ by $o(1)$. **The missing estimate is a limsup at most $0.23$ for this excess on $P/N<0.803$.** It is sufficient with slack for the prime conclusion. This reformulation retains both ends of the short interval and has an explicit reference independent of the observed prime count. The reference itself has order $H/\log\log p$ by Mertens and prime partial summation. Estimating the sum and its reference separately on that scale loses the entire $N$-sized allowance.

## What divisor averages can distinguish

Here is a Gate −1 obstruction for the hypotheses consisting of nonnegative weights, the unit-density divisor main terms with arbitrary fixed logarithmic savings at each fixed level below one, and the two numerical sieve bounds above. Put $\nu(n)=(2H/Y)(1+\lambda_{\rm L}(n))1_{Y/2<n\le Y}$ with $\lambda_{\rm L}(n)=(-1)^{\Omega(n)}$. Its mass is $H+o(N)$ and each site has weight at most one eventually. Its prime mass is zero and its middle semiprime mass is $(1.86014038\ldots+o(1))N$ by the macroscopic prime number theorem calculation in B1_23. This mass is consistent with both new sieve bounds and violates the $0.23$ comparison. The low and high endpoint means are the doubled macroscopic semiprime integrals. The former equals half the new upper debit and the latter is below $0.000009$. [Macroscopic factor calculation](b1_23_richert_semiprime.md)

For $m\le p^\theta$ with fixed $\theta<1$, the mass on its multiples is $H/m+O_A(H/(m\log^A p)+H/Y)$ for every fixed $A$. This follows by complete multiplicativity and the unconditional bound for the summatory Liouville function on the two macroscopic endpoints divided by $m$. Sum over squarefree divisors, or over pairs $qe$ used in the pooled sieve, to get every fixed logarithmic saving by increasing $A$. The harmonic sum over pairs costs at most a power of $\log p$, and the floor terms cost at most $Hp^{\theta+o(1)}/Y$. The model also has the same rough marked background up to $o(N)$. Truncate inclusion–exclusion at adjacent even and odd orders near $10\log\log p$. The divisor products are $p^{o(1)}$ and the main-term truncation error divided by $H$ is bounded by $(\sum_{\ell\le U}1/\ell)^k/k!=o(1/\log^2p)$ there. The sum of the logarithmic divisor errors costs at most a power of $\log p$, also after marking $q$. This model spreads its mass over $(Y/2,Y]$. It supplies neither unit counting measure in the Andrica window nor the short-interval power-saving phase estimate. It rules out deducing the signed bound solely from the listed log-saving hypotheses. [Humphries, Theorem 2.1 at $\alpha=0$](https://discovery.ucl.ac.uk/id/eprint/1569441/1/Humphries_the_distribution_of_weighted_sums_of_the_liouville.pdf)

## Gate 0. How many tested windows were actually prime-deficient?

The primary scan contains every prime in $[1000,10^7]$ and the nine designated starts $7,23,113,1327,31397,370261,492113,1357201,2010733$, deduplicated. The holdout contains every prime in $[10000001,11000000]$. The verifier evaluates the inequalities at every start, then applies the indicated density filter. Middle weights and signed comparisons use integer bounds from $10^{-18}$ log enclosures. All signs were decided.

| Predicate or filter | Primary, 664,414 starts | Holdout, 61,938 starts |
| --- | ---: | ---: |
| $(P+W_m)/N\le0.24$ | 0 | 0 |
| $W_m/N>0.23$ | 664,414 | 61,938 |
| $(W_m-P)/N>0.23$ | 145 | 0 |
| $(W_m-2P)/N>0.23$ | 0 | 0 |
| $(W_m-3P)/N>0.23$ | 0 | 0 |
| $P/N<0.803$ | 351 | 0 |
| $P/N<0.803$ and $(W_m-P)/N>0.23$ | 129 | 0 |
| $P/N<0.7$ | 23 | 0 |
| $P/N<0.5$ | 3 | 0 |
| $P/N<0.4$ | 0 | 0 |

The smallest density was $0.429762529$ at $p=113$. On the holdout the minimum was $0.898990493$ at $p=10341703$. At $p=1327$ the five genuine primes give $(W_m-3P)/N=-0.451307796$. As a separate model, preserve every semiprime and delete two of those primes. The signed value becomes $0.139706673$ and still passes $0.23$. Deleting three gives $0.435213907$ and fails. The deletions change the counting measure. No tested full window had $P=0$. [Deficit scan and factor checks](b1_24_deficit_gate.py)

The direct test of $F$ factors every integer in the window and compares $(\sum_I F-B_p)/N$ against $0.23$. It also checks the empirical identity by matching the integer coefficients of each marked prime divisor at every start. In $[1000,10000]$ together with the nine records, 0 of 1,069 starts failed, with maximum $-0.670642365$ at $1327$. In $[10000001,10002000]$, 0 of 121 failed, with maximum $-2.050747878$ at $10001837$. On the narrower band both samples also had zero failures of $W_*/N>0.0762$ and $(W_*-3P)/N\le0.07$. The direct counts covered 158,258 and 765,362 window entries respectively, including repeated entries across windows. All enclosures for the two comparison statistics had width below $5\cdot 10^{-18}$. The normalized difference between observed and explicit background ranged from $-0.490294968$ to $0.270987438$ in the primary sample. This difference matters at finite heights even though it tends uniformly to zero. [Direct composite-weight verifier](b1_24_rough_gate.py)

For a width sensitivity check, repeat the same direct test at $\lfloor H/2\rfloor$, $\lfloor H/4\rfloor$ and $p^+-p-1$ with the cutoffs frozen at $p$, and use the actual length in the normalization and reference. In the primary sample there were 3 genuinely empty half-windows and 11 empty quarter-windows. The explicit composite comparison failed at 1 and 4 of those, respectively. The signed comparison failed at 2 and 9. The holdout had no empty half- or quarter-windows. For the genuinely prime-free full gap interiors, the explicit comparison failed at 48 of 1,069 primary starts (widths 1–147) and 23 of 121 holdout starts (widths 1–83). The signed failures were 575 and 72. These are failures for the altered width. All full Andrica windows in the tests contained primes. [Width checks](b1_24_rough_gate.py)

**Next estimate.** At a prime start with $P/N<0.803$, retain the short-window condition $p<n\le p+H$ in $\sum F$ and its signed difference from the reference $B_p$. A limsup of at most $0.23$ in that regime suffices. A uniform bound obtained this way would still need a starting height that connects to a verified finite prefix. The previous finite and asymptotic results give no such height.

All three verifiers use the Python standard library. From the repository root run

~~~sh
python3 -B research/scratch/b1_24_sieve_bounds.py
python3 -Bu research/scratch/b1_24_deficit_gate.py
python3 -B research/scratch/b1_24_rough_gate.py
~~~
