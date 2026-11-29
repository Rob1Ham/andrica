# B1_23. How many semiprimes would a prime-free Andrica window need?

**Every sufficiently large prime-free Andrica window would need more than $0.0044H/\log p$ distinct semiprimes $qr$ with $p^{1/6}<q\le p^{0.499999}$ and $q\le r$.** Their total positive Richert weight would also have to exceed this bound. The restriction removes prime squares and both ends of the original factor range. These are unconditional deductions on paper from the existing proof and the sieve estimates below. The kernel-checked A2_05 statement counts the full support for each coefficient below $e^{-\gamma}/4000$. A uniform upper bound on the middle semiprimes under the prime-free hypothesis remains open. [Canonical support and count](../../Andrica/UnconditionalP2AndricaWindow.lean)

## The weighted lower bound

Let $I=(p,Y]$, $H=1+\lfloor2\sqrt p\rfloor$, $Y=p+H$, and $P=\pi(Y)-\pi(p)$. Write $d=117/800$, $a=117/274$, $\Lambda_0=645/1000$ and $b=a(1-\Lambda_0)=8307/54800$. For each semiprime $m=qr\in I$ take its smaller prime factor once, including $q=r$. With $t=\log q/\log p$, put
$$
w(t)=\max(0,\min(1,(t-b)/(a-b))),\qquad W=\sum_{qr\in I,\ q\le r} w(t).
$$
Here and below the two factors in this sum must be prime. Since $r\ge\sqrt m>p^a$, only $q$ can incur a Richert penalty. A prime in $I$ contributes one. After discarding square divisors from the penalized prime range, every rough integer of positive weight has at most two prime factors. Each discarded integer costs at most one. Thus the original **signed** rough Richert sum is at most $P+W+2H/z+\lfloor y\rfloor$, where $z=\lfloor p^d\rfloor$ and $y=p^a$. This upper inequality keeps the weight of each surviving integer. [Pointwise Richert criterion and square-divisor bound](../../Andrica/RichertWeightedSieveIdentity.lean)

The assembly gives more than its final relaxed coefficient. Let
$$
J=1.37\log(400/137)-0.37\log(300/37),\qquad V(z)=\prod_{\ell<z,\ \ell\ {\rm prime}}(1-1/\ell).
$$
In the proof of `p2_net_main_term_lower`, `h_low` gives the lower coefficient $(M/4)(\log 3-.015)$ in units of $V(z)$. Before the relaxation in `h_S_ub`, the shell upper coefficient in those units is at most $(M/4)1.0006(J+.0008)+.0004$. This follows by summing `h_shell_le`, using `h_riem` for the integral, and `h_inv2` for the reciprocal-prime sum. Multiply the shell coefficient by $1/\Lambda_0$. The bracket multiplying $M/4$ in the difference is positive. Now $M\ge3.58$, $V(z)\log p\to e^{-\gamma}/d$, and the combined discrepancy $5H/\log^2p$ and square-divisor loss $2H/z+\lfloor y\rfloor$ are $o(H/\log p)$. Consequently
$$
\liminf_{p\to\infty}\frac{(P+W)\log p}{H}
\ \ge\ \frac{e^{-\gamma}}d\left[
\frac{3.58}{4}\left(\log3-.015-\frac{1.0006}{\Lambda_0}(J+.0008)\right)
-\frac{.0004}{\Lambda_0}\right]>0.019676.
$$
The last decimal uses $\gamma<H_{20000}-\log 20000$, an odd Taylor lower sum for its exponential, and rational log enclosures. [Assembly inequalities](../../Andrica/UnconditionalP2AndricaWindow.lean) · [Barrier constant](../../Andrica/LinearSieveBarriers.lean) · [Mertens limit](../../Andrica/MertensProductAsymptotics.lean) · [Arithmetic certificate](b1_23_richert_bounds.py)

## Two factor ranges with uniform upper bounds

For $b<t\le1/6$, fix $q$ and count prime cofactors in an interval of length $H/q$. Brun–Titchmarsh gives at most $2(H/q)/\log(H/q)$. As $\log(H/q)=(1/2-t)\log p+O(1)$ uniformly here, prime partial summation gives the following normalized limsup for the entire small-factor contribution:
$$
2\int_b^{1/6}\frac{w(t)}{t(1/2-t)}\,dt<0.01510030.
$$
One may first fix exponent bins, apply this estimate on each bin, and then refine them. The vanishing of $w$ at $b$ is important to the debit. [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For $v=499999/1000000<t$ and $q\le\sqrt Y$, $w=1$. The two-coordinate upper sieve gives normalized limsup at most $128(1/2-v)=0.000128$. Here are the details needed to apply it at this endpoint. Split $p^v<q\le\sqrt Y$ into dyadic slices $Q<q\le U\le2Q$ and allow both orders of the factors in the upper count with $q$ restricted to the slice. For divisibilities $e\mid q,f\mid r$, the lattice area is $H\log(U/Q)/(ef)$. Its error is
$$
O\!\left((p/(ef))^{1/3}+1+H/(fQ)+HQ/(ep)\right).
$$
Indeed, in scaled coordinates $T=p/(ef), h=H/(ef), u=Q/e$, sum the floor difference on the shorter side of the hyperbola. A dyadic sawtooth sum at height $T$ and length $N\ll\sqrt T$ costs $O(T^{1/3})$, by the trivial bound if $N<T^{1/3}$, otherwise by the second-derivative estimate and Erdős–Turán with truncation $N/T^{1/3}$. The same holds at $T+h$. Summing on the reciprocal side when $u>\sqrt T$ adds $O(1+h/u)$ boundary-strip discrepancies and $O(hu/T)$ from the total variation of the slice width. This gives the displayed uniform error.

Use a Selberg square on both coordinates, with divisor pairs of product at most $R=p^\rho$, $\rho<1/8$. Both prime coordinates exceed $R$. The inverse main coefficient is $G(R)=\sum_{ij\le R}\mu^2(i)\mu^2(j)/(\phi(i)\phi(j))\ge\sum_{mn\le R}1/(mn)\ge\tfrac12\log^2R+O(\log R)$, by grouping reciprocals according to the two radicals. For the diagonalization, index the weights by coordinatewise squarefree pairs $D$ of norm $|D|\le R$, with totient and Möbius function taken coordinatewise. Expanding the gcd in $1/|[D,E]|$ gives the main quadratic form $\sum_I\phi(I)y_I^2$ with $y_I=\sum_{I\mid D}\lambda_D/|D|$ and $\sum_I\mu(I)y_I=1$. Choose $y_I=\mu(I)/(G(R)\phi(I))$. Inverting gives $|\lambda_D|=(|D|/\phi(D))G_D(R/|D|)/G(R)\le1$, where $G_D$ omits labels dividing $D$. Adjoining each subset of the labels of $D$ to each term of $G_D$ gives distinct terms in $G(R)$ and proves the inequality. The coordinate labels allow the same prime to divide both coordinates. After expansion $ef\le R^2$ and the lcm multiplicity is divisor-bounded. The total error, including logarithmically many slices, is at most $p^{o(1)}(p^{1/3}R^{4/3}+R^2(1+p^{1/2-v}))=o(H/\log p)$. The areas add to $H\log(\sqrt Y/p^v)$ before the sieve coefficient. Let $p\to\infty$, then $\rho\uparrow1/8$. [Graham–Kolesnik, second derivative estimate](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

Write $W_m$ for $W$ restricted to $1/6<t\le v$. Subtraction gives a certified lower bound above **0.004447** for the liminf of $(P+W_m)\log p/H$. In particular $P+W_m>0.0044H/\log p$ eventually. This holds for ordinary prime starts before imposing $P=0$. Each summand is at most one.

## Why an upper bound has to use the prime deficit

There is an obstruction at arbitrarily large heights even in **genuine prime-free intervals** of a different length. Let $p^+$ be the next prime, and replace $H$ by $g-1=p^+-p-1$. The interiors $p<m<p^+$ partition the composites. Over primes $X<p\le2X$, the sum of unweighted eligible semiprime counts in these interiors, divided by $\sum_p(g-1)/\log p$, tends to
$$
K=\int_b^{1/2}\frac{dt}{t(1-t)}=\log(46493/8307)=1.72220323077\ldots.
$$
The denominator is asymptotic to $X/\log X$ by telescoping and the PNT. For the numerator, freeze the smaller-factor threshold between $X^b$ and $(2X)^b$. On any fixed macroscopic subinterval, sum the PNT for the cofactor, then apply prime partial summation in $q$. Changing the cutoff by a constant factor costs $o(X/\log X)$, as does the band $q\asymp\sqrt X$ of bounded multiplicative width. The two end gaps have length $o(X)$ by the PNT. Enclosing them in fixed macroscopic boundary strips and then shrinking the strips makes their semiprime contribution $o(X/\log X)$. The same calculation with the frozen ramp gives mean $0.9331215562\ldots$ for $W$, and $0.9300701944\ldots$ for $W_m$. Replacing $p$ by $X$ in a log exponent changes it by $O(1/\log X)$ in the shell, and the endpoint bins have vanishing width. The means weight the gaps by their lengths. None requires an empty interval of Andrica width.

The same three coefficients are the means over **full windows at prime starts** when divided by $\sum_{X<p\le2X}H(p)/\log p$. To see the prime-start restriction, reverse the incidence. An integer $m$ is in the full window exactly when $(\sqrt m-1)^2\le p<m$. This backward interval has length $2\sqrt m+O(1)$. Apart from $O(X^{1-\delta})$ integers $m$ for some $\delta>0$ at each fixed PNT tolerance, it contains $(1+O(\text{tolerance})+o(1))2\sqrt m/\log m$ prime starts. Apply the exceptional PNT at exponent $1/2$ to two adjoining intervals $ (s,s+\sqrt s]$, using the inverse of $s\mapsto s+\sqrt s$ twice. Their union has the indicated endpoints up to $O(1)$. Both inverse maps have derivative $1+O(X^{-1/2})$. A failed estimate at an integer entails a failed estimate with a slightly smaller tolerance on a fixed small neighborhood, since an endpoint shift by $O(1)$ costs $O(\log X)$ in Mangoldt mass. Prime powers contribute $O(\log^2 X)$ per interval. Exceptional $m$ cost at most $O(X^{3/2-\delta})$ incidences in total. The $O(\sqrt X)$ integers near the shell endpoints cost $O(X)$. On the others apply the macroscopic semiprime PNT above by partial summation with weight $2\sqrt m/\log m$, and send the tolerance to zero. In particular a uniform absolute cap of $0.0044H/\log p$ on $W_m$ fails arbitrarily far out at ordinary prime starts. [Gafni–Tao, exceptional PNT at fixed exponent](https://arxiv.org/html/2505.24017v1)

## A signed estimate and the part that can be proved

Test $ (W_m-kP)\log p/H\le0.002$. For any fixed $k\ge0$, this bound at a start in the eventual range would give $P>0.0024H/((k+1)\log p)$. Requiring it at *every* large start is stronger than the desired existence of one prime. For $P=0$ the comparison directly conflicts with the proved paper lower bound.

For $k=4$, the comparison holds eventually at every start with $P\ge0.9H/\log p$. In fact $P+W\le(4.478+o(1))H/\log p$ uniformly. Sieve the whole interval at $z=p^b$ with radius $R=p^{1/4}/\log^2p$; primes and eligible semiprimes survive. The Selberg upper bound is $H/G_z(R)+O(R^2)$ since each divisibility floor error is at most one and the square weights have modulus at most one. Grouping by radicals bounds $G_z(R)$ below by the reciprocal sum over $n\le R$ with all prime factors at most $z$. Since $R<z^2$, remove at most one large prime per $n$. Subtracting $\sum_{z<q\le R}(\log(R/q)+O(1))/q$ from $\log R+O(1)$ gives $G_z(R)\ge(1/2-b-\tfrac14\log(1/(4b))+o(1))\log p$. Its inverse coefficient is below 4.478. Thus $W_m-4P<0$ throughout the stated range. By the exceptional PNT, the remaining low-prime starts occupy at most $O(X^{1-\delta})$ integer starts in a dyadic shell for some $\delta>0$, using the two-interval argument forward. A single empty interval can lie in that set. [Canonical Selberg bound](../../Andrica/CoprimeSelbergUpperBound.lean) · [Gafni–Tao](https://arxiv.org/html/2505.24017v1)

The canonical product sieve also covers the observed $k=3$ comparison whenever $P\ge0.984H/\log p$ eventually. All counted integers avoid primes below $z=\lfloor p^d\rfloor$, since $b>d$. Apply the upper half of `product_sieve_split_bounds`, the upper–upper factorization and the third bound of `eventually_product_sieve_discrepancy_level_point585`. After division by $H$, the upper estimate is the product of the two upper main terms plus $1/\log^2p$. At fixed barrier tolerance $\epsilon$, choose the mesh $\eta>0$ and the small cutoff exponent $c_z>0$ sufficiently small, respecting the barrier's $\eta_0$ and $S_0 c_z<0.585$. For $p\to\infty$ the two barrier arguments tend to $0.0005/c_z$ and $4/(1+\eta)$. The small and large prime products multiply to $V(z)$. Taking arbitrarily small fixed $\epsilon,\eta,c_z$ gives a limsup for $(P+W)\log p/H$ of at most $(e^{-\gamma}/d)\Phi^+(4)$, since the continuous upper barrier tends to one at infinity. Its value at four is $41/40$. The certificate bounds the resulting constant by $3.935114<4\cdot0.984$. This leaves the one-sided $k=3$ comparison open on low-prime starts, which include every hypothetical failure. [Product sieve](../../Andrica/SmallLargeDivisorSieveSplit.lean) · [Level and discrepancies](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean) · [Upper barrier](../../Andrica/LinearSieveBarriers.lean)

For the remaining starts the signed cofactor sum can be isolated explicitly. Let $J_0=(Y/2,Y]$, $K(n)=1_I(n)-(2H/Y)1_{J_0}(n)$. Freeze all cutoffs and $w$ at $p$. Center $W_m-kP$ by its corresponding long count multiplied by $2H/Y$. The normalized long mean is $L_m-k+o(1)$ with $L_m=0.9300701944\ldots$. For $k=3$, a limsup of the centered normalized sum strictly below $3-L_m+0.002$ suffices for the test. Under $P=0$ bounding the two centered terms separately by absolute values already costs $3+o(1)$ from the primes alone. There is a deficit of about 0.928 in this budget before estimating any semiprime fluctuation.

Let $U=\lfloor p^{1/4000000}\rfloor$, $A_U(l)=\sum_{d\mid l,\ d\le U}\mu(d)$, and let $B_p$ be the primes in $(p^{1/6},p^v]$. Up to $o(H/\log p)$, the **unnormalized** centered sum is
$$
-\sum_{l,j>U}\frac{A_U(l)\Lambda(j)}{\log(lj)}
\left(\sum_{q\in B_p}w(\log_p q)K(qlj)-kK(lj)\right).
$$
For the cofactor use $1_{r\ {\rm prime}}\approx\Lambda(r)/\log r$. Eventually $Y/(2p^v)>p^v$, so the order of the factors is automatic on both intervals. Each fixed $q$ and exponent $e\ge2$ has $O(1)$ possible $e$-th powers in the short cofactor window by spacing. The total correction there is $O(p^v\log p)$; on the long interval it is $O((H/Y)\sqrt Y\,p^{v/2}\log p)$. The direct prime term has smaller errors. All are $o(H/\log p)$.

Vaughan's identity leaves two Type I terms and the displayed Type II sum. In Type I, floor summation and partial summation of the log factors cost $O(p^{v}U^2\log^C p)=o(H/\log p)$, since $v+2/4000000<1/2$. For each $q$ the integrated main term is a common coefficient
$$
-\sum_{d\le U}\mu(d)\log d/d-
(\sum_{d\le U}\mu(d)/d)(\sum_{e\le U}\Lambda(e)/e)=o(\log p)
$$
times $q^{-1}\int K(s)/\log(s/q)\,ds$, with the direct term using $q=1$. Here $K(s)$ denotes the same interval weight extended to real $s$. Use the PNT for the coefficient. As $\int K=0$, each integral is $O(H/\log^2 p)$ uniformly, and $\sum_{q\in B_p}1/q=O(1)$. This removes the Type I sums. The remaining estimate needs a one-sided bound for the displayed combination on low-prime starts. The upper bound in the moderate-prime regime and the endpoint estimates supply no such cancellation. [Vaughan identity](../../Andrica/AsymVaughanAndDispersedTypeII.lean)

## Gate −1. Which hypotheses survive the models?

At the genuine prime start $p=2003$, give each integer in the full window the weight $(1+\lambda(n))/2$, where $\lambda(n)=(-1)^{\Omega(n)}$. This leaves all true semiprime weights intact and deletes all prime mass. There is no prime smaller factor in the low endpoint range (it lies between 3 and 4), and the only possible upper-end integer is the composite 45. Both endpoint debits are therefore zero. The middle semiprime $2021=43\cdot47$ has weight one, which alone gives normalized mass $\log(2003)/90>0.019677$. Thus the data consisting of the actual height, factor labels, a nonnegative mass at most one per site, zero *weighted* prime mass, the lower bound on positive support, and both endpoint caps admit a violation of the signed estimate for every $k$. The original interval contains the prime 2011. The model changes unit counting measure, and its Type I and Type II discrepancies were not granted. It does not satisfy genuine prime absence. [Exact witness](b1_23_richert_bounds.py)

The separate B1_03 rational partition model preserves 919 Type I rows, 136 pinned classes and nonnegativity in its 30-slot system. It has zero one-slot mass and middle weight $1.668667254475$ rounded. It violates the new arithmetic endpoint caps. The low slot contributes $0.024038786773$, and the pinned $(15,15)$ class contributes $1/15$ to the upper endpoint. On this exact grid even the reference puts $1/15$ at exponent $1/2$. The model disproves the signed inequality under the listed discrete rows and pins alone. Adding the genuine high-end cap to that pinned system makes it inconsistent. Neither model tests the signed Vaughan sum on integers of unit mass. [Rational calculation](b1_23_partition_gate.py)

## Gate 0. Finite windows

The primary sample contains all primes in $[10^3,10^7]$ together with the nine required starts $7,23,113,1327,31397,370261,492113,1357201,2010733$, deduplicated. The prespecified holdout contains all primes in $[10000001,11000000]$. Every statistic is evaluated regardless of whether the window has primes. No tested full window is prime-free.

| Predicate violated | Primary, 664,414 starts | Holdout, 61,938 starts |
| --- | ---: | ---: |
| Unweighted semiprime count $\le e^{-\gamma}H/(4000\log p)$ | 664,414 | 61,938 |
| $(W-P)\log p/H\le.0144$ | 21,138 | 467 |
| $(W-2P)\log p/H\le.0144$ | 3 | 0 |
| $(W-3P)\log p/H\le.0144$ | 0 | 0 |
| $(W_m-P)\log p/H\le.002$ | 26,923 | 778 |
| $(W_m-2P)\log p/H\le.002$ | 1 | 0 |
| $(W_m-3P)\log p/H\le.002$ | 0 | 0 |
| $(W_m-4P)\log p/H\le.002$ | 0 | 0 |

The full unsigned benchmark $.0144$ and middle unsigned benchmark $.002$ were exceeded everywhere. The worst primary signed middle value at $k=3$ was $-0.451307796$ at $p=1327$, where $P=5$, $H=73$, and the $k=2$ test failed. Its holdout maximum was $-1.724104822$ at $p=10341703$. In the *genuinely prime-free* interiors the unweighted width-scaled cap failed 408,454 times on the primary sample. The full weighted benchmark $W\log p/(g-1)>.0019$ held 408,170 times there and 38,135 times on the holdout. The respective interior widths were 1–153 and 1–141. They offer a direct test of the emptiness-only interpretation; their widths differ from a failed Andrica window.

The sieve enumerates ordered prime products with the smaller factor first, once per integer. Integer power comparisons or certified logarithm comparisons determine the exact cutoffs. The linear formula for each ramp weight gives rational upper and lower bounds for the signed predicates from logarithm enclosures of width $10^{-18}$. No sign was undecided. Independent trial factorization checked the original Richert support and weights on 24,939 primary window entries across 144 starts, including 34 eligible square occurrences, and 6,634 entries at a holdout start. Displayed finite rates are rounded to nine decimal places. [Window verifier](b1_23_richert_gate.py)

**Decision.** The absolute cap fails as a uniform estimate over ordinary starts and as a length-independent estimate over genuine gap interiors. The sharpened middle-band lower bound, the $k=3,4$ upper bounds for windows with a near-normal prime count, and removal of the Type I terms are paper results. A new argument must bound the one-sided Type II combination in the remaining prime-deficient windows, or use a different consequence of prime absence. The passing $k=3$ scan and the exceptional-set exponent both permit an isolated bad gap.

Reproduce the arithmetic, partition test, and two complete window scans from the repository root. The partition test uses SymPy. The other two programs use the Python standard library.

```sh
python3 -B research/scratch/b1_23_richert_bounds.py
python3.14 -B research/scratch/b1_23_partition_gate.py
python3 -Bu research/scratch/b1_23_richert_gate.py
```
