# B1_27 and B1_28. Where can the missing prime mass go?

On paper, an unconditional sieve bound excludes the B1_26 model that replaces an entire window's prime mass by extra weight on prime divisors of numbers with a particular pair of smaller prime factors. It excludes this transfer throughout the range $j=st\le\sqrt p$, where $s,t>p^{1/6}$ are primes. The full range can carry at most $(0.981189+o(1))H$ in **total** logarithmic weight. In an empty window, at least $(0.166533-o(1))H$ of the **centered** cofactor excess would have to come from elsewhere. Each bound is eventual. A signed estimate for all the other rows at the same exceptional prime start remains open.

## The quantity being tested

Let $p$ be prime, $H=1+\lfloor2\sqrt p\rfloor$, $Y=p+H$, $P=\pi(Y)-\pi(p)$ and $N=H/\log p$. For each proper cofactor index $2\le j\le M=\lfloor p/\lfloor p^{1/3}\rfloor\rfloor$ put

$$T_j=\vartheta(Y/j)-\vartheta(p/j),\qquad E_j=T_j-H/j.$$

B1_26 gives $\sum E_j/H=1-P/N+o(1)$. This remains true after restricting to indices free of primes below a growing subpower cutoff as specified there. The desired comparison in the remaining starts $P/N<0.803$ is $\limsup\sum_{\rm rough}(3+c_j)E_j/H\le B=3.23-L_m=2.2999298055\ldots$. The $c_j$ are the B1_26 marked-prime coefficients, zero for every composite $j$. B1_26's adversary removes the mass of the terminal primes from an ordinary-density start, then adds $(1+o(1))H$ on positively reweighted prime labels with $j=st$ in a narrow box. This preserves shared labels and the tested small-divisor data. The new input is a pointwise upper bound on the real prime labels available to those rows. [Definitions, normalization and adversary](b1_26_divisor_balance.md)

## B1_27. Sieve the prime partners of a composite index

For $u<1/2$ take the wedge $p^{1/6}<s<t$ prime and $j=st\le p^u$. Write $v=\log_p j$. In each fixed exponent slab, apply the pooled upper sieve to the sequence $\sum_j 1_{(p,Y]}(jm)$ as a function of $m$. Its mass parameter is $H\sum_j 1/j$ and the main density at a squarefree divisor $e$ is $1/e$. The B1_24 discrepancy bound permits bounded coefficients on $j$, including the indicator of this set of composite indices. When $e$ is the distinguished variable with exponent $w$, the conditions on $\beta=v+w$ are $2\beta-1<w<3/2-2\beta$ and $\beta<3/4$ in the range $\beta\ge1/2$. They hold with room on compact ranges below

$$A(v)=\min(1/2-2v/3,\;1-2v),\qquad 1/3\le v<1/2.$$

For $\beta<1/2$ bounded away from the boundary the elementary floor errors suffice. At the crossover the strict exponential-sum inequalities persist on both sides. These checks extend the applicable level through any fixed $u<1/2$. Sieve up to the square root of a level slightly below $p^{A(v)}$ and bound the log of a prime partner by $(1-v+o(1))\log p$ in a shrinking slab. The upper linear sieve supplies the factor $2(1-v)/A(v)$ on the reciprocal main term. First take $p$ large with fixed level loss and mesh, then shrink both. [Pooled sieve and treatment of floor errors](b1_24_prime_deficit.md) · [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf)

Prime reciprocal partial summation with $x=\log_p s$ gives density $dx\,dv/[x(v-x)]$ on $1/6<x<v/2$. Integrating out $x$ gives $\log(6v-1)\,dv/v$. Therefore the normalized centered sum has limsup at most

$$U(u)=\int_{1/3}^u\left(\frac{2(1-v)}{A(v)}-1\right)\frac{\log(6v-1)}v\,dv.$$

For the original box $p^{0.17}<s<t\le p^{0.18}$, the reciprocal mass tends to $\tfrac12\log^2(18/17)$. The centered multiplier is at most $51/13$ on its product exponents. The resulting cap is below $0.006408512$. The raw cap there is below $0.008043$, excluding a transfer of size $(1+o(1))H$ even with zero original mass in the box. A fixed multiplicative change in the height used to define the B1_26 box changes its limiting prime-exponent endpoints by $o(1)$ and leaves these caps valid. For the entire wedge, the verifier encloses the integrals by rational Simpson sums with a fourth-derivative remainder on each smooth piece. [Arithmetic certificate](b1_27_carrier_bounds.py)

| $u$ | Upper bound for centered coefficient | Upper bound for total coefficient |
| ---: | ---: | ---: |
| 0.40 | 0.133748 | 0.165208 |
| 0.41 | 0.180292 | 0.220580 |
| 0.46 | 0.629804 | 0.724518 |
| 0.477 | 0.981344 | Greater than 1 |

The certified crossings are $0.4131591<u<0.4131592$ for $U=0.197$, and $0.4734510<u<0.4734511$ for the total coefficient to equal one. A signed cap below one can coexist with a larger total capacity because each row subtracts a positive reference.

## B1_28. Keep one prime factor separate at the square-root boundary

The preceding $A(v)$ tends to zero as $v$ approaches $1/2$. On rectangles in $(x,y)=(\log_p s,\log_p t)$ there is a different exponential sum. Keep $t$ separate and group $s$ with $e$. After collecting $se=m$, its coefficient is bounded by $\tau(m)\ll_\epsilon p^\epsilon$. Indeed the discrepancy sign depends on $e$ only, and the prime cutoffs on $s,t$ are separate on each rectangle. With dyadic localization the Vaaler phase has the form $hp/(tm)$ or $hY/(tm)$. The coefficient on $t$ is independent of $m$. This permits either $t$ or $m$ to serve as the distinguished variable in Robert–Sargos. Interchanging $s$ and $t$, and also keeping the original $j,e$ grouping, gives six choices. Dyadic subdivision of the product into $m$-ranges costs logarithmic factors. A product-dependent mask on individual pairs would require a separate factorization argument. [Robert–Sargos, equations (1.1) and (1.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf)

Put $v=x+y$ and define

$$f(d)=\min((1+d)/2,\,3/4-d/2),\quad g(d)=\min(1-d,\,1/2+d/3),$$
$$A_*(x,y)=\max_{d\in\{x,y,v\}}\{f(d),g(d)\}-v.$$

For distinguished exponent $d$ the inequalities above give $\beta<f(d)$, and for distinguished exponent $\beta-d$ they give $\beta<g(d)$. Each choice also has $\beta<3/4$. Choose a fixed power loss uniform over a small rectangle. For every divisor block at a smaller level the same choice works in the exponential-sum range, with the floor argument below it. This proves the corresponding pooled upper sieve on full rectangles. Majorize rectangles crossing the boundary of the wedge by their full positive terms and send the mesh to zero. The reference is subtracted for the actual wedge. The levels stay bounded away from zero on the compact triangle $x\ge1/6,\ y\ge x,\ v\le1/2$. For example, $f(x)-v\ge1/12$ there. Squares contribute $o(H)$ even by the crude bound $\log Y\sum_{p^{1/6}<s\le p^{1/4}}(H/s^2+1)$.

Integrate $(2(1-v)/A_*-1)/(xy)$ over the triangle for the centered coefficient $C$, and $1/(xy)$ for its reciprocal reference $K$. The script changes coordinates to $v$ and $(x-1/6)/(v/2-1/6)$ and bounds the numerators, denominators and levels throughout each cell with integers. On a $512^2$ mesh the outward enclosures are

$$0.824579\le C\le0.833467,\quad 0.146719\le K\le0.147723,\quad
0.971298\le C+K\le0.981189.$$

These are bounds on the integrals specifying a sieve allowance. The true window sum has only the corresponding **upper** estimate. Since $T_j\ge0$, every subset of this wedge also obeys the full raw bound. Thus a reweighting that deposits $(1+o(1))H$ in any subset violates this additional arithmetic constraint. This argument uses no uniqueness assumption for the number of multiples of a prime near $\sqrt p$. [Rectangle certificate](b1_28_packed_rectangles.py)

## Which other one-direction reweightings does this exclude?

Consider a sequence of genuine starts with $P/N\to1$. Delete the terminal prime mass and increase proper prime label weights by $\delta_r\in[0,K_0]$, where $K_0$ is fixed across the sequence. Use each label's weight at every one of its occurrences. Require the perturbed data to satisfy all three conditions below.

1. For every fixed $0<\eta<1/24$, the sum of the absolute divisor-row errors through $p^{1/6-\eta}$ is $o(H)$, including the row for divisor one. B1_26 proves this for ordinary data.
2. The total change in the proper rows indexed by primes is $o(H)$. The original B1_26 model preserved each such row exactly.
3. The perturbed total $H^{-1}\sum T_j$ on the full distinct-prime wedge obeys the new $0.981189+o(1)$ cap. This is additional arithmetic information. An arbitrary assignment of weights to prime labels can violate it.

No such perturbation meets the three conditions. To see this, write $\Delta_j\ge0$ for the added weight in proper row $j$. Row one of the divisor balances forces $\sum_{j\ge2}\Delta_j/H=1+o(1)$. Subtracting the two divisor balances and summing over $2\le k\le p^{1/6-\eta}$ shows that all indices $j$ with a prime factor at most $p^{1/6-\eta}$ receive $o(H)$ in total. Nonnegativity is essential here. In particular the even rows receive $o(H)$.

For a label $r$ with two or more multiples, its corresponding cofactor indices form an interval of consecutive integers. At least one in three are even, so at most $o(H)$ of the added mass can come from all such labels together. The truncation at $M$ causes no loss. For $z=\lfloor p^{1/3}\rfloor$, the labels $r\le z$ have no proper row up to $M$, and $Y/(z+1)\le M$ eventually. A label with one hit must satisfy $r>H/2$, hence its index is $j<2Y/H<\sqrt p+2$. The at most two indices above $\sqrt p$ have $O(1)$ hits and cost $O_{K_0}(\log p)$.

Put $a=1/6-\eta$. The remaining composite indices through $\sqrt p$ have only two or three factors counted with multiplicity. Squares cost $o(H)$ by the elementary square estimate with $a$ as the lower exponent. The uncounted pair strip has smaller exponent $x\in(a,1/6]$ and reciprocal mass at most $\eta(1/2-2a)/a^2$. For a triple each exponent lies in $(a,1/2-2a]$. Its ordered reciprocal mass is at most $\log^3((1/2-2a)/a)+o(1)$, which also allows repetitions. The rectangle upper sieve applies to triples by grouping two primes and $e$ into one variable of coefficient bounded by the three-fold divisor function. Localize to rectangles with total exponent at most $1/2$, majorizing the boundary as in the pair proof. A distinguished factor near $1/6$ gives a level at least $a/2$ on both regions for sufficiently small $\eta$. The lower level gives an upper raw multiplier at most $4/a$. Thus the ordinary raw weight of the two regions is $O(\eta+\eta^3)H+o_\eta(H)$. The bounded increments cost at most $K_0$ times this. First let $p$ grow, then let $\eta$ decrease with $K_0$ fixed. Condition 3 bounds the remaining increment by $0.981189H+o(H)$, contradicting the forced total. This argument rules out this restricted model, including transfers outside the original wedge. It leaves signed changes of proper label weights and genuinely prime-deficient ordinary starts open.

## Finite tests and decision

For the finite cofactor tests the rough indices avoid primes up to $\lfloor\log p/4\rfloor$. Each wedge uses distinct factors. For a chosen centered cap $D$, the additional sufficient test budgets the same-start complementary signed sum at $B-3D$. The comparison using measured contributions from both pieces uses $B$ directly. These tests omit the asymptotic errors. Log-weight and reference enclosures in B1_27 have width below $10^{-13}$.

* The density screen used 664,414 primary and 61,938 holdout prime starts from B1_26. It found 351 below $P/N=0.803$, all primary. Detailed samples also include 1,069 primes in $[1000,10{,}000]$ together with the prescribed records after deduplication, the nine records themselves, 121 primes in $[10{,}000{,}001,10{,}002{,}000]$, and the two starts $1{,}300{,}000{,}003$ and $9{,}000{,}000{,}001$. These samples overlap. Every tested full window contains a prime.
* The narrow-box test and the four B1_27 wedge caps had zero full-window failures. At the largest start the narrow box had three rows with eight prime hits. In the low-density sample the $u=0.40$ wedge had hits at 130 starts, and the $u=0.46$ wedge at 263. The sufficient complementary test passed all full cohorts at $u=0.40$ and $0.41$. At $0.46$ it failed at 213 of 351 low-density starts and 23 of 1,069 primary starts. The measured joint comparison passed all full cohorts.
* Replacing the full width by the actual gap interior produces prime-free samples at a much smaller scale. At $u=0.40$ the carrier cap failed at 15 of 1,069 primary and 8 of 121 holdout starts. At $u=0.46$ it failed at 25 and 4 respectively. The measured joint comparison failed at 93 primary and 19 holdout starts. [Finite tests and interval arithmetic](b1_27_carrier_bounds.py)
* B1_28 tested 1,420 distinct full windows with the rounded bounds $0.982$ raw and $0.834$ centered. Both passed at every start, with squares included and excluded. The measured joint comparison also passed throughout. Reserving $3(0.834)$ for these rows leaves $B-3(0.834)=-0.2020701944\ldots$. On distinct pairs this complementary test failed at 322 of 351 low-density starts, 7 of 9 records, 232 of 1,069 primary starts, all 121 holdouts and both large starts. Including squares gave 321 low-density failures. In the 1,069 primary gap interiors the distinct-pair raw and centered caps failed 14 and 21 times respectively, versus 2 and 2 in the 121 holdout gap interiors. All arithmetic comparisons used enclosures of width below $10^{-13}$. [Full-wedge finite verifier](b1_28_wedge_gate.py)
* At $p=9{,}000{,}000{,}001$, all eight B1_26 recipient labels exceed $H=189{,}737$. Moving $P\log p$ from the 8,287 terminal primes into their three rows raises the distinct-wedge raw mass from $0.125179947H$ to $1.126260938H$ (rounded). It exceeds the finite diagnostic ceiling of $0.982H$. For the widened ordinary arithmetic region with $\eta=10^{-5}$, the explicit upper coefficients for the added pair strip and triple box total less than $0.001440432203$. Combined with the previous certified raw integral this gives an eventual coefficient below $0.982630$. [Witness and widening certificate](b1_28_wedge_gate.py)

The stronger cap leaves at least $(1-P/N-0.833467-o(1))H$ in the other rough indices. At $P=0$ this is positive. At the screening threshold $P/N=0.803$ it supplies no positive lower bound. The complementary signed sum also contains the marked prime indices. Separate upper bounds applied at their full allowance are already too expensive in the finite tests. Park further refinements of this wedge. Test whether decreasing **and** increasing proper prime weights permits a transfer while maintaining the absolute divisor balances, the new raw cap and the marked prime rows. Record the negative mass needed to evade the even-row argument. An ordinary empty start remains outside all such reweighting models. The unconditional exception-count milestone is the fallback if no pointwise constraint emerges. [Counterexample search decision](b3_01_cover_height.md) · [Track priorities](../STRATEGY.md)
