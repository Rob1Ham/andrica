# B1_21. A larger allowance for the joint semiprime estimate

November 28, 2026. These are unconditional deductions on paper from published estimates. The new inequalities have no Lean declarations or explicit starting height.

For a prime start $p$, write $H=1+\lfloor2\sqrt p\rfloor$, $Y=p+H$, $I=(p,Y]$ and $J=(Y/2,Y]$. Normalize a short count by $\log p/H$. The signed excess $D$ of a count $K$ is $(K_I/H-2K_J/Y)\log p$. Freeze the cutoff $z=Y^{1/6}$ in both intervals. In $K_{\rm all}$ count every $z$-rough semiprime, including squares. Count each rough triple or quartet (prime factors counted with multiplicity) at weight one, less the original B1_19 cent credits on squarefree triples or quartets. All five-factor integers and the credited amounts are charged separately. [Weight definition](b1_19_weighted_quintuples.md) · [Previous allowance](../ANDRICA_RESEARCH_AUDIT_2026-11-28.md#1-estimate-all-rough-semiprimes-jointly-with-the-weighted-composites)

| Quantity in units of $H/\log p$ | Previous coefficient | B1_21 coefficient |
| --- | ---: | ---: |
| Lower bound for integers in $I$ with least prime above $z$ | $4\log 2=2.772589\ldots$ | $>3.1036946$ |
| Upper charge for five factors plus credited portions of triples and quartets | $0.1201135645878$ | $0.0617414961681$ |
| Allowance for the **same** $K_{\rm all,I}$ in the lower bound for primes | $2.6524751576\ldots$ | $>3.0419531$ |
| Upper bound just for semiprimes with $p^{1/4}\le q\le p^{1/3}$ | $4\log2$ | $1.8105265154\ldots$ |

The first two improvements add. The semiprimes in the fourth row stay inside $K_{\rm all}$ throughout the third-row calculation. Each factor class is charged once. The frozen long-reference coefficient is unchanged. The previous conservative enclosure gave more than $0.3045982$ of room. The eighth-root starting sieve raises that room above $0.5888778$. Using the existing level-$0.585$ product sieve raises it above **$0.6940761$**. Consequently $\limsup D_{\rm all}\le0.69$ would give a normalized prime-count lower bound exceeding $0.0040761$ in every sufficiently large prime-start window, in the liminf. The uniform upper bound on $D_{\rm all}$ and the finite-to-tail join remain open.

## The common discrepancy estimate

Write $x=p$. For a dyadic factor of size $x^t$ and a second factor of size $x^v$, set $\beta=t+v$. For bounded, separate coefficients on the two factors, the difference between the weighted multiple count in $I$ and its expected main term $H/(mn)$ per pair is $O(x^{1/2-\delta})$ on closed exponent regions strictly inside the following range. Either factor can be distinguished. If its exponent is $a$, require for $\beta\ge1/2$

$$2\beta-1<a<3/2-2\beta,\qquad \beta<3/4.$$

Here and below $\delta>0$ can depend on the region. For $\beta\le 1/2-c$ the individual floor error is at most one. Near $\beta=1/2$ both factors have exponents bounded away from zero in the applications. The strict estimates at $\beta=1/2$ continue to hold in a neighborhood on either side.

To see the range, use Vaaler's polynomials on the sawtooth at both endpoints, with height $L\asymp x^\eta\max(1,x^\beta/H)$ for small fixed $\eta>0$. Put $MN=V\asymp x^\beta$, $M\asymp x^a$. On frequencies $h\asymp k\le L$ the phase is $h w/(mn)$ with $x\le w\le x+H$. Theorem 1 of Robert and Sargos applies with monomial exponents $(-1,1,-1)$ and parameter $Z\asymp kx/V$. Its bound divided by $V$, up to $x^\epsilon$, is

$$k\left[(Z/(NkM^2))^{1/4}+(Nk)^{-1/4}+M^{-1/2}+Z^{-1/2}\right].$$

All four terms increase with $k$ after inserting $Z$. At the top frequency and $\beta\ge1/2$ their exponents are $(2\beta-1-a)/4$, $(2\beta-3/2+a)/4$, $\beta-1/2-a/2$ and $\beta-3/4$, up to $O(\eta+\epsilon)$. For the principal Fourier terms, integrating the endpoint phase derivative over $I$ cancels the factor $1/h$ and inserts $O(H/V)$ with separate factor weights. For the nonconstant Fejér errors, take absolute coefficient weights and use $O(1/L)$ per frequency. The constant remainder is $O(V/L)$. This gives a power saving relative to $H$ after the dyadic sums. The bound tolerates divisor-bounded coefficients by shrinking the fixed saving. Partial dyadic factor cutoffs go into the separate coefficients. For any desired final slack, fix an exponent mesh and a positive level loss first, take $x\to\infty$, then refine the mesh and send the loss to zero. These steps give uniform limsup or liminf statements. [Robert–Sargos, Theorem 1, equation (1.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf) · [Earlier endpoint calculation including the exponents below one half](b1_10_baker_harman_coverage.md)

## Count both prime factors on the fourth-root to cube-root band

Fix a slab of $t=\log_p q$ in $[1/4,1/3]$. Keep its actual smaller-prime indicator. Upper-bound primality of the cofactor $r$ by the Selberg square $(\sum_{e\mid r}\lambda_e)^2$ of radius $R$. On prime $r$ the square equals one since $r\gg p^{2/3}>R$. Expanding by $d=[e_1,e_2]$ gives coefficients bounded by $\tau(d)^2$ supported on $d\le R^2$. They depend only on $d$ on each slab. The main sum over these coefficients divided by $d$ is $1/G(R)$, with $G(R)=\sum_{e\le R}\mu^2(e)/\varphi(e)\ge\log R$. This also follows by grouping the harmonic sum by the radical. [Selberg weights and quadratic form](../../Andrica/SelbergWeightsAndQuadraticForm.lean)

For $t\le3/10$, distinguish $q$. The two inequalities give $v<\min((1-t)/2,3/4-3t/2)=3/4-3t/2$. For $t\ge3/10$, distinguish $d$. This gives $v<\min(1-2t,1/2-2t/3)=1/2-2t/3$. Call the respective ceiling $U(t)$. Choose $R^2$ a fixed power below the minimum ceiling on the slab. All expanded divisors are covered. Summing $H/qG(R)$ by prime partial summation gives the upper coefficient

$$C=2\int_{1/4}^{3/10}\frac{dt}{t(3/4-3t/2)}+2\int_{3/10}^{1/3}\frac{dt}{t(1/2-2t/3)}=\tfrac83\log(3/2)+4\log(6/5).$$

For the long interval the prime number theorem gives $\int_{1/4}^{1/3}dt/[t(1-t)]=\log(3/2)$, since the cofactor interval has endpoints asymptotic to $p/(2q)$ and $p/q$. The full band's signed limsup is at most **1.4050614074**. A slice can already be charged against the total allowance. For $1/4\le t\le13/50$, its direct coefficient is $(8/3)\log(13/12)=0.2134472205\ldots$, its long coefficient is $\log(39/37)=0.0526437335\ldots$, and its signed coefficient is $0.1608034870\ldots$. A uniform signed upper bound of **0.529** on the complement of this slice would therefore suffice for the $0.69$ target. That complement includes all other semiprimes and the weighted triples and quartets.

## Reprice two terms in the whole window

**The charge for five factors and partial triple and quartet credits.** Retain the unordered pair $q<r$ in the B1_19 weight and group it as $m=qr$. Write $u=\log_Y q$, $v=\log_Y r$, $s=u+v$ and $T=0.43$. The positive weight is $W_Y(m)=(T-s)_+/(10T-4)$. On a counted integer $n\le Y$, $W_n(m)\le W_Y(m)$. Each relevant occurrence on a squarefree triple or quartet pays its existing rounded-down credit. The sum on a squarefree quintuple pays at least one. Keep repeated-factor triples and quartets at their full weights in $K_{\rm all}$ and retain B1_17's $O(p^{1/3})$ debit for repeated-factor quintuples. [Multiplicity and weights](b1_19_weighted_quintuples.md) · [Square-divisor bound](b1_17_switching.md)

The cofactor of $m$ is $z$-rough. On a fixed slab in $s$, majorize its indicator by the same Selberg square, with $R^2$ a fixed power below $Y^{A(s)}$, where $A(s)=\min(1-2s,1/2-2s/3)$. Here $1/3\le s\le T$, so $R\le Y^{5/36}<z$. Orient the discrepancy estimate with the expanded divisor distinguished. The two constraints give exactly $v_d<A(s)$, with $v_d=\log_Y d$. The coefficient of $m$ can carry its factor restrictions and $W_Y(m)$. The radius stays fixed on each slab. Using $Y$ in place of $p$ for sizes costs $o(1)$ in the exponents and is absorbed by the fixed slack. Enlarging to all rough cofactors is one-sided. Counting the same integer once per marked pair is required by the definition of the credit.

The resulting upper coefficient is bounded by

$$Q=\frac{2}{10T-4}\iint_{1/6\le u\le v,\ u+v\le T}\frac{T-u-v}{uv A(u+v)}\,du\,dv\ \le\ 0.0617414961681.$$

The verifier includes every touching cell of positive area on a $1/60000$ square mesh. It evaluates the numerator and prime reciprocal factors at the favorable lower corner for an upper bound, and the decreasing $A$ at the upper corner. Each rectangle is rounded up to a multiple of $10^{-13}$. Compared with B1_19, this increases the direct allowance by $0.0583720684197$, preserving the same long reference. [Integer quadrature and tests](b1_21_budget_checks.py)

**The rough integers available before subtracting composites.** Let $R_j$ count integers in $I$ with least prime above $Y^{1/j}$. The existing lower sieve gives $\liminf R_8\log p/H\ge4\log3$. Every $n$ in $R_8-R_6$ has a unique least prime $q\in(Y^{1/8},Y^{1/6}]$ and cofactor with least prime at least $q$, including repeated $q$. In a fixed exponent slab $[a,b]$, form the nonnegative cofactor sequence $v_k=\sum_{q\ {\rm in\ slab}}1_I(qk)$ over genuine primes. For its multiples of each $d$, the discrepancy is $r_d=\sum_q(\#\{k:qd k\in I\}-H/(qd))$. Take the separate bounded coefficient on $d$ to be $\mu^2(d)\operatorname{sgn}(r_d)$. Thus the dyadic estimate controls the **sum of absolute discrepancies in $d$ after summing over $q$**. Its main size is $H\sum_q1/q$, with dimension-one density $g(d)=1$. Distinguishing $q$ gives $v_d<(1-t)/2$ for $t\in[1/8,1/6]$. For the sieve choose a constant level exponent slightly below $\min(3a,(1-b)/2)$ and sift out primes strictly below $Y^a$. This includes the desired cofactors. Mertens' product and the upper linear sieve $sF(s)=2e^\gamma$ for $s\le3$ give the slab cost $2\sum_q(1/q)/(\log Y\cdot\text{level exponent})$ per unit of $H$. The changing dimensionless level is handled by fixing slabs before passing to the limit. [Linear-sieve hypotheses and Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3) · [Original switching identity](b1_17_switching.md)

Integration splits at $1/7$. The upper coefficient of $R_8-R_6$ is

$$\int_{1/8}^{1/7}\frac{2\,dt}{3t^2}+\int_{1/7}^{1/6}\frac{4\,dt}{t(1-t)}=\tfrac23+4\log(6/5).$$

Consequently the lower coefficient of $R_6$ is $L=4\log3-2/3-4\log(6/5)=2.9984962608\ldots$. Subtract the marked-pair charge **once**. Uniformly as $p\to\infty$,

$$\#\{\text{primes in }I\}\ge (L-0.0617414961681-o(1))\frac H{\log p}-K_{\rm all,I}.$$

**Use the stronger starting count in the existing Lean proof.** Set $t_0=117/800=0.585/4$ and $z_0=\lfloor p^{t_0}\rfloor$ in this paragraph. The proof of the canonical prime-or-semiprime theorem already combines the three lower-product terms into a lower bound for $A_{z_0}$, the number of integers in $I$ free of primes strictly below $z_0$. The discarded discrepancy is at most $3H/\log^2 p$. The private lemma `p2_lower_main_term_bound` bounds the surviving product below by $V(z_0)(M/4)(\log3-0.015)$, and the proof supplies its hypotheses. The library gives $M\ge3.58$ and Mertens gives $V(z_0)\log p\to e^{-\gamma}/t_0$. Thus the normalized starting coefficient is at least $e^{-\gamma}(3.58/4)(\log3-0.015)/t_0=3.72322690\ldots$. This uses the rough count before the Richert subtraction. [Lower main term and assembly](../../Andrica/UnconditionalP2AndricaWindow.lean) · [Barrier constant](../../Andrica/LinearSieveBarriers.lean) · [Mertens product](../../Andrica/MertensProductAsymptotics.lean)

Switch from $z_0$ to $Y^{1/6}$ by the same least-prime argument. The lower endpoint expressed in $Y$-exponents differs from $t_0$ by $o(1)$. The rounding of the lower threshold itself affects at most one prime at cost $O(H/p^{t_0}+1)$, and a fixed arbitrarily narrow endpoint slab absorbs the change of base. Since $t_0>1/7$, the upper cost is $4\int_{t_0}^{1/6}dt/[t(1-t)]=4\log(683/585)=0.6195320494\ldots$. This gives a normalized sixth-root lower coefficient exceeding **3.1036946**, hence a direct allowance exceeding **3.0419531** after the same $Q$ charge. The two starting reservoirs are alternative lower estimates for the same count. For the decimal certification the verifier bounds $\gamma$ above by $H_{1000}-\log(1000+1/2)$ (the sequence decreases to $\gamma$), uses an odd alternating Taylor sum for $e^{-\gamma}$, and encloses the logarithms. [Arithmetic certificate](b1_21_budget_checks.py)

## The signed sum that still needs cancellation

On the full semiprime band put $k(v)=1_I(v)-(2H/Y)1_J(v)$. In $\sum_{q,r\ {\rm prime}} k(qr)$, the conditions $r\ge q$ and $q>z$ are automatic for sufficiently large starts. Replacing the cofactor indicator by $\Lambda(r)/\log r$ adds $O(p^{1/3}\log p)$ in $I$. For each $q$ and exponent $j\ge2$, consecutive $j$th powers are farther apart than $H/q$ at height $p/q$. In $J$, summing $O(\sqrt{Y/q}\log Y)$ over $q$ and multiplying by $2H/Y$ gives $O(p^{1/6}\log p)$. Both errors are $o(H/\log p)$.

Take $U=\lfloor p^{1/13}\rfloor$. Vaughan's identity gives two Type I sums and a signed Type II sum. For Type I replace the sums over multiples with integrals against $k(v)$. Partial summation of the logarithmic factors incurs $O(1)$ times a logarithmic power per fixed $q,d$ on each interval. Their total is $O(p^{1/3+2/13}\log^C p)=o(H/\log p)$. With the weight $1/\log(v/q)$ kept in the integrals, the combined main term is

$$-\left[\sum_{a\le U}\frac{\mu(a)\log a}{a}+\left(\sum_{a\le U}\frac{\mu(a)}a\right)\left(\sum_{c\le U}\frac{\Lambda(c)}c\right)\right]\sum_q\frac1q\int\frac{k(v)}{\log(v/q)}\,dv.$$

Here $\int k=0$. Each remaining integral is $O(H/\log^2 p)$ by the variation over $J$, and $\sum_q1/q=O(1)$. The bracket is $o(\log p)$ by the prime number theorem in the form $\sum_{a\le U}\mu(a)/a=o(1)$, partial summation, and $\sum_{c\le U}\Lambda(c)/c=O(\log U)$. Thus, up to $o(H/\log p)$, the unnormalized signed band count equals

$$-\sum_{p^{1/4}\le q\le p^{1/3}\atop q\ {\rm prime}}\ \sum_{m>U,\ n>U}\left(\sum_{a\mid m,\ a\le U}\mu(a)\right)\Lambda(n)\,\frac{k(qmn)}{\log(mn)}.$$

This identifies the next estimate on genuine coefficients. Localize this sum on dyadic $q,m,n$ boxes while retaining both endpoints. An upper bound for its negative must be combined at the **same start** with the complementary semiprime ranges and weighted triples and quartets. [Exact Vaughan identity](../../Andrica/AsymVaughanAndDispersedTypeII.lean) · [Truncated divisor coefficient](../../Andrica/VaughanIdentityAndL2.lean)

## Gate −1. What the finite zero-prime model decides

Take as hypotheses the 919 discrete Type I rows, 136 pinned classes, and nonnegative masses in B1_03. Add the full-band direct cap 1.810527, interpreted on its 30-part exponent grid. The desired conclusion is a discrete analogue of $D_{\rm all}\le0.69$. The exact rational zero-prime witness satisfies these hypotheses and violates the conclusion. We counted two-slot partitions with smaller slot 8, 9 or 10 for the band. For the joint residual we retained two to four slots, each strictly larger than 5, and applied the B1_19 cent credits assuming distinct primes in the factor slots. Equal exponents on this grid can represent different primes. Under these explicit conventions the band's model mass is 0.867949, the reference mass is 0.479185, and the joint signed excess is **0.975709** (rounded). The certificate calculates the rational values. This rules out deducing the discrete joint target from those rows plus this numerical cap. The model does not supply actual prime-start intervals, the exponential phases, or the pooled-divisor discrepancy bound. The Liouville weight $1+\lambda$ likewise distinguishes parity but does not give these estimates for actual prime cofactors. The proof attempt uses those arithmetic hypotheses exactly where the absolute values are taken after summing over the factor. [Model and exact evaluation](b1_21_budget_checks.py) · [Underlying rational witness](b1_03_harman_band_countermodel.py)

The public level-$0.585$ proof supplies the starting rough count in this argument. Its prime-twisted discrepancy uses specified sieve weights. The new Selberg expansion on the main band includes products $qd$ with exponent approaching $0.625$ at $t=1/4$. The Robert–Sargos factor ranges and the explicit coefficient check above supply that estimate. [Canonical discrepancy statements](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean)

## Gate 0. Actual prime-start windows

The main scan uses every prime $10^3\le p\le10^7$ and the nine specified record starts, deduplicated. It evaluates both intervals with the same roughness cutoff, smaller-factor bounds and cent weights. Of 664,414 starts, 664,411 have an eligible prime in the full band and a positive short count. Integer power comparisons determine the endpoints and credits. Enclosures for $\log p$ of width $10^{-18}$ determine the comparisons. All nine record band counts were checked independently by factoring the integers in both intervals. [Full-band and same-start complement verifier](b1_21_semiprime_gate.py)

| Test on the required starts | Result |
| --- | --- |
| Full-band direct rate exceeds $C$ or signed excess exceeds $C-\log(3/2)$ | 0 for each. Both maxima occurred at $p=14{,}033$, with 19 short and 351 long semiprimes. Direct 0.765545032, signed 0.295782228. |
| $D_{\rm all}>0.30$, $>0.35$, $>0.58$, $>0.69$ | 28, 9, 0, 0. Maximum 0.4681918274 at $p=1321$ with band contribution 0.1772490930 and complement 0.2909427344. |
| Separate full-band and complement excesses above 0.30 | Band 0, complement 13. At 26 of the 28 joint failures, both individual terms were at most 0.30. |
| Fresh starts around $17^6$ | All 2,316 primes in $[17^6-19654,17^6+19654]$. Max joint 0.0851839192 at $24{,}118{,}033$. |
| Fresh starts around $19^6$ | All 3,045 primes in $[19^6-27438,19^6+27438]$. Max joint 0.0833706362 at $47{,}062{,}333$. |

The two extra blocks were chosen from the next two prime sixth powers with radius $2(1+\lfloor2\sqrt{q^6}\rfloor)$. They include 534 and 771 starts below the cutoff change in $Y$, respectively. The older, narrower residual $D_*\le0.08$ fails at 36 of the 2,316 starts around $17^6$ and 2 of the 3,045 starts around $19^6$. The gaps between sampled blocks remain unchecked. The local tests use the integrals' leading constants without an asymptotic allowance. A failure locates a height at which that finite benchmark fails.

The narrow slice has 635,001 eligible starts and 634,951 positive short counts. The rounded-up direct benchmark 0.213448 fails 50 times, from $p=1811$ through $p=14{,}177$. Its signed benchmark 0.160804 passes at all 664,414 starts. The actual charge for rough five-factor integers plus the sum of the credited cents on rough triples and quartets is positive at 661,000 starts. Its upper benchmark 0.0617414961681 fails 58 times, from $p=23$ through $p=15{,}121$. The only prescribed record among those 58 is 23. This is the actual charged quantity in the prime-count inequality.

| Additional finite benchmark | Failures among 664,414 starts | First and last failing starts |
| --- | ---: | --- |
| Signed complement of narrow slice exceeds 0.139 / 0.419 / **0.529** | 3,467 / 3 / **0** | 113–6,032,597 / 113–1,327 / none |
| $(R_8-R_6)\log p/H>1.395953$ | 261 | 113–6,397 |
| $R_6\log p/H<2.998496$ from the eighth-root start | 132,684 | 7–6,631,369 |
| $(A_{z_0}-R_6)\log p/H>0.619533$ | 18,305 | 113–209,257 |
| $A_{z_0}\log p/H<3.723226$ | 628,136 | 7–9,999,991 |
| $R_6\log p/H<3.103694$ from the canonical starting sieve | 480,830 | 7–9,999,991 |

These last three comparisons use the exact integer cutoff $z_0=\lfloor p^{117/800}\rfloor$. In particular, the upper benchmark on the composite excess passes across the sample even though the new lower benchmark for rough numbers fails at the largest prime tested. The onset for the combined analytic lower bound still needs a proof. [Rough-count, complement and charge verifier](b1_21_budget_checks.py)

Reproduce from the repository root with Python 3.14, NumPy and SymPy. The first script also prints both interval counts at all nine record starts. The second prints the exact rational quadrature, the partition-model masses and the failing record starts for each test.

```sh
python3.14 -uB research/scratch/b1_21_semiprime_gate.py
python3.14 -uB research/scratch/b1_21_budget_checks.py
bash scripts/check.sh
```
