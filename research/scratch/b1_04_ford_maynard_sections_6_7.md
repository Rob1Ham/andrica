# What Ford and Maynard’s Sections 6–7 give the Andrica project

November 28, 2026. Source: Kevin Ford and James Maynard, *On the theory of prime-producing sieves*, July 16, 2024 version, [project PDF](../../prime-producing-sieves.pdf). The references below use printed page numbers. The calculations in this note specialize their framework to the repo's proposed band. They are deductions and scratch computations, with no new Lean theorem.

**Research decision.** Keep the narrow Type II band as a hypothesis to test. Give priority to a weight on *pairs of small prime factors* and its signed contribution in one Andrica window. Section 3 below shows why such a term is necessary and gives a quantitative target for it. Counting balanced semiprimes or adding the balanced triples below leaves explicit ambiguities. A fixed mesh also misses part of the domain restriction on the weights in Theorem 7.3.

## 1. The two sections answer different halves of the same question

Fix a large dyadic scale $x$. Write the normalized prime factors of $n$ as $v_i=\log q_i/\log n$, counting multiplicity. Their sum is one. A divisor corresponds to a subset of factors. Its log-size is the sum over that subset. We use the paper's parameter ordering $P=(\gamma,\theta,\nu)$, with Type I divisor cutoff $x^\gamma$ and Type II exponent band $[\theta,\theta+\nu]$.

| Part of the paper | What the argument does | What to use here |
|---|---|---|
| §6.1, Definitions 6.1–6.2 and Theorem 6.4, pp. 28–31 | Start from the region $\mathcal R$ where all factor exponents are below $1-\gamma$ and no proper subset sum reaches the Type II band. Merging coordinates gives $\mathcal C(\mathcal R)$. Equation (6.2) requires cancellation after any admissible Type I divisor is fixed. The fragmentation relation (6.3) determines the perturbation on large coordinates from its values on small ones. | Build an adversary for the *specific* claimed inputs. Preserving the total mass or one semiprime count alone does not verify these marginal identities. |
| §6.2, Theorem 6.3, pp. 31–34 | From a bounded, piecewise Lipschitz compatible perturbation $f$ with $f\ge-1$, construct arithmetic sequences on a dyadic interval with $C^-(P)\le 1+f(1)$. The proof trims exponent boundaries, deals with the change from $\log n$ to $\log x$, and uses cancellation for Type I. The construction avoids divisors in the Type II band. | An exact finite LP witness is a prompt to find a continuous $f$. Its arithmetic realization needs the support, regularity and cancellation conditions in §6. Neither construction produces a prime-free interval of ordinary integers. |
| §6.3, p. 34 | The authors give a heuristic for the sufficiency of this special family of perturbations in optimizing the constants. | Failure to find an adversary in that family does not establish a lower bound. |
| Theorems 7.3–7.4, pp. 35–38 | The lower sieve selects $g$ on $\mathcal G_1$, $g(\varnothing)=1$. Its subset sum $h_g(v)=\sum_{A}g(v_A)$ must be nonpositive on the residual composite region $\mathcal H$. The resulting normalized lower bound is one plus the integral of $h_g$ there against the factor density. Theorem 7.4 gives equality with a matching construction exactly when $(1+f)h_g=0$ almost everywhere on $\mathcal H$. | Verify the pointwise sign and the *size* of the integrated loss. Where a proposed adversary retains positive mass, try forcing $h_g=0$ before spending effort on an analytic estimate. A strictly positive lower bound suffices for detection. |
| §7.1, Lemmas 7.8–7.17, pp. 39–50 | Separate the inequalities defining a factor region, expand prime variables using a modified Heath–Brown identity, and split smooth factors into blocks. The resulting separated sums carry divisor weights, twists and losses in powers of $\log x$. | Record which coefficients actually survive each transformation. Replacing them by arbitrary bounded coefficients can discard the structure needed for a short-interval estimate. Budget all log losses. |
| §§7.2–7.3, pp. 51–60 | Lemma 7.18 gives the residual sign for the divisor weight, using Möbius cancellation on small factors. Lemma 7.20 is where the comparison-sequence factor distribution (b.2) enters. Lemma 7.21 handles the full weighted discrepancy using Type I. Propositions 7.19 and 7.22 remove the other composites. In (7.23), the factors are grouped into two divisor-bounded sequences, and the assumed Type II estimate supplies the saving. | An Andrica adaptation needs a local main term and a local bound for the signed terms left after grouping. The last regrouping shows exactly where a new short-interval estimate must enter. |

The direct use of the normalized Andrica-window indicator already runs into the $m=1$ case of the paper's Type I hypothesis. With a nonnegative comparison sequence and (b.1), that case would itself put a prime inside the window for a sufficiently large logarithmic saving. The transferable pieces are the geometry, the sign test, and the decomposition. [Window comparison and proof](ford_maynard_window_comparison.md)

## 2. A continuous obstruction worked out for the proposed band

Use $\theta=14/30$, $\nu=1/30$, and initially $\gamma=13/23$, the arbitrary-coefficient parameter in the Wave 30 model. The following calculation also works at $\gamma=17/30$ and $0.585$ as abstract parameters; each lies strictly between $0.4$ and $0.6$ and has $1-\gamma>0.4$. The repo's specific weighted discrepancy estimates do not assert the full Ford–Maynard hypotheses at any of these substitutions.

Set $a=1/5$, $b=2/5$. Let $T$ consist of triples $u+v+w=1$ with $a\le u,v,w\le b$. Every singleton is at most $0.4$ and every pair is at least $0.6$. A Type II divisor whose exponent lies between $14/30$ and $15/30$ sees none of them. They are in $\mathcal R$ and all their mergers lie in $\mathcal C(\mathcal R)$. This is a two-dimensional region with interior on the unit-sum plane.

Let $J$ denote its ordered factor-density integral:
$$
J=\int_{T,\ u<v<w}\frac{du\,dv}{uvw}
  =\frac13\int_a^b
    \frac{\log\!\big(b/(1-t-b)\big)}{t(1-t)}\,dt
  \simeq 0.0930058300.
$$
The one-dimensional expression follows by fixing one coordinate and integrating the other two, with the permutation factor included. The ordered region has projected area $1/300$. Throughout the triangle $4/125\le uvw\le 1/27$, so $0.09\le J\le5/48$. These rational bounds suffice for the deductions below without trusting quadrature.

**Section 6 construction.** Set $f=-1$ on $T$. On its two-coordinate mergers $(t,1-t)$, $a\le t\le b$, set $f=\log(b/(1-t-b))$, symmetrically in the coordinates. Set $f(1)=-2J$ and set $f=0$ elsewhere. This is bounded and piecewise Lipschitz, supported as required, with minimum coordinate at least $1/5$ and $f\ge-1$. One may use $\eta=1/6$. Here is a direct check of (6.2).

- With one admissible coordinate $t$ fixed, only $a\le t\le b$ contributes. Writing $s=1-t$, the triple continuation contributes $-\int_{s-b}^{s/2}du/[u(s-u)]$. The pair continuation contributes $f(t,s)/s$, exactly its opposite.
- With no coordinates fixed, the triple integral contributes $-J$. The pair integral contributes $3J$ because any of the three coordinates can be the singled-out $t$. The prime contribution $-2J$ balances them.
- With two or more coordinates fixed and total at most $\gamma$, no continuation from the support exists. Any two coordinates of a supported triple sum to at least $0.6$.

Theorem 6.3 gives the **upper bound** $C^-(P)\le 1-2J\simeq0.8139883400$. The modeled loss is at least 18% of the reference prime count. This result leaves room for a positive lower bound, including a hypothetical constant of 0.2776. It puts a limit on the information in the abstract hypotheses. It says nothing adverse about the actual number of primes in a particular interval.

**Section 7 check of the same loss.** For each residual two-factor merger $(t,1-t)$, the exponent $1-t\ge0.6$ exceeds $\gamma$. The lower-sieve sign forces $1+g(t)\le0$. On every triple in $T$ all pairs also exceed $\gamma$, hence $h_g=1+g(u)+g(v)+g(w)\le-2$. The contribution of this region to the lower-bound formula is therefore at most $-2J$. A candidate can make the pair constraints tight using $g(t)=-1$ for $a\le t\le b$ and zero on other nonempty subvectors. Every such singleton belongs to $\mathcal G_1$: while adding coordinates smaller than $\nu$ to a starting sum below $\theta$, crossing $\theta$ would create a forbidden subsum before it could exceed $\theta+\nu$. For this weight, $h_g=0$ on the mergers and $-2$ on the triples, precisely where the construction has $1+f=0$. This matches the loss on this sector, not necessarily on the rest of $\mathcal H$.

That same candidate **fails the sign test elsewhere**. For seven factors of exponent $1/7$, the consecutive subset sums $3/7$ and $4/7$ fall on opposite sides of the band, and no singleton is in $[1/5,2/5]$. Thus the vector is residual and $h_g=1$. This also holds on a relative open neighborhood. A proof attempt confined to the triple and semiprime cases would miss the wrong sign.

## 3. An entire class of Section 7 weights fails, and the missing term is identifiable

A natural global lower-sieve candidate sets $g(\varnothing)=1$ and $g((t))=-1$ for every admissible singleton $\nu\le t<\theta$, with zero on higher dimensions. This passes the sign test everywhere in $\mathcal H$: in a residual vector of length at least two, its smallest coordinate is at most $1/2$ and cannot lie in $[\theta,1/2]$. There is therefore at least one penalized singleton. The cost of this sign control is decisive.

Consider the region $D$ of ordered small exponents $\nu\le u<v$, $S=u+v<1/5$, and define $w=1-S$. The triple $(u,v,w)$ belongs to $\mathcal H$. To see this, fragment $w$ into three equal pieces $w/3$. All five coordinates are below $1-\gamma$. A subsum with at most one of these three pieces is at most $w/3+S=(1+2S)/3<7/15$. A subsum with two or more is at least $2w/3>8/15$. Thus the refinement lies in $\mathcal R$, and merging the three pieces recovers the claimed triple. The same construction with only one small coordinate shows $(t,1-t)\in\mathcal H$ for $\nu\le t<1/5$.

On $(t,1-t)$ every admissible lower sieve has $g(t)\le-1$ since the larger coordinate exceeds $\gamma$. Consequently, on $D$,
$$
 h_g(u,v,w)=1+g(u)+g(v)+g(u,v)\ \le\ -1+g(u,v).
$$
All other nonempty subvectors include $w>0.8$, outside the divisor cutoff. The pair $(u,v)$ lies in $\mathcal G_1$: it is a residual subvector of size below $\theta$, and adding available coordinates individually smaller than $\nu$ cannot cross $\theta$ without hitting the forbidden band. Thus Section 7.3 actually permits exactly the correction appearing here.

The ordered measure of $D$ is
$$
 K=\int_D\frac{du\,dv}{uv(1-u-v)}
   =\int_2^6\frac{\log(t-1)}{t(1-t/30)}\,dt
   \simeq 1.1157943907 .
$$
The substitution is $t=S/\nu$. The companion script certifies $K>1.10$ with a rational lower sum over 128 intervals, using six positive terms of the series for $\log(t-1)$. In particular this single region already exhausts the entire unit main term for **every** singleton-only admissible lower weight. The statement concerns the lower-bound formula in Theorem 7.3; it is not an assertion that the best prime constant is zero.

More precisely, $D$ and the balanced triple region $T$ are disjoint. The sign condition makes all other regions contribute nonpositively. Inserting the two bounds into Theorem 7.3 shows that for its right-hand side to be positive, it is **necessary** that
$$
 \int_D\frac{g(u,v)}{uv(1-u-v)}\,du\,dv
 \ >\ K+2J-1\ \simeq\ 0.3018060507 .
$$
The simple rational estimates already prove the right side exceeds $0.28$. This inequality gives the next search an early rejection test. A weight satisfying it still needs the sign and total-loss checks on the entire residual region.

**What the repo can supply immediately.** For exponent boxes frozen at the starting prime $p$, each distinct prime product $d=qr\le p^{1/5}$ has interval count $\lfloor(p+H)/d\rfloor-\lfloor p/d\rfloor=H/d+O(1)$. For any fixed bounded coefficient on each $q<r$, summing the discrepancies costs at most $\|g\|_\infty p^{1/5}$ by unique factorization. This is smaller than $H/\log^A p$ for every fixed $A$. This calculation covers the sum over *all multiples*. Once the proposed sieve selects rough cofactors or prime factors, or uses endpoints depending on the individual integer, the corresponding sums and boundary errors must be controlled in their own right. The tractable divisor sum is a reason to investigate this specific correction first.

## 4. The existing mesh hides a cutoff crossing

In (7.1), $\psi(y)$ is the greatest possible total, in the sense of a supremum, of extra coordinates smaller than $\nu$ that can accompany a subvector $y$ in $\mathcal Z$. A candidate subvector of size at most $\gamma$ belongs to $\mathcal G_2$ if adding those small factors can take it past the divisor cutoff. Theorem 7.3 permits weights supported on $\mathcal G_1$ only. The authors discuss the extra truncation that would be needed in $\mathcal G_2$ on pp. 35–36.

Take the rational vector $(1,9,9,13)/32$. Its largest coordinate is $13/32<1-\gamma$ for all three parameters above. Its proper subset sums miss $[14/30,15/30]$: the closest below is $14/32$, the closest above is $18/32$. Merge the two $9/32$ coordinates to get $y=(18/32)$. It satisfies $|y|\le\gamma$, but the $1/32$ coordinate is smaller than $\nu$ and is still available. Thus $|y|+\psi(y)\ge19/32>\gamma$. This gives an explicit point of $\mathcal G_2$.

The smallest positive part on the repo's $1/30$ mesh is exactly $\nu$. That mesh cannot represent *any* coordinate strictly between zero and $\nu$. The existing LP is a different finite model and is not contradicted by this example. Its numerical optimum cannot certify the continuous support condition. Use the rational witness as a regression test. Split cells at cutoff surfaces or prove signs and support over whole cells, allowing strictly positive small remainders.

## 5. Testing a concrete arithmetic input

Let $I_p=(p,p+H]$ with $H=\lfloor2\sqrt p\rfloor+1$. Let $T(p)$ count products $m=qrs$ of three **distinct** primes $q<r<s$ in $I_p$ whose exponents lie in $[1/5,2/5]$ relative to $m$. The computational diagnostic uses the exact integer checks $q^5\ge m$, $s^5\le m^2$. It tests the deliberately modest lower bound
$$T(p)\log p/H\ \ge\ 1/20.$$
The reference coefficient $J\simeq0.0930$ motivates this diagnostic. Using half that order of magnitude does not follow from a short-interval theorem.

| Check | Result |
|---|---|
| Actual windows | All 664,411 prime starts in $[10^3,10^7]$ and the three additional specified starts below $10^3$. **33,849 of 664,414** fail. The largest failing start is **9,982,139**, with 18 triples and $H=6,319$, giving $0.04590814$. |
| Required record starts, in increasing order | $p=7,23,113,1327,31397,370261,492113,1357201,2010733$ have **0, 0, 0, 0, 2, 9, 3, 11, 15** qualifying triples. |
| Arithmetic and tolerance | Factor boundaries, endpoints and counts are exact integers. Classification uses binary64 logs with no padding. The closest normalized score to $1/20$ is more than $6.26\times10^{-6}$ away. These finite failures leave an eventual threshold undecided. |
| Finite sufficiency test | On all 5,604 partitions of 30, preserve the 919 Type I rows and the prior 136 two-, three- and four-factor band classes. Also fix **all seven** discrete classes in $T$ individually to their exact reference masses. A nonnegative **zero-prime** solution still exists. A numerical LP finds its support and a rational linear solve checks all constraints exactly. |

The two tests address different claims. A stronger estimate on this triple family would distinguish the continuous adversary constructed in §2. Even exact information on the seven corresponding grid classes leaves a different zero-prime model. Neither the arithmetic count nor the abstract model is a test of Andrica itself. [Reproduce the geometry, countermodel and scan](b1_04_ford_maynard_triples.py)

## 6. The next proof attempt

1. **Choose a signed combination before proposing a new prime-counting estimate.** First give $g(u,v)$ support in the small-pair region $D$ and check its required weighted integral against $K+2J-1$. Then enforce the two- and three-factor constraints above, the open neighborhood of the seven-factor example, and the small-factor completion witness. Search for a $g$ satisfying the pointwise sign on all residual regions. Enforce true $\mathcal G_1$ support, record the coefficients, and bound the integrated loss strictly below one with a stated margin. Review active constraints against a Section 6 adversary. The three examples are regression tests; additional factor patterns still need coverage.
2. **Trace that particular combination back to arithmetic.** For the chosen weight, isolate the off-residual composite terms removed in (7.15). Follow one of them through the factor grouping in (7.23). Write the two resulting coefficient sequences, the factor ranges, whether upper or two-sided control is needed, the explicit main term, and every logarithmic loss. Compare directly with the [level-0.585 engine](../../Andrica/LevelPointFiveEightFiveEngine.lean) and [its sieve assembly](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean). The former estimates weighted discrepancies for divisibility by a product. The latter controls specific product-sieve and Richert prime-twisted sums. Neither signature by itself supplies arbitrary prime-factor weights with product *inside* the window.
3. **Keep the short interval in the error budget.** For an unnormalized positive main term $cH/\log p$, a sufficient error budget is a total adverse contribution strictly below that margin, uniformly in each large $p$. For instance, try a structured trilinear sum with the prime factors averaged jointly. Fixing two factors from $T$ gives an interval for the third of length at most $H/m^{0.6}$ for $m$ on this scale, eventually below one. Separate prime-counting estimates after fixing those two factors would lose the averaging the argument needs. Stress-test the actual signed remainder and its weights, including the existing Liouville and isolated-gap adversaries, before considering Lean formalization.

The current unconditional theorem supplies a prime or semiprime in every sufficiently large window. A successful next milestone would supply a local signed estimate that survives the countermodels with enough quantitative margin to detect a prime. The inequality for $C^-$ above and the finite diagnostics do not supply that estimate. [Current Lean theorem](../../Andrica/UnconditionalP2AndricaWindow.lean)
