# Harman’s short-interval sieve and the small-pair proposal

Glyn Harman, *Prime-Detecting Sieves* (2007), Chapter 7, pp. 119–156. The page and equation numbers below are printed numbers. The [Baker–Harman–Pintz paper](https://doi.org/10.1112/plms/83.3.532) gives the original result. The pair-range calculation below is a project deduction within the [Ford–Maynard analysis](b1_04_ford_maynard_sections_6_7.md).

## What to use from Chapter 7

- **Compare individual sifted sums.** In §7.4 Harman compares a short interval $A$ to a longer interval $B$ after scaling by their lengths. In (7.4.2), applying Buchstab’s identity twice produces a positive term with two designated prime factors and a rough cofactor. This gives a concrete comparison to attempt without requiring the full interval-uniform Type I hypothesis of Ford–Maynard for the window indicator.
- **Keep a loss budget when changing which factor is sieved.** In §7.9, Harman first determines which factorizations admit an asymptotic, which permit a further decomposition and which need a role reversal. A reversal can produce two larger terms of opposite signs. The guaranteed saving depends on the net cost of the two estimates. Region C alone would cost more than the full main term if discarded. Harman reduces its loss to under 0.21. The final four charges are 0.30, 0.06, 0.21 and 0.34, leaving 0.09 at exponent 0.525.
- **Check the endpoint before importing an estimate.** Theorem 7.2 is for sufficiently large $x$ at length $x^{0.525}$. The analysis in §§7.4–7.9 uses a fixed positive exponent margin. In §7.6 the width of $I_h$ is $2(\theta-1/2)$, which vanishes if one substitutes $\theta=1/2$. Even the conditional exercise in §7.10 concludes existence at $x^{1/2+\varepsilon}$ for each fixed $\varepsilon>0$. It gives no uniform constant at $2\sqrt x$. Harman’s interval exponent $\theta$ is distinct from the factor-band endpoint in Ford–Maynard.

## Two regions beyond $qr=n^{1/5}$ that the weight must see

Keep the Ford–Maynard band $[7/15,1/2]$, its width $\nu=1/30$, and $\gamma=13/23$. The same geometry below works for $\gamma=17/30$ and $0.585$ as abstract parameters. Let $u,v$ be the exponents of two prime factors relative to $n$, and let $w=1-u-v$. Take the interiors of these rectangles; boundaries do not affect their integrals.

| Region | $u$ | $v$ | Certified lower bound on its factor-density integral |
|---|---|---|---:|
| 1 | $(1/30,2/25)$ | $(1/6,1/3)$ | 0.812979263 |
| 2 | $(2/25,3/25)$ | $(1/5,7/25)$ | 0.200021430 |

Write $R$ for their union. Throughout $R$, $1/5<u+v<31/75<1/2$. To verify that $(u,v,w)$ is a residual pattern, fragment $w$ into two equal pieces $b=w/2$. Each of $u,v,b,b$ is less than $1-\gamma$. The sum of $u$ and any one of the three medium coordinates $v,b,b$ is less than $7/15$. Its complement is greater than $8/15$. Hence the refinement has no subset sum in the Type II band. Merging the two $b$'s gives a residual triple; further mergers give residual pairs $(u,1-u)$ and $(v,1-v)$.

Let $g$ be any admissible lower weight in Ford–Maynard Theorem 7.3 and $h$ its sum over subsets. The inequalities on those last two pairs force $g(u),g(v)\le-1$ because their complementary coordinates exceed $\gamma$. On the triple, $w>\gamma$, so
$$h(u,v,w)=1+g(u)+g(v)+g(u,v)\le-1+g(u,v).$$
No weight of degree three or higher can change that inequality. The pair itself is available in $\mathcal G_1$: from a sum $u+v<7/15$, adding coordinates smaller than $\nu$ cannot cross the lower endpoint without creating a forbidden subsum.

With $d\mu=du\,dv/[uv(1-u-v)]$, the [exact-arithmetic check](b1_05_harman_pair_ranges.py) gives $\int_R d\mu\ge 1.013000693>1$. It uses a $16\times16$ lower sum in each rectangle and rounds each cell contribution down to a multiple of $10^{-9}$. Therefore every admissible lower weight with $g(u,v)=0$ on $R$ has nonpositive prime lower bound from Theorem 7.3, whatever it does on the original $u+v<1/5$ region. For a positive lower bound, adding the disjoint balanced-triple loss $2J$ from the previous note forces
$$\int_R g(u,v)\,d\mu > \int_R d\mu+2J-1 > 0.193000693.$$
The last inequality uses $J>0.09$ from the strict interior AM–GM bound. This is an additional necessary condition. It is compatible with other methods or with an additional local estimate that changes the residual set.

## The arithmetic to test first

Freeze the exponent boxes at the starting prime $p$. The pairs in both rectangles have $qr\le p^{31/75}$. For each distinct prime pair the count of all multiples in $I=(p,p+H]$, $H=\lfloor2\sqrt p\rfloor+1$, differs from $H/(qr)$ by less than one. Consequently the total discrepancy for bounded pair weights is at most $\lVert g\rVert_\infty p^{31/75}$ by unique factorization. This is smaller than $H/\log^A p$ for every fixed $A$. Thus widening the pair range preserves the elementary estimate for unrestricted multiples.

For a Harman-style test, take a fixed box and weight $g$, and write the actual rough-cofactor sum
$$\sum_{q<r}g(\log q/\log p,\log r/\log p)
 \sum_{p<qr\ell\le p+H}\mathbf1_{\{P^-(\ell)\ge q\}},$$
where $q,r$ are primes in the box and $P^-$ is the least prime factor. Compare it to the length-scaled sum on a longer interval with the **same frozen coefficients**. Section 7.9 gives the useful choice of splitting off prime cofactors and expanding composites according to their unique least prime. Test both this grouping and a role reversal on the same box, with the square case and cutoffs accounted for. Select a grouping only if its total one-sided error fits the positive margin of a full candidate weight. The book’s $0.09$ margin belongs to its own decomposition and interval length.

There is no proof here of that comparison in every square-root window. This is a sign-and-integral test for the proposed method. It introduces no Lean hypothesis or theorem.
