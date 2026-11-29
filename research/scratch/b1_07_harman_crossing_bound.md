# What Harman gives us after the cofactor experiment

The previous experiment finished the comparison of two ways to count the same factorizations. The next decision is whether a full prime-producing weight needs the small part of the second box where one extra prime takes the divisor product over the cutoff. Two paper calculations below inform that decision. They use no RH or GRH assumptions.

## Where the pair weight is needed

Use the two rectangles \(R\) from the [pair-range calculation](b1_05_harman_chapter_7.md) and its measure \(d\mu=du\,dv/[uv(1-u-v)]\). Write \(\eta=37/75\), \(b=3/25\), \(v_{\max}=7/25\). A single crossing needs primes \(t<q<r\) with \(qrt>p^\eta\). With \(u=\log q/\log p\), \(v=\log r/\log p\), this requires \(2u+v>\eta\). Box 1 is entirely outside this region. In box 2 the portion \(E\) that can cross is a triangle with \(8/75<u<9/75\) and \(\eta-2u<v<21/75\).

Its area is \(1/75^2\). Throughout it \(u>8/75\), \(v>19/75\), \(1-u-v>3/5\). Consequently,

\[
 \mu(E)\le 5/456<0.010965,\qquad
 \mu(R\setminus E)\ge 1.013000693-5/456>1.00203578.
\]

This strengthens the existing necessary condition on the Ford–Maynard lower-weight formula. On these residual triples its integrand is at most \(-1+g(u,v)\), all the other residual contributions are nonpositive, and the disjoint balanced triples already cost at least \(2J\ge0.18\). Thus a positive value of the lower-bound formula requires

\[
 \int_{R\setminus E}g(u,v)\,d\mu>\mu(R\setminus E)+2J-1>0.18203578.
\]

This forces some positive pair weight in the part with **no single crossing**, regardless of how much weight is placed in \(E\). It makes \(g=0\) on \(E\) a reasonable first candidate restriction. Global admissibility, losses on all other factor patterns, and the deeper crossings on this very support remain to be checked. As in the previous note, the geometric calculation uses exponents relative to the factored integer. Applying the arithmetic estimates below uses frozen boxes at \(p\). A full construction must handle the change of endpoints. [Residual-sign and balanced-triple calculation](b1_04_ford_maynard_sections_6_7.md)

## An upper bound if the weight uses the crossing region

Let \(A=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), and fix \(37/75\le\eta<1/2\). Let \(N_\eta(A)\) count factorizations \(n=q r t k\in A\) from box 2 with \(t<q\) prime, \(qrt>p^\eta\) and \(P^-(k)\ge t\). Count each choice of \(q,r,t\) once for each eligible integer. This is exactly the negative one-prime term from the [first-crossing expansion](b1_06_harman_cofactor_results.md) with unit box weight. For nonnegative weight \(g\le1\), its adverse short-minus-scaled-long discrepancy is bounded above by \(N_\eta(A)\), since the long count is nonnegative.

For each fixed \(\eta\) as above, the following bound holds uniformly as \(p\) tends to infinity. Put \(c=\eta-7/25\).

\[
 N_\eta(A)\le (C(\eta)+o(1))\,H/\log p,\qquad
 C(\eta)=2\left[\frac1c\log\frac b{c-b}+\frac1b-\frac2c\right],\quad b=3/25.
\]

1. **Retain the least-prime condition when dropping the prime \(r\).** Fix \(q,t\) and write \(m=n/(qt)=rk\). It has no prime divisor below \(t\). At most two *distinct* primes \(r\) can contribute for this fixed \(n,q,t\), for all sufficiently large \(p\). Indeed, for the smallest \(r_1\) of three, \(qt r_1^3=(qt r_1)^3/(qt)^2>p^{3\eta-12/25}\ge p\). Three distinct choices would give \(n\ge qt r_1(r_1+1)(r_1+2)>p(1+1/r_1)>p+p^{18/25}>p+H\). Higher powers of an individual \(r\) give just one choice of \(r\).
2. **Apply Selberg in the interval for \(m\).** Its real length is \(Y=H/(qt)\). For every positive modulus the count of multiples differs from \(Y/d\) by less than one. The existing sieve with \(R=t-1\) gives an upper bound \(Y/\log(t-1)+(t-1)^2\) for the count of \(t\)-rough \(m\), once \(t>2\). Each relevant \(t>p^{c-b}\), so this eventually holds uniformly. There are at most \(p^{2b}\) pairs and \(t^2\le p^{2b}\). The aggregate sieve errors, including the multiplicity factor, are \(O(p^{4b})=O(p^{0.48})=o(H/\log p)\). [Selberg bound and its normalization](../../Andrica/CoprimeSelbergUpperBound.lean)
3. **Sum over the narrow ranges of \(q,t\).** With \(a=\log t/\log p\), the condition \(r<p^{7/25}\) implies \(c-u<a<u\) and \(c/2<u<b\). Replacing \(\log(t-1)\) by \(\log t\) incurs a uniform relative \(o(1)\). The prime reciprocal sum on every fixed exponent interval converges to the integral with density \(du/u\). The two independent reciprocal sums therefore converge on this triangle by rectangular upper and lower sums, since it stays away from zero and its boundary has area zero. The extra factor \(\log p/\log t\) is \(1/a\). The limiting upper constant is \(2\int_{c/2}^b (du/u)\int_{c-u}^u da/a^2=C(\eta)\). [Prime reciprocal interval estimate](../../Andrica/MertensProductAsymptotics.lean)

| Cutoff exponent \(\eta\) | \(C(\eta)\), rounded | Eventual upper bound in units of \(H/\log p\) |
|---|---:|---:|
| \(37/75\), as originally tested | 0.27273943 | 0.273 |
| 0.499 | 0.15864742 | 0.159 |
| 0.49999 | 0.14247522 | 0.143 |

Raising the cutoff changes the definition of every first-crossing term. It enlarges the elementary floor-error bound to \(O(p^\eta)\), which remains \(o(H/\log^A p)\) for any fixed \(A\) and fixed \(\eta<1/2\), though convergence can be extremely slow. These constants bound one nonnegative count from above, with its long-reference contribution discarded. They supply neither an asymptotic for its signed discrepancy nor a comparison for the full weighted sieve.

## Independent checks

The [arithmetic check](b1_07_harman_crossing_bound.py) encloses each logarithm in the table by rational lower and upper sums within \(10^{-15}\) in the resulting constant. It also checks the triangle’s rational mass bound. For cutoff exponents \(37/75\) and \(0.499\), it counts \(N_\eta(A)\) by exact inclusion–exclusion and tests the inequality “eligible \(r\)-count \(\le2\) times the number of \(t\)-rough \(m\)” separately at every eligible \(q,t\). It uses all nine project record starts and the 15 spaced prime starts from \(10^8\) to near \(10^{12}\) specified in the previous experiment. There were zero failures at either cutoff, with no tolerance in the integer checks. Nine of those 15 large starts had a crossing at the original cutoff and six at \(0.499\). The original exhaustive sweep found no eligible high singleton at any prime in \([10^3,10^7]\), which also implies none at the higher cutoff.

At \(p=1{,}000{,}000{,}000{,}039\) the original count is 26 and the relaxed upper count is 3,618. A substantial amount of information is lost in dropping the prime \(r\). This is where to seek savings if the overall loss budget requires a sharper comparison. The proofs here are on paper; no new Lean theorem or sufficient condition was staged.

## Other lessons from Harman

| Textbook passage, printed pages | Application to this proof search |
|---|---|
| §§5.3–5.5, pp. 86–93 | Reverse variables on selected factor regions. Heath-Brown and Jia’s example in §5.4 gets stronger estimates from an additional three-variable sum that uses their congruence structure. Here a proposed three-variable estimate would need to exploit the actual short window and the rough cofactor. Their congruence estimate has different hypotheses. |
| §§6.2, 6.6–6.8, pp. 105–118 | A global identity can turn upper bounds on undesirable factors into an existence result. Charge each factor range separately. §6.8 shows how a gain from inserting an extra factor can be offset by a smaller main term and weaker estimates elsewhere. Theorem 6.1 supplies an integer with a prime factor \(>x^{0.74}\) at length \(\sqrt x\); intersecting that existence statement with the project’s prime-or-semiprime existence statement would require controlling the same witness. |
| §§7.7, 7.9–7.10, pp. 143–147, 150–156 | Lemma 7.19 compares prime-pair sums at roughness exponent \(\nu=2\theta-1\). At \(\theta=1/2\) this gives a formal threshold of \(1\), while we need to sieve to \(t\), a positive power of \(p\). The lemma is proved in a larger-\(\theta\) range. In §7.9 Harman retains some positive terms, estimates others after reversal, and totals all losses against one prime main term. His positive margin at \(0.525\) is specific to that proof. |

The next test is a full candidate lower weight constrained by \(g=0\) on \(E\), including the small-product region identified earlier and all higher-factor residual constraints. The meaningful success condition is a certified positive margin together with explicit outstanding arithmetic charges. If that restriction fails, compare it with a candidate allowing \(0\le g\le1\) on \(E\) and charge the appropriate upper bound above. A successful numerical grouping by itself does not determine either outcome.
