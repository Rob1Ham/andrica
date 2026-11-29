# B3_05. The range of factor sizes required by a composite run

At a prime start \(p\), let \(H=1+\lfloor2\sqrt p\rfloor,\ Y=p+H,\ N=H/\log p\). Consider a construction that credits every site with a prime factor \(\le p^{1/6}\), together with every site $n$ having a divisor $1<d<n$ in a specified family of positive real intervals. The intervals may be chosen **after examining all integers in the window**. For their union \(\mathcal F_p\), write
\[
\ell_p=\frac{1}{\log p}\int_{\mathcal F_p}\frac{ds}{s}.
\]
Suppose the union has \(p^{o(1)}\) components. Along any unbounded sequence of prime-free Andrica windows that these rules completely cover,
\[
\liminf\ell_p>0.003798515625 .
\]
In fact, the smaller factors of the marked semiprimes in such windows must occupy at least \((0.00548009+o(1))\log p\) different dyadic bins. The bound below applies to **either** proper factor of a marked semiprime. These are unconditional paper deductions. An isolated counterexample at an unspecified height remains possible.

The earlier B3_01 and B3_03 constraints bound the product of the labels in a complete cover. A large product can be assembled inside one factor range. B3_02 considered fixed near-balanced ranges. Here the estimate controls adaptive, possibly disconnected ranges reaching down to the sixth-root scale. [Earlier period requirement](b3_03_label_period.md) · [Earlier balanced-factor calculation](b3_02_fermat_centers.md)

## Weight captured by adaptive factor intervals

Use \(W_m\) and \(P\) from B1_30. Each marked semiprime \(n=qr,\ q\le r\), has \(p^{1/6}<q\le p^{0.499999}\) and weight \(w(t)=\max(0,\min(1,(t-b)/(a-b)))\), \(t=\log_p q,\ a=117/274,\ b=8307/54800\). The sum uses one contribution per site. Let \(W_{\rm hit}\) contain the sites for which \(q\) or \(r\) lies in \(\mathcal F_p\). We prove
\[
\limsup_{p\to\infty}\left(W_{\rm hit}/N-128\ell_p\right)\le0.
\tag{1}
\]

**Projecting to the smaller coordinate.** For a factor \(s\) of this semiprime, \(\log q=\min(\log s,\log n-\log s)\). The function \(u\mapsto\min(u,\log p-u)\) is continuous and 1-Lipschitz. On replacing \(\log n\) with \(\log p\) its value changes by at most \(\log(Y/p)\). Thus each interval of raw log-width \(L\) projects into one smaller-coordinate interval of width at most \(L+\log(Y/p)\), even if the raw interval straddles \(\sqrt p\). Merge overlaps, intersect with the marked range, and split at \(p^{1/4}\) and at dyadic endpoints. This gives \(O(m+\log p)\) disjoint pieces when there were \(m\) components. Closed lower endpoints may be included by shifting them down by at most one ordinary integer unit; the added total log-width is \(O((m+\log p)p^{-1/6})=o(1)\). The effective normalized width is bounded by \(1/3+o(1)\) and by \(\ell_p+o(1)\).

**A crop-uniform lattice count.** In a piece \(Q<q\le U\le2Q\), drop the ordering of the coordinates for the upper bound. For \(e\mid q,\ f\mid r\), the number of lattice pairs \(p<qr\le Y\) is
\[
\frac{H}{ef}\log(U/Q)+O\left((p/(ef))^{1/3}+1+\frac H{fQ}+\frac{HQ}{ep}\right).
\tag{2}
\]
Here \(Q,U\) are arbitrary real endpoints in the ranges just specified. After writing \(q=ei,r=fj\), put \(X=p/(ef),h=H/(ef),u=Q/e\). On the shorter coordinate, the sawtooth error on every subinterval of \([V,2V]\) with \(V\ll\sqrt X\) is \(O(X^{1/3})\), including arbitrarily short crops. For \(V<X^{1/3}\) count terms. Otherwise truncate the Erdős–Turán discrepancy inequality at \(V/X^{1/3}\) and apply the second-derivative test to \(kX/n\), whose second derivative has size \(kX/V^3\). Its bound uses the length of the actual interval or its upper bound \(V\). The same estimate applies with \(X+h\). On crossing to the reciprocal coordinate the two constant endpoints can enter only in boundary strips containing \(O(1+h/u)\) integers. The interval width has piecewise monotone variation \(O(hu/X)\). These give the last two errors in (2). The endpoints may both be cropped, and the area changes to the displayed log-ratio. [Full lattice argument](b3_02_fermat_centers.md) · [Graham–Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

**Two Selberg squares.** In each of the two size ranges use the B1_23 two-coordinate Selberg upper square with sieve radius \(R=p^\rho\), applied to the count of prime pairs in the piece. The coordinates exceed \(R\), so the square majorizes their indicator. Its coefficients are indexed by coordinatewise squarefree divisors with product at most \(R\), have absolute value at most one, and give a main coefficient at most \(2/\log^2R+O(1/\log^3R)\). This follows by diagonalizing the two-coordinate gcd form: its inverse is at least \(\sum_{ij\le R}1/(ij)\ge\frac12\log^2 R-O(\log R)\). The weights depend only on the radius and apply unchanged to every crop. Expand the square in (2). The coordinate lcms satisfy \(ef\le R^2\), with multiplicity \(p^{o(1)}\). On \(Q\gg p^\beta\) the error **per piece**, uniformly in both endpoints, is bounded by
\[
p^{o(1)}\left(p^{1/3}R^{4/3}+R^2(1+p^{1/2-\beta})\right).
\]
The first term sums \((p/(ef))^{1/3}\), and \(HQ/(ep)=O(1)\) in the marked range. The square's main term is at most \( (2/\rho^2+o(1))H\log(U/Q)/\log^2p\). [Selberg weights and diagonalization](b1_23_richert_semiprime.md) · [Endpoint-independent error summation](b3_02_fermat_centers.md)

* When \(p^{1/4}\le q\le p^{0.499999}\), take any fixed \(\rho<1/8\) close to \(1/8\). Both error powers are strictly below \(1/2\), and \(w\le1\). The limiting coefficient is 128.
* When \(p^{1/6}<q\le p^{1/4}\), take a fixed \(\rho<1/12\) close to \(1/12\). The first error exponent approaches \(4/9\) and the second is \(2\rho+1/3<1/2\). Here one can multiply the entire prime-pair bound by \(w(1/4)\), since the weights are nonnegative and increasing. The limiting coefficient \(288w(1/4)\) is strictly below 128. This step uses the Richert weights. It gives a bound on captured **weighted** mass.

For fixed sieve-radius slack, \(O(m+\log p)=p^{o(1)}\) times the uniform per-piece error is still \(O(p^{1/2-\sigma})=o(N)\) for some \(\sigma>0\). Sum first, take the large-height limit, and then let the radius slack tend to zero. The bounded effective width absorbs the difference between \(2/\rho^2\) and 128 on the upper range. This proves (1).

Write \(E\) for the number of **distinct marked semiprime sites** that neither prescription certifies. Their smaller factors exceed the free small-prime limit and every weight is at most one. Consequently
\[
\liminf\left((P+E)/N+128\ell_p\right)>0.48621
\]
by B1_30. At a completely covered empty window \(P=E=0\), giving the necessary width. Alternatively, choose as smaller-coordinate intervals exactly the occupied bins \([2^j,2^{j+1})\). There are \(O(\log p)\) such bins, each of log-width \(\log2\). At hypothetical empty starts their count divided by \(\log p\) has liminf strictly larger than \(0.48621/(128\log2)>0.00548009\). This counts the occupied **smaller-factor** bins. Prime presence supplies the \(P\) term at ordinary starts. [B1_30 lower coefficient](b1_30_factorable_richert.md)

## An actual near-cube and binomial construction

With \(X=m^3\), try to certify \(X+j^3=(m+j)(m^2-mj+j^2)\), allowing either sign of \(j\) and \(|j|\le m/2\). With \(X=\binom m3\), set \(n=X+j(j+1)(j+2)/6\). The identity
\[
6n=(m+j)(m^2-mj+j^2-3m+3j+2)
\]
certifies the divisor \((m+j)/\gcd(m+j,6)\) when it is proper. In any length-\(H\) interval these identities give only \(O(H^{1/3}+1)\) distinct offsets. On each side of zero, cubes \(k\) index steps apart differ by at least \(k^3\). For the second polynomial write \(u=j+1\); \((u^3-u)/6\) is odd and, for \(u\ge1\), advancing \(k\) steps increases it by at least \(k^3/6\). The three indices giving zero introduce only a constant.

Give the construction every proper divisor in the entire ranges \([m/2,3m/2]\) and \([m^2/24,4m^2]\) at cube anchors. For tetrahedral anchors enlarge the first range to \([m/12,3m/2]\) to allow the factor 6. These rules admit every listed identity and additional factorizations, along with all primes \(\le p^{1/6}\). Their total raw log-width is bounded independently of \(m,p\); (1) shows their entire marked weight is \(o(N)\). This also holds if \(m\) is chosen adaptively at each start. A proof of compositeness using some *other* divisor would require explicit additional input covering the escaped sites. In particular, certifying several different unbalanced factors all comparable to \(m\) does not repair the width deficit.

## Gate −1

* Removing the interval-count hypothesis from (1) fails for genuine arithmetic at ordinary prime starts. Give each prime \(p^{1/6}<q\le p^{0.399}\) its own singleton interval. Total log-width is zero, but on a relative-density-one family of starts these factors capture \(>0.52633N\) marked weight, by the B1_30 typical-start estimate. Here there are polynomially many intervals. As a finite check, the 24 singleton smaller factors actually present at \(p=31397\) capture \(>0.88341N\). These examples contradict the unrestricted **weighted upper estimate**. They concern intervals containing actual primes. [Typical-start calculation](b1_30_factorable_richert.md)
* Omitting the \(P\) term would infer an escaped-semiprime lower bound from the combined lower \(P+W_m\) alone. That inference fails for abstract nonnegative counts with \(P=N,\ W_m=0\). This tests the scalar implication only. Ordinary prime-free interiors and actual square-root windows are tested separately below.

## Gate 0

For each \(8\le m\le240\), choose the actual prime immediately before \(m^3\) or \(\binom m3\), respectively. All 466 prescribed anchors lie both in the full window and in the genuinely prime-free gap interior starting there. Separately evaluate all nine designated prime starts \(7,23,113,1327,31397,370261,492113,1357201,2010733\), choosing the anchor nearest the full-window midpoint and freezing it for the interior check. Every site is factored. Inclusive proper-divisor bands use integer comparisons. Every generated algebraic divisor is checked against the actual site's factorization. The limiting escape predicate is \((P+W_{\rm escape})\log p/L>0.48621\) at \(L=H\) or \(L=p^+-p-1\), omitting the asymptotic error. Tests of \(W\) use zero decision tolerance and rational enclosures of width \(<10^{-17}\). [Reproduction script](b3_05_cubic_scales.py)

| Starts and construction | Width | Windows | Identity-certified sites | Marked semiprimes escaping the liberal rule | Windows with an escaped composite | Escape predicate failures |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Nine records, cubic | Full | 9 | 39 | 222 | 5 | 1 |
| Same | Interior | 9 | 15 | 14 | 4 | 9 |
| Nine records, tetrahedral | Full | 9 | 31 | 50 | 4 | 1 |
| Same | Interior | 9 | 13 | 7 | 3 | 9 |
| Prime before each cube | Full | 233 | 3,603 | 18,271 | 219 | 0 |
| Same | Interior | 233 | 989 | 118 | 84 | 231 |
| Prime before each tetrahedral number | Full | 233 | 4,595 | 1,647 | 145 | 1 |
| Same | Interior | 233 | 1,294 | 34 | 28 | 219 |

All full windows contained genuine primes. The cubic and tetrahedral anchored full samples contained 69,430 and 31,437 marked semiprimes respectively. The unpadded per-bin predicate \(W_{\rm bin}(\log p)^2/L\le128\log 2\) had zero failures across 4,383 occupied-bin entries in the table, including repeated starts across samples. At these heights the numerical required total bin count is below one, so the composite escapes and cropped-lattice checks provide more discrimination.

At the nine records the program also tested (2) directly on 2,432 choices of crop and coordinate congruences \(e,f\in\{1,2,3,5\}\), including 496 empty open-left crops and 1,024 crops containing exactly one integer coordinate. Full enumeration of divisor pairs agreed with the switched multiple counts in all cases. As a finite diagnostic, take the sum of the four displayed terms in (2), with cube-root term rounded up and coefficient exactly one. All comparison signs were decided in rational arithmetic. There were zero exceedances, and the greatest upper ratio was \(0.671764\) rounded up, at \(p=1357201,\ Q=9.5,\ U=10,\ e=5,\ f=1\). The uniform paper bound has an implied constant.

**Decision.** Retire complete-cover searches based solely on cubic shifts, tetrahedral shifts or a subpower number of factor intervals of vanishing normalized log-width. A construction can clear this gate by certifying genuinely different factor scales, or by independently certifying the marked semiprime sites beyond its current ranges. The width theorem supplies a necessary condition and leaves the existence of an actual counterexample open.
