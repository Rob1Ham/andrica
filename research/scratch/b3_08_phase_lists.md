# B3_08 — How many square-root windows can use the same CRT phases?

Let \(p\in[X,2X]\) be prime, \(H=1+\lfloor2\sqrt p\rfloor\), \(I=(p,p+H]\), and \(N=H/\log p\). Permit a construction to count every site with a prime factor \(\le p^{.08}\) and every site with an integer divisor in \([p^{.498},\sqrt{p+H}]\) already covered. These rules credit genuine proper factors for sufficiently large \(p\).

For each prime \(q\) fix a menu of at most \(K\) residues modulo \(q\), common to the shell. A start may cover any other site using a proper prime factor \(q\le\sqrt{p+H}\) when \(p\bmod q\) belongs to its menu. Every start can choose its own subset of the admitted prime labels, without sharing a full assigned period. For fixed \(K\ge1\), the number of completely covered prime starts is **less than \(5.96K\)** for sufficiently large \(X\). Thus at most five can share one phase per prime. The menus may depend on \(X\) and on the candidate starts themselves. One specially designed candidate could pass. A second result below addresses an individual candidate against transplants from other starts and allows donated factors on either side of the square root.

## Demand for labels

The ordinary lower linear sieve at level \(p^{.32}\) and cutoff \(p^{.08}\) gives at least \((\log(3)/.16-o(1))N\) rough sites. The per-divisor error is at most one, the total error is negligible, and \(f(4)=e^\gamma\log(3)/2\). Remove sites admitting any factor pair with a coordinate in \([p^{.498},\sqrt{p+H}]\). Both factors of a rough site are themselves rough. On this region the two-coordinate Selberg estimate of B3_02, with a fixed radius \(p^\rho\), \(0<\rho<.08\), charges at most \((2(.002)/\rho^2+o(1))N\) pairs. Letting \(\rho\) increase to .08 gives at most \((.625+o(1))N\) sites. The proof of that estimate allows arbitrary composite coordinates and omits the coordinate-order constraint in the upper bound. The resulting demand is \((c-o(1))N\), where \(c=\log(3)/.16-.625>6.24132\). [Linear sieve and two-coordinate calculation](b3_02_fermat_centers.md)

For \(q=p^t\) in the remaining band, \(.08<t<.498\), the other factor is \(p^{.08}\)-rough in an interval of length \(H/q\). A one-dimensional Selberg upper sieve with radius \(R=p^{\min(.08,(.5-t)/2)-\epsilon}\) bounds its count by \((A(t)+O(\epsilon)+o_\epsilon(1))N/q\), where
\[
A(t)=\frac{2}{\min(.16,.5-t)}.
\]
Here \(0<\epsilon<.0005\) is fixed, and the implied constant is uniform over the closed exponent range. The ordinary Selberg bound has main term at most \((H/q)/\log R\), by \(G(R)=\sum_{d\le R}\mu^2(d)/\varphi(d)\ge\sum_{n\le R}1/n\). Grouping \(n\le R\) by its radical proves that inequality. The remainder is \(O(R^2p^{o(1)})=o((H/q)/\log p)\) uniformly. The bound includes both possible coordinate orders.

Set \(w(q)=A(\log q/\log X)/q\) on the union of the shell's eligible bands. Moving the logarithmic denominator from \(\log p\) to \(\log X\) costs \(O(1/\log X)\) in \(A\), since the range stays bounded away from .5. If \(U_p\) sites remain unhandled, the eligible admitted nodes \((q,p\bmod q)\) must supply weight at least \(c-U_p/N-o(1)\). To see the uniform little-oh, first bound \(\sum_q1/q\) on the enlarged band by Mertens, then let \(\epsilon\) tend to zero. The total available prime weight is \(B+o(1)\), where partial summation gives
\[
B=\int_{.08}^{.498} A(t)\frac{dt}{t}
=12.5\log(4.25)+4\log\frac{.498\cdot.16}{.002\cdot.34}<37.14122 .
\]

Two distinct starts share a node only if \(q\mid(p-p')\). The integer difference has magnitude at most \(X\); it has at most 12 prime divisors greater than \(X^{.08}\). The weighted intersection is \(O(X^{-.08})\), since \(A\) is bounded. For any fixed \(m\) completely covered candidates, the two-term inclusion-exclusion inequality now gives
\[
mc-\binom m2O(X^{-.08})-o_m(1)\le K(B+o(1)).
\]
Taking \(m=\lceil5.96K\rceil\) contradicts \(B/c<5.951\) for large \(X\). Merely multiplying all possible labels together would miss the freedom to select different subsets for the different starts. This bound addresses the list size even with that freedom. [Prior full-period test](b3_01_cover_height.md) · [Period growth](b3_04_factorable_sieve.md) · [Prior cofactor determinant test](b3_07_cofactor_graph.md)

## One candidate and polynomial-height donors

A donor \(u\ne p\) may supply its phase \(u\bmod q\) for every prime. Permit all sites having a factor prime \(\le p^{.30}\) for free, retain the balanced free region, and allow any other proper prime factor \(q\) when \(p\equiv u\bmod q\) for at least one donor. If \(0<|p-u|\le p^C\) for all donors and \(C\) is fixed, **\(o(p^{.30})\) donors leave at least \((0.0001366-o(1))H/\log p\) sites unhandled at this particular start**. This applies to a hypothetical failed window, in which every such site would require another composite certificate.

B3_04 at \(v=.30\) gives a rough-site count at least \((3.2\log(13/12)-o(1))N\). For the same balanced strip B3_02 now permits \(\rho\uparrow1/8\); the charge is at most \((128(.002)+o(1))N\). Their difference is \(>0.0001366N\) in the limiting coefficients. Each donor contributes at most \(C/.30\) distinct primes \(q>p^{.30}\), since their product divides \(p-u\). Each of them covers at most \((10+o(1))p^{-.30}N\) rough sites, uniformly even for \(q>\sqrt{p+H}\): enlarge the cofactor interval to length \(\lceil H/p^{.30}\rceil+1\), then apply a Selberg upper sieve of radius \(p^{.10-\epsilon}\) and let \(\epsilon\downarrow0\). The enlarged interval may include 1; the upper sieve permits this. Thus \(D\) donors cost \(O_C(Dp^{-.30})N\). Removing the balanced free region yields the easier exponent \(v\) for any fixed \(1/6<v<5/16\) directly from B3_04. The proof above retains the balanced free region. [Factorable lower sieve](b3_04_factorable_sieve.md) · [Balanced upper sieve](b3_02_fermat_centers.md)

This also treats polynomially specified covers in the following precise sense. If a proposed prime certificate for site \(p+i\) must also divide \(F(i)\) for one of \(D\) integer polynomials, it divides the integer \(F(-p)\). When \(0<|F(-p)|\le p^C\) for each polynomial, the same distinct-prime bound applies. If an expression vanishes at \(-p\), that expression could enforce no restriction at all. A template with freely chosen prime labels and phases tailored to a single candidate is outside the donor hypothesis.

## Finite test

Run the [standalone verifier](b3_08_phase_lists.py) with Python 3. For each anchor \(X\) take the first eight primes in \([X,2X]\), or all if fewer. Factor their full windows exactly; the overlapping windows reuse one segmented factorization. Donors are the first \(K=1,2\) starts, giving every phase used by an eligible prime on one of their residual composite sites. For each other start, count residual composites captured by a donated phase. Prime holes are deliberately excluded from this finite transfer predicate. Counts sum site incidences over windows. No tolerance is used. A successful non-donor can occur at finite height, as seen at \(X=23\). Each donor covers its own residual composites by construction; this supplies the single-start control.

| Shell anchor | Starts | \(K=1\) captured / residual | \(K=2\) captured / residual | Complete non-donors, \(K=1,2\) |
|---:|---:|---:|---:|---:|
| 7 | 3 | 4/7 | 2/4 | 0, 0 |
| 23 | 6 | 30/40 | 24/33 | 1, 1 |
| 113 | 8 | 90/126 | 94/109 | 0, 0 |
| 1,327 | 8 | 298/431 | 300/368 | 0, 0 |
| 31,397 | 8 | 324/1,001 | 329/860 | 0, 0 |
| 370,261 | 8 | 1,166/3,555 | 1,565/3,048 | 0, 0 |
| 492,113 | 8 | 1,817/4,110 | 1,725/3,524 | 0, 0 |
| 1,357,201 | 8 | 488/4,263 | 671/3,654 | 0, 0 |
| 2,010,733 | 8 | 1,075/5,132 | 1,456/4,398 | 0, 0 |
| 9,000,000,001 | 8 | 26,374/291,703 | 27,468/250,031 | 0, 0 |

For each of the two menu sizes the exact product of every shared prime label divides the start difference on all 242 tested pairs. All 20 first-Bonferroni checks passed. The script certifies the analytic constant comparisons using rational logarithm enclosures. These finite populations contain ordinary windows. The list bound leaves isolated representatives possible, and the donor test permits composite sites with fresh factors.

On the 73 full windows the raw demand predicate, counting all surviving sites including primes after both free credits, is tested before constructing the menus. The unpadded lower benchmark \(6.24132 N\) at exponent .08 fails 49/73 times, at every sampled start of shells 7, 23, 113, 31,397, 1,357,201, 2,010,733 and 9,000,000,001. The donor benchmark \(.0001366 N\) at exponent .30 fails 0/73 times. Rational logarithm bounds decide both with zero tolerance. Neither asymptotic inequality specifies the starting height.
