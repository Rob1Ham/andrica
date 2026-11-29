# B3_02. How much of an Andrica window can nearby square centers cover?

Let \(p\) be a prime, \(H=1+\lfloor2\sqrt p\rfloor\), \(Y=p+H\), \(I=(p,Y]\), and \(N=H/\log p\). Give a proposed counterexample construction credit for **every** site divisible by a prime at most \(p^{117/800}\), and for **every** proper factorization \(n=qr\) with \(p^{19/40}\le q\le r\). Factors may be composite. Write \(E\) for the number of *sites* left over. The following unconditional paper bounds apply at every sufficiently large prime start, without any assumption about its distance from a square.

| Input for the number of rough sites | Lower bound for \(\liminf E/N\) |
|---|---:|
| Ordinary dimension-one linear sieve | \(4\log(283/117)-16/5=0.33309185\ldots\) |
| B1_24 box-sieve deduction at level \(p^{0.585}\) | \((20/3)e^{-\gamma}-16/5=0.54306322\ldots\) |

These apply, in particular, to the simultaneous use of every integer Fermat center \(m\le p^{21/40}/2\). Indeed \(n=m^2-j^2\) with \(m-j\ge2\), \(j\ge0\), gives \(r=m+j<2m\) and \(q=n/r>p^{19/40}\). Crediting all balanced proper factorizations also includes even sites whose factors have opposite parity. For large \(p\) the initial sieve already credits every even site. An escaped odd site may still be composite with a more distant center. No effective starting height or lower bound for the number of escaped primes follows.

The earlier Fermat experiment measured coverage at \(2m\le2.5\lfloor\sqrt p\rfloor\). The earlier analytic count bounded semiprimes at \(q>p^{0.499}\). Here the count covers arbitrary rough factor pairs through a wider band, after giving the construction a growing initial sieve. The CRT test for complete assigned prime covers addressed the height of a residue representative separately. [Prior experiments and related theorems](../WHITEBOARD.md) · [CRT height test](b3_01_cover_height.md)

## A geometric test before sieving

An integral difference of squares never represents \(2\bmod4\). For odd \(n\), every divisor pair \(2\le q\le r\), \(qr=n\), gives the integer center \((q+r)/2\). Its smallest possible center uses the largest divisor \(q\le\sqrt n\), since \(q+n/q\) decreases up to \(\sqrt n\). The pair \(1,n\) would also represent a prime and is excluded.

For fixed \(j\ge0\) there is at most one integer \(m\) with \(p+j^2<m^2\le Y+j^2\). Indeed \(H<2\sqrt p+1\) gives \(\sqrt{Y+j^2}-\sqrt{p+j^2}<1\). For \(m\le M\) the only possible indices satisfy \(0\le j\le\lfloor\sqrt{M^2-p-1}\rfloor\), if \(M^2>p\). For odd \(p\), covering the \(\lfloor H/2\rfloor\) odd sites by these centers alone, even with all evens credited, requires at least that many available \(j\). Consequently such a cover needs \(M/\sqrt p\ge\sqrt2-o(1)\). This count includes the square \(j=0\) and all admissible centers. The sieve argument below treats much larger \(M\) and gives small primes credit on the odd sites.

## Count the rough sites

Put \(d=117/800\), \(z=p^d\), and let \(S\) count \(n\in I\) with least prime factor \(P^-(n)>z\). The interval has exactly \(H/\ell+O(1)\) multiples of each squarefree \(\ell\). At any fixed level \(D=Y^{1/2-\epsilon}\) their summed absolute error is \(O(D)=o(H/\log^{100}p)\). The local density is \(1/\ell\) and Mertens' product gives \(V(z)\sim e^{-\gamma}/\log z\). Apply the usual linear lower sieve with \(s=\log D/\log z\). For \(2\le s\le4\) its lower function is \(f(s)=2e^\gamma\log(s-1)/s\). Sending \(p\to\infty\) first and then \(\epsilon\downarrow0\) yields \(s\to400/117\) and
\[
\liminf S/N\ \ge\ 4\log(283/117).
\]
Using a strict prime cutoff at \(\lfloor z\rfloor\) changes at most \(O(H/\lfloor z\rfloor+1)=o(N)\) sites. [Matomäki and Zuniga Alterman, Definition 2.4, equation (5), and Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3)

An alternative input from the repository is \(\liminf S/N\ge (39/40)e^{-\gamma}/d=(20/3)e^{-\gamma}\). Its paper deduction splits the prime product at a small fixed power and uses sieve levels \(p^{0.0005}\) and \(p^{0.585}\). In the normalized lower product \(U_sL_h-(U_s-L_s)U_h\), the lower and upper factors at the first level approach one as its cutoff exponent tends to zero. At the second level the limiting box argument is \(0.585/d=4\), with lower and upper barriers \(39/40,41/40\). The discrepancy costs \(O(H/\log^2p)=o(N)\). First take the large-start limit at fixed mesh and cutoff, then send the mesh and errors to zero and use \(V(z)\log p\to e^{-\gamma}/d\). The first row above works independently of this stronger input. [Canonical product assembly](../../Andrica/UnconditionalP2AndricaWindow.lean) · [Sieve barriers](../../Andrica/LinearSieveBarriers.lean) · [Discrepancy assembly](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean)

## Bound the rough factor-pair incidences

Let \(\eta=1/40\). Count all pairs \(p^{1/2-\eta}\le q\le\sqrt Y\), \(p<qr\le Y\), whose product is \(z\)-rough. Dropping \(q\le r\) gives an upper bound \(B\) for the marked incidences. A site may have several factorizations. Choose \(R=p^\rho\) with \(0<\rho<1/8<d\) fixed, and split the \(q\)-range into \(O(\log p)\) dyadic pieces \(Q<q\le U\le2Q\). The first endpoint \(p^{19/40}\) cannot be an integer for prime \(p\).

**Lattice count.** Given positive \(a,b\) with \(ab\le R^2\), impose \(a\mid q,b\mid r\) in one piece. Set \(X=p/(ab)\), \(h=H/(ab)\), \(v=Q/a\), \(w=U/a\). The main term is the exact area \(h\log(w/v)\). The absolute error is
\[
O\!\left(X^{1/3}+1+h/v+hv/X\right).
\]
Here is a derivation uniform in \(a,b,Q,U\). For a subinterval of \([L,2L]\) with \(L\ll\sqrt X\), sums of the centered sawtooth at \(X/k\) are \(O(1+X^{1/3})\). If \(L\le X^{1/3}\), count terms. Otherwise apply Erdős–Turán to the fractional parts with cutoff \(J\asymp L/X^{1/3}\). The second derivative of \(jX/t\) has size \(jX/L^3\). The second derivative test followed by summation with weights \(1/j\) bounds the discrepancy by a constant times
\[
L/J+(X/L)^{1/2}\sqrt J+L^{3/2}/\sqrt X \ll X^{1/3}.
\]
Integrating the discrepancy controls the centered sawtooth, including integer endpoints. The same estimate holds with \(X+h\) in place of \(X\). [Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

If \(v\le\sqrt X\), sum over \(i=q/a\). The difference of floors consists of \(h/i\) and two sawtooth terms. Replacing the sum of \(h/i\) by its integral costs \(O(h/v)\). If \(v>\sqrt X\), sum over \(k=r/b\asymp X/v\ll\sqrt X\). The interval for \(i\) is \((v,w]\cap(X/k,(X+h)/k]\). When both active endpoints are reciprocal, the sawtooth estimates apply on a bounded number of dyadic subintervals. A constant endpoint can be active only in the strips \([X/v,(X+h)/v]\) and \([X/w,(X+h)/w]\). They contain \(O(1+h/v)\) integers, each with bounded floor discrepancy. The real intersection width is piecewise monotone on a bounded number of pieces. Its maximum is \(O(hv/X)\), so replacing its sum by the area costs \(O(hv/X)\). In our range \(h/v=H/(bQ)\ll p^\eta\) and \(hv/X=HQ/(ap)\ll1\).

**Selberg weights.** Index divisors by coordinatewise squarefree pairs \(D=(d_1,d_2)\) of norm \(|D|=d_1d_2\le R\). Products, common divisors, least common multiples, \(\phi\) and \(\mu\) act coordinatewise. A rational prime in both coordinates supplies two labels. The square \((\sum_{D\mid(q,r)}\lambda_D)^2\), with \(\lambda_{(1,1)}=1\), gives one on *every* \(z\)-rough pair because its coordinates have no prime divisor \(\le R\). It is nonnegative everywhere else.

The quadratic form multiplying the unrestricted area is \(\sum_{D,E}\lambda_D\lambda_E/|[D,E]|\). Expanding the common divisor in its numerator diagonalizes it as \(\sum_I\phi(I)y_I^2\), where \(y_I=\sum_{D:I\mid D}\lambda_D/|D|\). Möbius inversion gives \(\sum_I\mu(I)y_I=1\). Equality in Cauchy–Schwarz with \(y_I=\mu(I)/(\phi(I)G)\) therefore makes the form \(1/G\), where
\[
G=\sum_{ij\le R}\frac{\mu^2(i)\mu^2(j)}{\phi(i)\phi(j)}
 \ge \sum_{uv\le R}\frac1{uv}
 \ge \tfrac12\log^2R-O(\log R).
\]
For the first inequality group the latter sum by coordinatewise radicals. The unrestricted sum of reciprocals of positive integers with fixed radical \(i\) is \(1/\phi(i)\). Inverting the minimizing weights gives \(\lambda_D=\mu(D)|D|G_D(R/|D|)/(\phi(D)G)\), where \(G_D\) omits labels shared with \(D\). To see \(|\lambda_D|\le1\), adjoin every subset of \(D\) to each disjoint label set in \(G_D\). Their distinct contributions to \(G\) have total weight \((|D|/\phi(D))G_D(R/|D|)\).

The combined coefficient of each coordinatewise least common multiple \((a,b)\) is at most \(\tau(a)^2\tau(b)^2=p^{o(1)}\) in absolute value. Its norm satisfies \(ab\le R^2\). Summing \(X^{1/3}\) costs at most \(p^{1/3+o(1)}R^{4/3}\) since \(\sum_{ab\le R^2}(ab)^{-1/3}\le R^{4/3+o(1)}\). The other lattice errors and all dyadic pieces give the combined bound
\[
p^{o(1)}\{p^{1/3}R^{4/3}+R^2(1+p^\eta)\}=o(H/\log p).
\]
The unrestricted areas telescope to \(H\log(\sqrt Y/p^{1/2-\eta})=(\eta\log p+o(1))H\). Therefore \(\limsup B/N\le 2\eta/\rho^2\) for every fixed \(\rho<1/8\). Taking the infimum gives \(128\eta=16/5\). Now \(E\ge S-B\), proving both bounds in the table. This adapts the B1_18 factor-coordinate argument. Roughness of both coordinates justifies its extension to composite factors.

## Finite gates at the actual height

The [standard-library verifier](b3_02_fermat_centers.py) factors every integer tested. The nine record rows also enumerate centers and offsets independently for the first experiment, and divisor pairs independently for the second. The gap column \(g\) is the computed difference from \(p\) to the next prime. The interior has exactly \(g-1\) sites. A full Andrica window has \(H\) sites.

**Nearby centers after the proper \(2,3,5\) sieve.** Put \(s=\lfloor\sqrt p\rfloor\). Columns \(A,B\) count escaped *composites* in the full window with center ceilings \(s+\lfloor\sqrt s\rfloor,2s\), respectively. Column \(C\) counts escaped composites in the prime-free interior at ceiling \(2s\). The next two columns give the exact minimum number of extra prime labels covering \(C\) and the lower bound supplied by its sites with least prime factor \(>g-1\). The last column is the smallest center ceiling covering the whole interior after \(2,3,5\), with no additional prime labels. Zero means the initial three primes already suffice.

| \(p\) | \(H\) | \(g\) | Full primes | \(A\) | \(B\) | \(C\) | Extra labels | Private-site lower bound | Smallest ceiling |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 23 | 10 | 6 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 113 | 22 | 14 | 2 | 0 | 0 | 0 | 0 | 0 | 12 |
| 1,327 | 73 | 34 | 5 | 11 | 4 | 2 | 1 | 0 | 100 |
| 31,397 | 355 | 72 | 30 | 57 | 36 | 7 | 6 | 0 | 2,250 |
| 370,261 | 1,217 | 112 | 87 | 215 | 138 | 11 | 10 | 0 | 26,455 |
| 492,113 | 1,404 | 114 | 98 | 251 | 150 | 13 | 11 | 2 | 35,160 |
| 1,357,201 | 2,330 | 132 | 155 | 431 | 283 | 24 | 19 | 6 | 96,949 |
| 2,010,733 | 2,837 | 148 | 188 | 523 | 341 | 21 | 17 | 4 | 143,632 |

The minimum is exact. Associate to each prime label the subset of \(C\) it hits, discard dominated subsets, choose any unhit site, and minimize recursively over the labels that cover it. At the last start a minimum cover consists of \(7,11,13,19,23,29,37,41,59,67,71,79,107,167,251,293,367\). Four of the 21 sites each require a prime label that cannot hit another interior site.

Over all 2,094 prime starts in \([1000,20000]\), the \(2s\) family leaves a composite at 2,091 full windows and 846 gap interiors. The unique next square is in the first eighth of the full window at 250 starts, and in the last eighth at 277 starts. Every one of these 527 full windows has an escaped composite. Their interiors have one at 101 and 101 starts, respectively. The remaining 1,567 starts have 1,564 full-window and 644 interior composite escapes. All full windows in both populations included primes. The two populations overlap at \(p=1327\).

**The polynomial cutoffs in the proof.** For each length \(L=H,g-1\) freeze both exponents at \(p\), count \(S\), the ordered rough incidences \(B_{\mathrm{ord}}\) with \(q\le r\), distinct marked sites, and the residual \(E\). The finite \(B_{\mathrm{ord}}\) is a lower count than the relaxed majorant \(B\) used in the proof. The three numerical predicates are \(S\log p/L\ge3.74306\), \(B_{\mathrm{ord}}\log p/L\le3.2\), and \(E\log p/L\ge0.54306\). The two decimal lower benchmarks are rounded downward. No onset is asserted by the liminf bounds.

| Population | Length | Rough lower failures | Pair upper failures | Escape lower failures | Intervals with an escaped composite |
|---|---|---:|---:|---:|---:|
| 9 records | \(H\) | 8 | 0 | 0 | 9 |
| 9 records | \(g-1\) | 8 | 0 | 0 | 9 |
| 2,094 prime starts | \(H\) | 2,092 | 0 | 0 | 2,094 |
| 2,094 prime starts | \(g-1\) | 2,094 | 0 | 650 | 1,444 |

In record order the full residual counts are \(4,8,18,31,110,298,343,494,600\), of which \(2,6,16,26,80,211,245,339,412\) are composite. Interior residual counts are \(2,4,11,14,20,25,25,29,27\), all composite. At \(p=2{,}010{,}733\) there are 648 rough full-window sites and 48 rough balanced incidences, leaving 412 composites and 188 primes. Integer powers decide the cutoffs exactly. Correctly rounded 50-digit decimal logarithms and their enclosing neighbors give fixed-point log intervals of width \(10^{-18}\). Every normalized comparison interval has width below \(10^{-15}\), and every comparison sign is determined. Run the verifier from the repository root with the command below.

~~~sh
python3 -B research/scratch/b3_02_fermat_centers.py
~~~

## What a surviving construction must supply

If a full window were empty, every one of its \(E\) remaining sites would have a least prime factor in the open band \(p^{117/800}<\ell<p^{19/40}\). Let \(\mathcal L\) consist of the distinct such least factors. Each can hit only the offsets \(i\equiv-p\pmod\ell\), at most \(H/\ell+1\) of them. Since \(|\mathcal L|\le p^{19/40}=o(N)\), the escape bound requires
\[
\sum_{\ell\in\mathcal L}\frac1\ell\ \ge\ \frac{c-o(1)}{\log p},
\qquad
|\mathcal L|\ \ge\ (c-o(1))\frac{p^{117/800}}{\log p},
\]
where \(c\) is either exact lower coefficient in the opening table. Many prime labels are available in this band. These necessary conditions alone do not rule out their simultaneous alignment.

A further counterexample test should take a proposed prime start and its actual \(H\), compute the polynomial residual, and measure which of its sites can be hit simultaneously by the proposed medium prime labels at their forced residues. The exact minimum-cover calculation above provides a finite benchmark on *genuinely prime-free* interiors. A candidate needs proper factors at every site of the *full* window and a construction explaining how it keeps the starting height small. The present argument rules out relying solely on the union of the stated Fermat centers and small prime labels for arbitrarily large starts.
