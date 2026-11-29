# B3_04. A factorable lower sieve for every Andrica window

For \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), put \(N=H/\log p\) and \(S_v=\#\{n\in I:P^-(n)>p^v\}\). For every fixed \(0<v<5/16\) the following is an unconditional **paper deduction** for ordinary interval counting measure:
\[
\liminf_{p\to\infty}\frac{S_v}{N}
 \ \ge\ c_v=\frac{e^{-\gamma}}{v}f\!\left(\frac{5}{8v}\right)>0.
\]
It applies to all integer starts tending to infinity, including the required prime starts. In \(5/32\le v<5/16\), the right side is \((16/5)\log(5/(8v)-1)\). Thus at \(v=3/10\) at least \((0.25613666\ldots-o(1))N\) sites have no prime factor through \(p^{3/10}\). The earlier upper-cofactor subtraction ran out of positive mass below \(v=0.30\). The new input is the *lower* linear sieve with well-factorable remainder applied to the entire interval. [Earlier deduction and its upper endpoint](b3_03_label_period.md)

Suppose now that along a sequence of prime starts every \(n\in I\) has an assigned proper prime divisor and let \(M\) be the product of distinct assigned primes. Then
\[
\liminf_{p\to\infty}\frac{\log\log M}{\log p}\ge\frac5{16}.
\]
For each fixed \(1/6<v<5/16\), more precisely \(\log M\ge(v c_v(1/2-v)/2-o(1))p^v\log p\). The coefficient \(c_v\) tends to zero at \(5/16\). The statement gives no positive coefficient there, no effective starting height, and no contradiction for an individual large period with a small actual representative. A surviving rough site can be composite.

## The exact sieve theorem being used

Fix \(0<\kappa<1/8\) and put \(D=p^{5/8-\kappa}\). In the lower application take \(\kappa\) small enough that \(p^v\le D^{1/2}\). The number of multiples of \(d\) is \(H/d+r_d\), where
\[
r_d=\left\lfloor\frac{p+H}{d}\right\rfloor-\left\lfloor\frac p d\right\rfloor-\frac Hd .
\]
The local density is \(g(d)=1/d\). Its prime product \(V(z)=\prod_{\ell<z}(1-1/\ell)\) satisfies the dimension-one Mertens ratio with relative error \(O(1/\log w)\) for \(2\le w<z\). With the extension \(\omega(\ell^a)=1\), the original theorem's prime-power sum is \(O(1/w)\).

Iwaniec's Theorem 1, equations (7)–(9), gives both upper and lower bounds for \(2\le z\le\sqrt D\) and any predetermined \(D=UV\). In the lower bound the main term is \(HV(z)(f(\log D/\log z)-O(\epsilon)-o_\epsilon(1))\). For fixed \(\epsilon>0\) the remainder is a sum of finitely many bilinear forms in \(r_{ij}\) with separately 1-bounded coefficients, supported on \(i\le U,j\le V\). The original theorem permits restricting \(ij\mid P(z)=\prod_{\ell<z}\ell\). The equivalent formulation in Lichtman's Theorem 2.10 gives at most \(\exp(\epsilon^{-3})\) well-factorable sequences for **each** sign. Definition 2.1 grants a convolution on any prescribed factorization of the *level*. It places upper size bounds on the two factors. A dyadic component can be far below either upper bound. The ensuing estimate includes all such components. [Iwaniec, Acta Arithmetica 37 (1980), Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=4) · [Lichtman, Definition 2.1 and Theorem 2.10](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=9)

## A uniform bound for each factored remainder

Choose \(U=p^{1/4}\), \(V=p^{3/8-\kappa}\). First allow all products \(ij\), with bounded separate coefficients \(a_i,b_j\). On a dyadic rectangle \(i\asymp p^s,\ j\asymp p^w\), let \(\beta=s+w\). Dyadic intervals can be cropped by setting a coefficient to zero. Constant factors at dyadic endpoints cost \(O(1/\log p)\) in the exponents. The largest \(s,w,\beta\) are \(1/4,3/8-\kappa,5/8-\kappa\). For \(\beta\ge1/2\) this gives
\[
2\beta-1-s=\beta+w-1\le-2\kappa,\qquad
2\beta-3/2+s\le-2\kappa .
\]
Both margins hold throughout the allowed rectangle. In particular the distinguished variable \(i\) need not have exponent exactly \(1/4\). When \(\beta\) is materially below \(1/2\), \(|r_{ij}|\le1\) and counting pairs suffices.

For completeness, write \(\psi(y)=\{y\}-1/2\), so \(r_{ij}=\psi(p/(ij))-\psi((p+H)/(ij))\). Approximate both sawtooths by Vaaler's polynomial up to
\(J\asymp p^\xi\max(1,p^\beta/H)\). Its coefficients are \(O(1/|h|)\), and the pointwise error is bounded by a positive Fejér kernel with coefficients \(O(1/J)\), also at integral endpoints. After taking absolute values in the Fejér error the surviving coefficients are still separate. The constant mode costs \(O(p^\beta/J)\). For \(h\asymp K\), \(1\le K\ll J\), apply Robert–Sargos Theorem 1 to the phase \(hx/(ij)\) with distinguished variable \(i\), \(x\in[p,p+H]\). Its monomial exponents are \((-1,1,-1)\) for \((i,h,j)\). The separate \(i\) coefficient and the joint \((h,j)\) coefficient are both admissible after dyadic normalization. For the endpoint Fourier polynomials one may either bound each endpoint with weight \(O(1/K)\), or integrate their difference in \(x\) to gain the weight \(O(H/p^\beta)\). Differentiation cancels \(1/h\) and \(1/(ij)\) separates. [Robert and Sargos, Theorem 1, equation (1.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

Explicitly, after removing \(Kp^\beta p^{o(1)}\), the four exponential-sum terms are bounded by
\[
p^{(1-2\beta-s)/4},\qquad
(Kp^w)^{-1/4},\qquad p^{-s/2},\qquad (Kp^{1-\beta})^{-1/2}.
\]
The arbitrarily small loss in the source is chosen after \(\kappa\). For the principal terms the frequency-block multiplier after removing \(p^\beta\) is at most \(\min(1,KH/p^\beta)\). For the Fejér terms it is \(O(K/J)\). At \(\beta\ge1/2\), terms decreasing in \(K\) therefore cost no more, up to \(p^{O(\xi)}\), than their values at \(K_0\asymp\max(1,p^\beta/H)\). This controls low frequencies; using only endpoint bounds at \(h=1\) would lose this saving. The resulting exponents **relative to \(p^{1/2}\)** are bounded by
\[
(2\beta-1-s)/4,\quad (2\beta-3/2+s)/4,\quad
\beta-1/2-s/2,\quad\beta-3/4 .
\]
The first two are at most \(-\kappa/2\), the third at most \(-\kappa\), and the fourth at most \(-1/8-\kappa\). In a sufficiently small neighborhood below \(\beta=1/2\), use \(K_0\asymp1\). Here \(s\ge\beta-3/8+\kappa\), \(w\ge\beta-1/4\), and the same four terms retain fixed strict savings by continuity. Away from this neighborhood the elementary count applies. With \(\xi\) and the theorem's arbitrarily small exponent fixed sufficiently small, all logarithmically many rectangles and frequencies together contribute \(O_\kappa(p^{1/2-\sigma})\) for some \(\sigma>0\). No cancellation in the choice of \(a_i,b_j\) was assumed.

**The squarefree smooth restriction.** The extra condition \(ij\mid P(z)\) means that both variables individually divide \(P(z)\) and \((i,j)=1\). The individual restrictions can be put in their separate coefficients. Insert \(\sum_{k\mid i,\ k\mid j}\mu(k)\) for coprimality. If \(k\le p^\nu\), use the just-proved uniform estimate with \(1_{k\mid i},1_{k\mid j}\) kept in the coefficients. This costs \(O(p^{1/2-\sigma+\nu})\). For \(k>p^\nu\), the positive contribution of the actual multiple counts is at most
\[
p^{o(1)}\sum_{p^\nu<k\le U}(H/k^2+1)
 \ll p^{o(1)}(Hp^{-\nu}+p^{1/4}).
\]
Indeed \(ij\mid n\) implies \(k^2\mid n\), and each site has \(p^{o(1)}\) representations by divisor pairs. The corresponding expected term is at most \(H(1+\log D)^2\sum_{k>p^\nu}k^{-2}\). Choose \(0<\nu<\sigma\). Both contributions have a power saving. The argument also works when some \(i,j\) are one, and it needs no cancellation across the terms of the Möbius identity.

For fixed \(\epsilon,\kappa\) the entire remainder is now \(o(H/\log p)\). Let \(p\to\infty\), then \(\epsilon\downarrow0\), then \(\kappa\downarrow0\). Mertens gives \(V(p^v)\log p\to e^{-\gamma}/v\), and continuity and positivity of \(f(s)\) for \(s>2\) yield the claimed bound. The difference between omitting or including a prime exactly at the cutoff is at most \(H/\lfloor p^v\rfloor+1=o(N)\). The formula on \(2\le s\le4\) follows by integrating \((sf(s))'=F(s-1)\) from 2 with \(uF(u)=2e^\gamma\) for \(u\le3\). [Iwaniec's linear-sieve functions and main terms](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=4)

For a hypothetical proper cover, each label assigned to a rough site is \(>p^v\). One residue class hits at most \(H/p^v+1\) sites, hence \(\log M\ge(vc_v-o(1))p^v\). Taking the supremum over fixed \(v<5/16\) gives the claimed exponent. For the additional \(\log p\) factor, each large prime label \(q\) has a \(p^v\)-rough cofactor \(n/q\) on every such site. Enlarge its cofactor interval to \(L=\lceil H/p^v\rceil+1\); for \(v>1/6\), a linear upper sieve at level \(L^{1-\epsilon}\) with cutoff \(L^{(1-\epsilon)/2}\le p^v\) bounds the number by \((2/(1/2-v)+o(1))H/(p^v\log p)\). The multiple counts have uniform \(O(1)\) errors and \(F(2)=e^\gamma\). Divide the rough lower bound by this maximum and multiply by \(v\log p\) per distinct assigned label. [Detailed period argument](b3_03_label_period.md)

## Adversarial control for discarding factorability

A uniform small error for arbitrary signs on smooth squarefree \(d\) is false, even measured in units of \(H/\log p\). Take \(D=p^{0.62}\) and \(z=p^{0.30}\). In \((D/2,D]\) there are \(\gg D\) squarefree divisors of \(P(z)\). To see this choose primes \(\ell_1\in[p^{0.18},p^{0.19}]\), \(\ell_2\in[p^{0.20},p^{0.21}]\), and squarefree \(m\) in \((D/(2\ell_1\ell_2),D/(\ell_1\ell_2)]\) coprime to both. Throughout these choices \(m\le p^{0.24}<z\). A positive proportion of the \(m\)'s are squarefree, uniformly as the smaller endpoint grows. This follows from the squarefree counting formula by Möbius inversion with \(O(\sqrt x)\) error. Removing multiples of \(\ell_1,\ell_2\) costs a vanishing proportion. The reciprocal prime sums on both fixed exponent bands tend to positive constants, and \(d=\ell_1\ell_2m\le D\) has \(O(1)\) admissible choices of each designated prime. This proves the positive lower density.

At most \(\sum_{n\in I}\tau(n)=p^{1/2+o(1)}=o(D)\) different moduli can hit. Every other modulus in the family has \(r_d=-H/d\), so \(\sum_{d\mid P(z),\,D/2<d\le D}|r_d|\gg H\). An unrestricted weight \(\operatorname{sgn}r_d\) realizes this error. The proof above would give a power saving for any fixed finite sum of its admissible well-factorable weights, and this arbitrary weight cannot satisfy that conclusion. The distinction also occurs at an actual finite start. At \(p=5273\), for the split exponents \(1/4,23/64\), the sign matrix for rows \(i=2,3\) and columns \(j=11,13\) is
\[
\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
\]
Each of the four products has just the displayed admissible factorization for that split. Indeed \(j>p^{1/4}\), \(ij>p^{23/64}\). The determinant \(-2\) rules out a single separated convolution for these four signs. The asymptotic counting argument handles fixed finite sums.

## Finite tests

The [standalone verifier](b3_04_factorable_sieve.py) evaluates the unpadded lower bound on actual *rough counts*. For each \(v\) it also charges candidate labels for the residual composites after deducting all genuine prime holes. For length \(L\), set \(P\) equal to its prime count, \(b=1+\lfloor(L-1)/(\lfloor p^v\rfloor+1)\rfloor\), and \(Q\) equal to the product of distinct chosen prime labels on the rough composites. On full windows the choice uses least primes. On the shorter prime-free interiors the program minimizes the product over all proper prime labels. It drops a label only when a cheaper one covers a superset of its sites, and branches on every surviving label that can cover a selected uncovered site. It checks \(Q\ge(\lfloor p^v\rfloor+1)^{\lceil(S_v-P)/b\rceil}\) exactly. The two normalized predicates are \(S_v\log p/L\ge c\) and \((P\log p+b\log Q/v)/L\ge c\). Their rounded lower benchmarks are certified downwards by enclosing the exact logarithm in \(c_v\).

| \(v\) | Finite \(c\) | Dense full failures, rough and period | Dense interior failures, rough and period | Dense interiors with a rough composite |
|---|---:|---:|---:|---:|
| \(0.30\) | 0.25613 | 0, 0 | 1,194, 1,194 | 900 |
| \(0.31\) | 0.05120 | 0, 0 | 1,232, 1,232 | 862 |
| \(0.3124\) | 0.002048 | 0, 0 | 1,239, 1,239 | 855 |

The dense sample consists of all 2,094 prime starts in \([1000,20000]\). Every full window had both prime holes and a rough composite at each cutoff. Each number of shortened interior failures in the table equals its count of interiors with *zero* rough sites. The theorem uses the full \(H\). There were no failures in the nine designated records for either numerical predicate or either length, for all three cutoffs. The samples overlap at \(p=1327\).

| \(p\) | \(H\) | Full \(S_{0.30}\) | Full prime holes | Residual composites | \(g-1\) | Rough interior sites | Minimum interior rough-product bits |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 6 | 2 | 4 | 3 | 3 | 3 |
| 23 | 10 | 5 | 2 | 3 | 5 | 2 | 4 |
| 113 | 22 | 7 | 2 | 5 | 13 | 4 | 9 |
| 1,327 | 73 | 16 | 5 | 11 | 33 | 6 | 25 |
| 31,397 | 355 | 60 | 30 | 30 | 71 | 10 | 62 |
| 370,261 | 1,217 | 167 | 87 | 80 | 111 | 13 | 100 |
| 492,113 | 1,404 | 190 | 98 | 92 | 113 | 11 | 90 |
| 1,357,201 | 2,330 | 295 | 155 | 140 | 131 | 14 | 109 |
| 2,010,733 | 2,837 | 354 | 188 | 166 | 147 | 16 | 141 |

Here \(g\) is the actual next-prime gap. Bit length is \(\lfloor\log_2 Q\rfloor+1\). All integer cutoffs and cover products are exact. Correctly rounded 60-digit decimal logarithms, widened to their neighbors and then enclosed in fixed-point intervals of width \(10^{-18}\), decide every normalized comparison with width below \(10^{-14}\).

**Test the factor restriction directly.** At the nine records and every 53rd dense prime starting with the first (49 distinct starts), take the top dyadic block of \(i\le p^{1/4},j\le p^{23/64}\); thus \(D=p^{39/64}\). Restrict individually to squarefree factors with largest prime \(\le\lfloor p^{0.30}\rfloor\), then set entries having \((i,j)>1\) to zero. For each resulting matrix the verifier maximizes \(|\sum a_i b_jr_{ij}|\) over **all separately 1-bounded real coefficients** on that fixed block. The maximum occurs on signs. After fixing a row sign by symmetry, enumerate the other row signs and choose each column's optimal sign. All arithmetic is rational. It independently checks the gcd/Möbius expansion for the product of the two Möbius coefficient sequences.

Of the 49 starts, 48 top blocks have both individual supports nonempty. Across those 48 blocks the program exhausts 3,021 row-sign choices. The unrestricted entrywise sign sum is strictly greater than the separated optimum on 23 blocks. The largest ratio is \(2.225699\ldots\) at \(p=2{,}010{,}733\). The literal finite comparison of the separated supremum with \(H/\log^2p\) fails on 27 of 48 blocks. The paper estimate is asymptotic with an unspecified implicit constant. These tests cover whole fixed-split boxes and allow coefficient pairs beyond the published specific sieve weights. Separately 32 of the 49 starts have a proved determinant-\(\pm2\) witness for the original single-convolution factorization, using only uniquely factored entries.

~~~sh
python3 -B research/scratch/b3_04_factorable_sieve.py
~~~

## A direct check against the earlier pooled debit

There is also a smaller improvement using only the **upper** factorable remainder. On the slab \(0.28<t\le0.29\), pool cofactors over primes \(q\asymp p^t\) and take their sieve level \(D=p^{1/3}\). Use \(i\le p^{1/4}\), \(j\le p^{1/12}\), grouping \(qj\) into the nondistinguished variable of exponent at most \(0.29+1/12<3/8\). Its pooled coefficient is bounded by the divisor function. The same strict margins and square removal apply, since \(k^2\mid ij\mid n\) whenever \(qij\mid n\). Sift at \(D^{1/2}=p^{1/6}<q\). The old cofactor level on this slab was \(A(t)=3/4-3t/2\le0.33\). Keeping the same least-prime partition, its debit saving is at least
\[
\int_{0.28}^{0.29}\frac2t\left(\frac1{A(t)}-3\right)dt
\ \ge\ \frac{2}{957}>0.0020898 .
\]
That alone covers B3_03's \(0.00101161\) deficit at \(v=0.30\). The direct lower-sieve theorem above is stronger. The earlier B1 studies used separate coefficients on the marked factor and an arbitrary sign on the entire cofactor divisor to control absolute errors after pooling. Substitution of the actual factorable sieve remainder makes the new split possible. The library already formalizes factorability of variant Rosser–Iwaniec box weights, with a fixed \(0.585\) application. This note uses the published normalized lower function and a different bilinear range, with no Lean promotion. [Earlier prime-cofactor discrepancy](b1_24_prime_deficit.md) · [Repository factorability machinery](../../Andrica/IwaniecEpsBoxDiscretization.lean)

At \(v=5/16\) the limiting sieve argument equals two and \(f(2)=0\). To advance this particular roughness exponent would require a new discrepancy estimate beyond the present \(5/8\) geometry or additional arithmetic information about which rough sites are composite. For the counterexample track the next substantive candidate still needs an actual prime representative and proper factors on a complete window.
