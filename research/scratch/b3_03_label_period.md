# B3_03. How large must the period of a genuine prime-label cover be?

Write \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\). A *proper prime-label cover* assigns to each site \(n\in I\) a prime \(q<n\) dividing \(n\). Its period \(M\) is the product of all distinct assigned labels. Consider any sequence of such covers at prime starts \(p\to\infty\). Each would be a counterexample to Andrica.

The ordinary linear sieve gives \(\liminf\log\log M/\log p\ge1/4\). A separate estimate for the distribution of cofactors raises the exponent to **at least \(0.29430203\)** using the same ordinary sieve baseline. With the repository's stronger fixed-cutoff rough count, the resulting exponent lies at **\(v_* = 0.299954475\ldots\)** in the lower bound \(\liminf\log\log M/\log p\ge v_*\). Both improvements are unconditional paper deductions. These are necessary growth rates along a hypothetical sequence. A CRT construction can have a very large period and still have one small positive representative. No upper bound excluding that possibility or effective starting threshold is obtained.

## From rough sites to a period bound

For \(0<v<1/2\), let \(S_v\) count sites with least prime \(>p^v\). Every selected label on these sites exceeds \(p^v\). One label hits at most \(H/p^v+1\) sites, as all its offsets belong to one residue class. If \(\liminf S_v/N\ge c_v>0\), the cover therefore satisfies
\[
\log M\ \ge\ (v c_v-o(1))p^v.
\]
The ordinary dimension-one lower sieve on \(I\) gives \(c_v=e^{-\gamma}f(1/(2v))/v>0\) for every fixed \(0<v<1/4\). Indeed the number of multiples of a squarefree \(e\) is \(H/e+O(1)\), with total absolute error \(o(N/\log^{99}p)\) up to \(D=(p+H)^{1/2-\epsilon}\) for fixed \(\epsilon>0\). Take \(p\to\infty\), then \(\epsilon\downarrow0\). Taking the supremum over fixed \(v<1/4\) establishes the first bound, without a positive coefficient at \(v=1/4\). [Matomäki and Zuniga Alterman, §2.3 and Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3)

For \(1/6<v<1/2\) there is another logarithmic factor in the period cost. If \(q>p^v\) labels a rough site \(qk\), then \(k\) is also \(p^v\)-rough. All its possible values lie in an interval that can be enlarged to \(L=\lceil H/p^v\rceil+1\) consecutive integers. Apply the ordinary linear upper sieve to this interval at level \(D=L^{1-\epsilon}\), sifting up to \(D^{1/2}\le p^v\). The local counts are \(L/e+O(1)\) uniformly in the starting point, so its errors are \(O(D)\). The upper function \(F(2)=e^\gamma\) and Mertens give at most \((2/(1-\epsilon)+o(1))L/\log L\) possible \(k\). Send \(\epsilon\downarrow0\). Writing \(C_v=2/(1/2-v)\), each label covers at most \((C_v+o(1))H/(p^v\log p)\) rough sites, uniformly in \(q\). Thus
\[
\#\{q\mid M:q>p^v\}\ \ge\ (c_v/C_v-o(1))p^v,\qquad
\log M\ \ge\ (v c_v/C_v-o(1))p^v\log p .
\]
This uses any assigned proper prime divisor. It does not require the least prime to be the assigned one. [Linear upper sieve and its initial values](https://arxiv.org/html/2405.19063v3#S2.SS3)

## Which cutoff does the canonical level actually support?

The public discrepancy theorem at level \(D_h=p^{0.585}\) quantifies over a mesh and a small-prime cutoff, then sets \(z=\lfloor D_h^{1/4}\rfloor\) inside its conclusion. Its three sums use specified product-sieve weights. Its statement supplies no generic absolute level of distribution for all divisors up to \(p^{0.585}\) and no variable \(z\). Independently, for \(2\le s\le4\) its box lower barrier is \((M_0\log(s-1)-\Delta)/s\), with \(3.59139\le M_0\le3.59140\), \(0.04554\le\Delta\le0.04556\). If this same barrier were available for a variable \(s=0.585/v\), it would reach zero at \(v=0.585/(1+\exp(\Delta/M_0))\in(0.29064,0.29066)\). Substituting \(v=0.2925\) directly into this barrier cannot prove positivity. [Discrepancy theorem](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean) · [Definition and bounds on the canonical barrier](../../Andrica/LinearSieveBarriers.lean)

The actual fixed-cutoff result used below is
\(\liminf S_d/N\ge C_0=(20/3)e^{-\gamma}\), \(d=117/800\).
At large level the sieve argument tends to four as the mesh tends to zero. The lower and upper normalized barriers there are \(39/40,41/40\). At small level \(p^{0.0005}\), the small cutoff exponent can be chosen sufficiently tiny that both normalized factors tend to one. In the lower split \(U_sL_h-(U_s-L_s)U_h\) this gives \(39/40\), multiplying the Mertens product. The combined error is at most \(3H/\log^2p\). First take the large-\(p\) limit at each fixed mesh and cutoff. Then reduce the fixed tolerances and use \(V(p^d)\log p\to e^{-\gamma}/d\). Switching from a strict floored cutoff costs \(O(H/\lfloor p^d\rfloor+1)=o(N)\). The alternate route starting at \(d=1/8\) below uses only the ordinary lower sieve for its initial rough count. [Canonical product assembly](../../Andrica/UnconditionalP2AndricaWindow.lean) · [Box main-term bounds](../../Andrica/BoxRoughMainTermAsymptotics.lean)

## Remove an interval of possible least prime factors

For a site lost on increasing the cutoff from \(p^d\) to \(p^v\), write \(n=qk\) with \(q=P^-(n)\), \(p^d<q\le p^v\), \(P^-(k)\ge q\). There is one such least prime even when it divides \(n\) repeatedly. Partition the interval of exponents into fixed narrow slabs \([a,b]\). On each slab pool the nonnegative sequence \(w(k)=\sum_{p^a<q\le p^b,\ q\ {\rm prime}}1_I(qk)\). Its size parameter is \(H\sum_q1/q\), its density on multiples of \(e\) is \(1/e\), and sifting its cofactors at \(p^a\) gives an upper bound for the lost sites.

For \(1/8\le t=\log_p q\le3/10\), a permissible level for these pooled cofactors is any fixed power below
\[
A(t)=
\begin{cases}
(1-t)/2,&t\le1/4,\\
3/4-3t/2,&1/4\le t\le3/10 .
\end{cases}
\]
To check this assertion, put \(q\asymp p^t,\ e\asymp p^u,\ \beta=t+u\) in each dyadic block. The sign of the pooled multiple-count discrepancy is a coefficient on \(e\) alone, so it controls the sum of *absolute* errors after pooling \(q\). The prime indicator and the dyadic truncations are separate coefficients. For \(\beta<1/2\) with a fixed margin the \(O(1)\) individual floor error suffices. For the other blocks approximate the two endpoint sawtooths by Vaaler polynomials to frequency \(J\asymp p^\xi\max(1,p^\beta/H)\). For a frequency block \(h\asymp K\), apply Robert–Sargos to \(e(hx/(qe))\) with \(q\) distinguished, \(p\le x\le p+H\). Here \(e(\theta)=\exp(2\pi i\theta)\). Its four normalized factors are
\[
\left(\frac{Kp^{1-\beta}}{Kp^{u+2t}}\right)^{1/4},\quad
(Kp^u)^{-1/4},\quad p^{-t/2},\quad (Kp^{1-\beta})^{-1/2}.
\]
The positive Fejér errors have constant contribution \(O(p^\beta/J)\) and nonconstant coefficients \(O(1/J)\). For the principal Fourier terms use the smaller of the endpoint bound with weight \(O(1/K)\) and the integrated derivative bound with weight \(O(H/p^\beta)\). The derivative's reciprocal \(1/(qe)\) separates between the two variables. Thus small \(K\) gain \(K H/p^\beta\) where needed. Relative to \(p^{1/2}\), the four worst exponents at \(\beta\ge1/2\) are
\[
(2\beta-1-t)/4,\quad(2\beta-3/2+t)/4,\quad
\beta-1/2-t/2,\quad \beta-3/4
\]
up to \(O(\xi+\epsilon)\). All are negative in the interior \(2\beta-1<t<3/2-2\beta,\ \beta<3/4\). Solving these inequalities gives \(u<A(t)\). The strict estimates continue to a neighborhood below \(\beta=1/2\), meeting the elementary range. Choosing \(\xi,\epsilon\) sufficiently small on closed exponent ranges absorbs dyadic logarithms and gives power saving against \(H\). This establishes the needed pooled level, separately from the box-sieve discrepancy. [Robert and Sargos, Theorem 1, equation (1.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf)

Use a constant level exponent below \(\min_{[a,b]}A(t)\) and cap it at \(3a\). One may lower the sifting cutoff to the square root of the level if necessary. The limiting upper-sieve argument is now in \([2,3]\), where \(F(s)=2e^\gamma/s\). Mertens and prime partial summation give the following upper debit after taking the large-\(p\) limit, refining the slabs, and sending the level loss to zero.
\[
\limsup (S_d-S_v)/N\ \le\ \int_d^v\frac{2\,dt}{t\min(3t,A(t))}.
\]
The upper bound allows prime, squareful and composite cofactors and counts every least-prime site. Floors and isolated prime endpoints contribute \(o(N)\). [Linear sieve upper function and Mertens normalization](https://arxiv.org/html/2405.19063v3#S2.SS3)

For \(1/4\le v\le3/10\), the last portion of the debit is \(J(v)=(8/3)\log(v/(1/2-v))\). With ordinary starting cutoff \(d=1/8\), \(S_d/N\) has liminf at least \(4\log3\). On \([1/8,1/7]\) the denominator uses \(3t\), giving debit \(2/3\). On \([1/7,1/4]\) the debit is \(4\log2\). With the box starting cutoff \(d=117/800>1/7\) the whole debit up to \(1/4\) is \(4\log(683/351)\). Thus \(\liminf S_v/N\ge K-J(v)\) on the displayed range, with either of the following constants.

| Starting count | \(K\) | \(K-J(0.2925)\) | Zero of \(K-J(v)\) |
|---|---|---:|---:|
| Ordinary at \(1/8\) | \(4\log(3/2)-2/3\) | \(0.03963822\ldots\) | \((0.29430203,0.29430204)\) |
| Fixed canonical cutoff | \((20/3)e^{-\gamma}-4\log(683/351)\) | \(0.16467314\ldots\) | \((0.29995447,0.29995448)\) |

In each row the exact zero is \(v_*=1/(2(1+\exp(-3K/8)))\). For every fixed \(v<v_*\) sufficiently near \(v_*\), the coefficient \(c_v=K-J(v)\) is positive. Taking the supremum of these *fixed* exponents proves the asserted period exponent. It gives no positive coefficient at \(v_*\) itself. The stronger expression already has \(K-J(0.3)<-0.001\). At \(v=0.299\) it still gives \(c_v>0.02119\).

## Finite gates for the burden on labels

The [verifier](b3_03_label_period.py) uses integer factorization and integer product minimization. For actual length \(L\), put \(z=\lfloor p^v\rfloor\), \(b=1+\lfloor(L-1)/(z+1)\rfloor\), \(P=\#\{\text{primes in the interval}\}\), and \(A\) equal to the greatest number of rough composites divisible by any one proper prime label. Every prime is a hole. On full windows let \(Q\) be the product of the distinct least prime factors of all rough composites. On gap interiors let \(Q\) be the *least possible product* of prime labels covering the rough composites, allowing any proper prime factor. Separately minimize the label product covering **every** site in each prime-free gap interior.

A finite exact certificate is \(A\le b\) and \(Q\ge(z+1)^{\lceil(S_v-P)/b\rceil}\). Two adversarial cases enforce its hypotheses. The singleton \(3\) after \(p=2\) has one rough prime hole and needs zero proper labels for its composite subset. The interior of the \(47\) to \(53\) gap contains \(49\) whose only prime label \(7\) occurs once, whereas \(\lfloor5/7\rfloor=0\). Both refute removing a needed boundary term.

The search minimizes products by assigning a bit mask of hit sites to each prime. A less expensive prime covering a superset dominates a later prime. On the remaining labels choose any uncovered site and recursively take the minimum of \(q\) times the optimum after removing its hit mask. A chosen label cannot recur. Every returned product was factored back through its selected labels and its coverage checked. For small instances with at most 12 original labels the verifier also enumerates all subsets, including dominated labels.

Four unpadded asymptotic predictions were tested numerically at the stated finite lengths. Their predicates, in order, are
\[
\frac{S_v\log p}L\ge c,\qquad
\frac{P\log p+b\log Q/v}L\ge c,\qquad
\frac{A\,p^v\log p}L\le C_v,\qquad
\frac{P\log p}{L}+\frac{C_v\log Q}{v p^v\log p}\ge c .
\]
The second and fourth charge the selected labels only for the rough composites. The cutoffs are frozen at the initial prime when testing the shorter \(L=g-1\), \(g=p^+-p\). Only \(L=H\) has the asymptotic proof above. The rounded lower coefficients are \(1.62186,1.08022,0.16467,0.02119\) at \(v=1/5,1/4,117/400,299/1000\). The first comes from the ordinary linear sieve at \(v=1/5\). The remaining three use the fixed canonical starting count and the cofactor debit.

At \(v=117/400\), the record results below give \(S_v\), holes, selected full-window product length in bits, and the corresponding exact minimum rough-cover product length in bits for the prime-free interior. In this table \(b,A\) refer to the interior. Bit length is \(\lfloor\log_2 Q\rfloor+1\). The verifier also prints the entire integer minimum over *all* gap sites.

| \(p\) | \(H\) | Whole \(S_v\) | Prime holes | Full bits | \(g-1\) | Gap \(S_v\) | Gap \(A,b\) | Minimum rough gap bits |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 6 | 2 | 3 | 3 | 3 | 2, 2 | 3 |
| 23 | 10 | 5 | 2 | 4 | 5 | 2 | 1, 2 | 4 |
| 113 | 22 | 7 | 2 | 9 | 13 | 4 | 2, 4 | 9 |
| 1,327 | 73 | 16 | 5 | 36 | 33 | 6 | 1, 4 | 25 |
| 31,397 | 355 | 60 | 30 | 116 | 71 | 10 | 1, 4 | 62 |
| 370,261 | 1,217 | 173 | 87 | 435 | 111 | 14 | 1, 3 | 106 |
| 492,113 | 1,404 | 194 | 98 | 544 | 113 | 11 | 1, 3 | 90 |
| 1,357,201 | 2,330 | 299 | 155 | 775 | 131 | 14 | 1, 3 | 109 |
| 2,010,733 | 2,837 | 361 | 188 | 951 | 147 | 17 | 1, 3 | 148 |

At the last start, 17 different rough-site labels are necessary even for its 147-site interior, since no proper prime factor hits two of those sites. The exact minimum product for *all* 147 composites is
\[
19380554955227953730150905790321368730139992025918305752151070 .
\]
At \(p=7\) the three-site interior needs only \(M=6\). Neither shortened gap is a full counterexample.

All four numerical predictions passed on all nine records, at both lengths and all four cutoffs. They also passed on every full window at all 2,094 prime starts in \([1000,20000]\), where every full interval had both a prime hole and a rough composite. The shortened interiors give the following failures. All exact finite label and coverage inequalities passed.

| \(v\) | Rough lower failures | Period failures | Sieved cap failures | Sieved period failures | Interiors with a rough composite | Independent subset checks of rough optimum |
|---|---:|---:|---:|---:|---:|---:|
| \(1/5\) | 1,228 | 865 | 457 | 1,085 | 1,278 | 2,039 |
| \(1/4\) | 1,262 | 1,045 | 552 | 1,218 | 1,089 | 2,083 |
| \(117/400\) | 1,167 | 1,167 | 549 | 1,167 | 927 | 2,092 |
| \(299/1000\) | 1,191 | 1,191 | 542 | 1,191 | 903 | 2,093 |

The dense and record samples overlap at \(p=1327\) and are reported separately. Full brute-force enumeration also checked the optimum covering *all* gap composites on 1,092 dense interiors and two record interiors. The four rough-optimum checks on the record interiors covered 3, 3, 4, and 4 cases. Cutoff floors and minimum products use exact integers. Sixty-digit correctly rounded decimal logarithms and outward neighbors give fixed-point bounds of width \(10^{-18}\). Exponentiating an enclosing rational interval gives the bounds for \(p^v\). The first two normalized tests have widths below \(10^{-14}\), the other two below \(10^{-12}\). All signs were decided. Rational bounds from the midpoint and trapezoid sums for Euler's constant, followed by the alternating exponential series, certify both zero brackets and all four rounded lower coefficients. Run from the repository root with the command below.

~~~sh
python3 -B research/scratch/b3_03_label_period.py
~~~

## Decision

For a family prescribing only a polynomial-size period in \(p\), the ordinary bound already precludes an unbounded sequence of proper full covers. The stronger calculation also precludes \(\log M\ll p^\beta\) for any fixed \(\beta<v_*\). The natural remaining search is for a mechanism producing a *small actual prime representative* despite a much larger period and aligning proper medium or large divisors on the rough residual. Record the representative, its actual window length, the prime holes, the chosen distinct labels, and whether minimizing their product changes the claimed height relation. Enlarging a period alone does not pass that test. [Earlier CRT height inequality](b3_01_cover_height.md) · [Fermat-center obstruction](b3_02_fermat_centers.md)

An analytic improvement to \(v=3/10\) needs a saving greater than \(J(3/10)-K=0.00101160\ldots\) in the fixed-cutoff lower count or the integrated cofactor debit. Mere refinement of the slab mesh converges to the same negative value.
