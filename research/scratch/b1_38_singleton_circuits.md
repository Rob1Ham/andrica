# B1_38. Signed transfers on actual single-hit prime labels

For each **fixed** \(0<\kappa<9/19\) there is a constant \(c_\kappa>0\) with the following property on a relative-density-one set of ordinary prime starts. One can decrease terminal prime log mass by at least \(c_\kappa H\), keep **every** divisor row through \(K=\lfloor p^\kappa\rfloor\) exactly fixed, and preserve the weight at every actual semiprime site and every proper prime cofactor. All changed proper primes occur exactly once in the full window. Each prime has one global multiplier in \([1/2,3/2]\). This is an unconditional paper deduction about reweighted ordinary data. It establishes a small positive fraction for each fixed cutoff. Full deletion, simultaneous preservation at varying cutoffs and the ordinary prime count in an isolated deficient window remain open. [Finite verifier](b1_38_singleton_circuits.py) · [Previous shared-label bound](b1_36_alternating_labels.md)

## A signed change whose visible rows cancel

Use \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(T_d=\sum_{dr\in I,\ r\ {\rm prime}}\log r\) and the B1_31 divisor rows through \(K\). All indices used here fall below its ordinary cutoff \(M=\lfloor p/\lfloor p^\gamma\rfloor\rfloor\) in the applicable ranges. Choose \(\kappa<b<9/19\) and an integer \(m\ge1\) with \(\kappa/m<b/(m+1)\). Around an exponent strictly between these two endpoints take \(m+1\) disjoint fixed prime-exponent intervals, sufficiently narrow that every product of \(m\) coordinates has exponent above \(\kappa\) and the full product has exponent below \(b\).

For a tuple of primes from the successive boxes put \(J=\prod_i q_i\). Give its divisor \(d\) with \(s\) prime factors the coefficient \(c_s=(s-1)(-1)^s\). Thus \(c_0=-1\) lowers the terminal entry, and \(c_1=0\) freezes every prime index. If \(k\le K\) divides \(J\), it fixes at most \(m-1\) coordinates because every \(J/q_i>K\). With \(t\) fixed coordinates its divisor-row coefficient is
\[
\sum_{s=t}^{m+1}\binom{m+1-t}{s-t}(s-1)(-1)^s=0 .
\]
There are at least two free coordinates, so the alternating sum kills the affine factor. Other \(k\) have no incidence. A row at \(k=J/q_i\) sees \(c_m+c_{m+1}\ne0\), showing how a larger cutoff can detect this same tuple.

## Genuine prime supply and simultaneous capacity

Work on \(X<p\le2X\), freezing the boxes on scale \(X\) with strict exponent margins. Their tuple reciprocal sum tends to \(B=\prod_i\log(u_i/\ell_i)>0\), where \(\ell_i,u_i\) are the exponent endpoints. Each family of subset products has bounded reciprocal sum by the same prime partial summation. The essential input is a **lower** bound \(T_d\ge c_0 H/d\) on almost all of that reciprocal mass, for a fixed \(c_0>0\).

Jia's theorem with \(a=1/20+\varepsilon\) supplies at least \(.005n^a/\log n\) primes in \((n,n+n^a]\), except for \(O_D(Z/\log^D Z)\) integers \(n\) on a dyadic interval of scale \(Z\), for arbitrarily large fixed \(D\). Take \(Z=X/d\), \(h=\lfloor2\sqrt X\rfloor\), \(L=\lfloor h/d\rfloor-1\), and \(x=\lfloor p/d\rfloor\). For any \(d\le X^b\) the interval of integers \((x,x+L]\) is contained in the prime-partner window. Choose \(\varepsilon\) sufficiently small for the fixed \(b\); the inequality
\[
\frac{1/2-b}{1-b}>\frac1{20}\quad\Longleftrightarrow\quad b<\frac9{19}
\]
ensures \(L\gg Z^{a+\varepsilon}\) uniformly. [Jia, *Almost all short intervals containing prime numbers*, main theorem, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1)

For all but \(O_D(Z/\log^D Z)\) possible integer \(x\) at this scale, at least \(L/4\) of the first \(\lfloor L/2\rfloor\) integer starts inside the interval are good for Jia's theorem. Indeed each bad inner start belongs to at most \(L\) of these intervals, and an exceptional outer start requires \(\gg L\) such incidences. A bounded number of dyadic ranges covers their endpoints. Each good inner interval fits inside the outer interval, and each prime can be counted at most \((4Z)^a+1\) times. Hence there are \(\gg L/\log Z\) distinct primes in the partner window, each of log mass \(\gg\log Z\). Since \(L\asymp H/d\), this proves the required lower bound with a fixed positive \(c_0\), uniformly in \(d\).

Each exceptional \(x\) has at most \(d\) preimages \(p\). Thus for each \(d\) the bad integer starts cost \(O_D(X/\log^D X)\), uniformly since \(\log Z\asymp\log X\). Multiply by \(1/d\) and sum over the subset-product family. The prime number theorem then gives average bad reciprocal mass \(O_D(\log^{1-D} X)\) over *prime* starts. Markov's inequality shows this mass is \(o(1)\) on a relative-density-one set. Intersect the finitely many subset families and the ordinary-terminal set \(T_1/H\to1\); the latter follows from the almost-all asymptotic for primes at square-root length, bracketing \(H\) on finitely many short relative shells. Independently, Guth–Maynard's Corollary 1.4 gives the stronger partner asymptotic up to any exponent below \(11/26\) by replacing \(1/20\) in the displayed calculation by \(2/15\). The earlier B1_29 argument gave the interval below \(2/5\). [Guth–Maynard, Corollary 1.4](https://arxiv.org/pdf/2405.20552#page=3) · [B1_29 absolute-error argument](b1_29_signed_model.md)

Discard every tuple touching a bad nonempty subset, **including the full vertex** \(J\). For a given bad \(d\), the reciprocal mass of its extensions is at most \(U/d\), for a fixed \(U\ge1\) bounding the product of the unused boxes’ reciprocal sums. One may take a product over all boxes of bounds at least one. The retained tuple mass is therefore \(B-o(1)\).

Give each surviving tuple scale \(\alpha H/J\), with \(0<\alpha\le\min(c_0/2,1/4)/(mU)\). For fixed \(d\), disjoint boxes determine its coordinates, so the total absolute changes at that bin are at most \(\alpha m U H/d\le T_d/2\). For \(d=1\) the total loss is at most \(\alpha U H\le H/4\) and the terminal pool has at least \(H/2\) eventually. Implement the changes by giving each actual prime at a changed bin the multiplier \(1+\Delta T_d/T_d\). Its partner prime \(r>p^{1-b}\) exceeds \(H\) eventually, so each label belongs to that one site and that one bin. Every changed proper bin is composite, so every semiprime site is untouched. The total terminal loss is \((\alpha B-o(1))H\), yielding for example \(c_\kappa=\alpha B/2\) after fixing the boxes and constants. All original row errors and proper prime-index entries remain exactly as observed. The proof gives no bound away from zero for \(c_\kappa\) as \(\kappa\) varies.

## Finite gate

Three box systems were tested on all nine record starts and 9,000,000,001. For finite acceptance the terminal mass must be at least \(H/2\), and **every** nonempty subset bin, including prime bins with coefficient zero, must have \(T_d\ge H/(2d)\) and its partners above \(H\). The verifier uses outward log intervals of width at most the number of primes in the bin times \(10^{-20}\). Every threshold comparison was resolved. Prime exponent cutoffs and row changes use integer or rational arithmetic. For retained tuples, the program checks every divisor-row sum through \(K\), the signed bin totals after overlap, the half-mass bounds, global singleton consistency and preservation of every actual semiprime. The attainable transfer uses \(\alpha=1/(4mU)\), with \(U\) formed from the actual boxes. This conservative choice is not an optimization.

| \(\kappa\) | Ranges of the distinct prime exponents | Candidate tuples | Passing tuples | Windows with transfer | Windows with no candidate |
|---:|---|---:|---:|---:|---:|
| .10 | (.11,.16], (.165,.22] | 183 | 173 | 6/10 | 4 |
| .17 | (.077,.103], (.104,.127], (.13,.16] | 15 | 12 | 3/10 | 6 |
| .252 | (.069,.073], (.083,.087], (.103,.107], (.111,.127] | 2 | 2 | 1/10 | 9 |

In record order \(7,23,113,1327,31397,370261,492113,1357201,2010733\), followed by 9,000,000,001, the passing counts are respectively \((0,0,0,0,1,4,5,7,10,146)\), \((0,0,0,0,0,1,1,0,0,10)\), and \((0,0,0,0,0,0,0,0,0,2)\). In the middle system the candidate at 1,357,201 fails the capacity threshold at \(d=105\).

At 9,000,000,001 the two above-quarter tuples are \((5,7,11,13)\) and \((5,7,11,17)\). Their coefficients by subset size are \((-1,0,1,-2,3)\). The first tuple's triple bins 385, 455, 715 and 1001 have 30, 26, 12 and 12 actual prime partners. Its full bin 5005 has two, including 1,798,207. With \(H=189737\) and \(K=322\), the two circuits together remove **exactly \(H/34034\)** while conserving all 322 divisor rows. All 8,287 original terminal primes remain present with positive modeled mass.

The program also checks the full cardinality-indexed coefficient identities for 33 coordinates at \(\kappa=.41\) and 35 coordinates at \(\kappa=.46\). The exponents are too small for even the prime 2 to fit their boxes at the largest finite test, so these are algebraic tests only. The argument for \(\kappa<9/19\) uses the cited prime-supply theorem at arbitrarily large heights. A positive lower bound at \(\kappa=9/19\) or above would need further input to this partner-count argument.

The additional prime-supply input can be stated separately. Runbo Li's November 2026 working paper states the needed lower count and power-log exceptional set for backward intervals of exponent \(1/24+\varepsilon\). If one uses its Theorem 1.1, the same counting argument takes microinterval endpoints in the upper half of the longer interval and gives \(\kappa<11/23\). The result through \(9/19\) above uses Jia's published theorem independently. Neither input sets the size of the transferable fraction close to one. [Li, Theorem 1.1](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_III.pdf#page=2) · [Version and publication status](https://www.cambridge.org/engage/coe/article-details/6ab6dc334770e67d9232ce45)

## A uniform ceiling on deletion by these circuits

Allow arbitrary squarefree top indices \(J\le p^b\), possibly from different boxes or with different numbers of prime factors. Put nonnegative amounts \(a_J\) on the signed columns defined above. Keep the requirement \(J/q>K\) for each prime \(q\mid J\) and require the modified mass at each cofactor to be nonnegative. Write \(D=\sum_J a_J\) for the amount removed from the terminal pool. Let \(\delta=b-\kappa>0\) with \(2\delta<\kappa\) and \(3\delta<1/2\). Then, uniformly over these mixtures at every integer start,
\[
\limsup_{p\to\infty}\frac D H
\le
\frac{2(1-3\delta)}{1/2-3\delta}\,
\frac{\delta^3}{2\kappa(\kappa-\delta)(\kappa-2\delta)}.
\]

To see the constraint, write \(u_q=\log q/\log p\). The condition \(J/q>K\) implies \(q\le p^\delta\), and \(U=\sum_{q\mid J}u_q>\kappa\). The sum over ordered distinct triples of the products of their weights is at least \(U(U-\delta)(U-2\delta)\). Indeed the available sum of weights after choosing one or two coordinates is at least \(U-\delta\) or \(U-2\delta\), respectively. Each circuit debits **two** units at each of its three-prime divisor bins. Thus the finite mass at these bins gives the exact necessary inequality
\[
\frac{D}{3}\kappa(\kappa-\delta)(\kappa-2\delta)
\le \sum_{s<t<v\le p^\delta\atop s,t,v\ {\rm prime}}
         u_su_tu_v\,T_{stv}.
\]
For a cofactor \(d=stv\) with exponent \(w\le3\delta\), Brun–Titchmarsh at prime-partner interval length \(H/d\) gives \(T_d\le(2(1-w)/(1/2-w)+o(1))H/d\). The logarithm of the partner is at most \((1-w)\log p+o(1)\) and the length grows at least as a fixed power. Rounding endpoints costs a uniform relative \(o(1)\). The coefficient increases with \(w\). The prime reciprocal sum \(\sum_{q\le p^\delta}u_q/q=\delta+o(1)\) and the factor \(1/6\) for unordered triples give the asserted ceiling. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

At \(\kappa=0.41\) and \(b=1/2\), the bound is \(53217/694048<0.076677\). Thus **all nonnegative mixtures of this family can remove less than \(0.077H\) eventually**, even when all top indices up to the square root are allowed. Keeping \(b=9/19\) gives less than \(0.016853H\) eventually. These amounts fall short of deleting the terminal mass at an ordinary-density start, where \(T_1/H\to1\). The upper bound allows arbitrary nonnegative final bin masses. Negative circuit coefficients or different signed column families can change the triple-bin accounting.

The independent verifier checks the two rational constants and the triple inequality on 220 exponent multisets. It evaluates the finite weighted supply at all nine required record starts and at 9,000,000,001. The first nine have no contributing triple for this small cutoff. The last has 821 incidences and a finite upper bound on \(D/H\) between 0.0011834 and 0.0011836. [Exact arithmetic and finite prime-bin audit](b1_38_triple_budget.py)

**Decision.** Park optimization over nonnegative mixtures of these circuits at cutoff exponent 0.41. For the same underlying rows, signed mixtures could replenish triple bins depleted by other columns. A useful next test must verify this replenishment and preserve the four-factor and higher-bin budgets at the same start. On the disproof side, B3_04's period constraint still calls for a small actual representative of a complete cover. [Period and starting-height requirement](b3_04_factorable_sieve.md)

There is a further restriction on **signed** combinations within any single system of disjoint exponent boxes with at least three coordinates. Fix three boxes, and sum the bin changes over all products of one prime from each of those boxes. Each circuit has exactly one such divisor of size three. Its coefficient there is \(-2\), so the total change is exactly \(-2D\), even when some \(a_J<0\). Thus \(D\le\tfrac12\sum_{d\ \mathrm{in\ these\ three\ boxes}}T_d\) for every choice of three boxes. For example, both finite four-factor circuits at 9,000,000,001 debit the same bin \(5\cdot7\cdot11=385\), which has only 30 prime partners. Changing their relative signs can shift other bins but cannot avoid this debit. A signed construction seeking substantially more room must mix different factor patterns or change the circuit coefficients, and account for the shared bins after combining all patterns.

## Cross-pattern test and the four-factor budget

Signed mixing across patterns can in fact replenish **every** triple bin. Let $J$ have $l\ge4$ distinct prime factors and require $J/(q_iq_j)>K$ for every distinct pair of factors. Put one original circuit on each $J/q_i$ and put $-(l-3)$ times the original circuit on $J$. Each component preserves the visible rows by the two-free-coordinate identity. For a divisor with $s$ prime factors the combined coefficient is $(s-1)(3-s)(-1)^s$. The coefficients at sizes zero through four are $-3,0,1,0,-3$. Thus a positive multiple of this combined direction trades terminal and four-factor mass for two-factor mass and preserves every three-factor bin. For $l>4$ it can change higher bins as well. Choosing boxes with every $(l-2)$-factor product above $K$ and $J<p^b$ is possible for each fixed $\kappa<b<9/19$ by taking $l$ sufficiently large. The same bad-bin exclusion and bounded-multiplier proof applies because the number and size of the coefficients are fixed once the boxes are chosen. It gives a positive but unspecified fraction in this family as well.

At $p=9,000,000,001$ take $\kappa=.17$, $K=49$, and the four primes 3, 17, 19 and 23. All pair products exceed 49. Scaling the combined direction by 4 removes 12 log units from each of the terminal bin and bin $22287$, and adds 4 to each of the six pair bins. The two actual primes in bin $22287$ are 403829 and 403831. The verifier checks their available log mass, all 49 row totals, every triple bin, disjoint single-hit support and multipliers in $[1/2,3/2]$. The reduced cutoff makes this an actual finite cross-pattern example. [Exact signed computation](b1_38_triple_budget.py)

At $\kappa=.41$, even this replenishment has a small uniform capacity. Consider arbitrary nonnegative mixtures of the **combined** columns, allowing all eligible top products $J\le p^b$, $b=1/2$. Their individual components may have either sign. Write $\delta=b-\kappa$. Each pair of exponents in an eligible $J$ has sum at most $\delta$, and deleting any two leaves total exponent greater than $\kappa$. For four ordered distinct coordinates, the available sum before drawing each successive coordinate is therefore bounded below by $\kappa,\kappa,\kappa,\kappa-\delta/2$, respectively. For the last step, remove the two largest of the three chosen exponents first; the smallest is at most $\delta/2$. Hence $24e_4(u)\ge\kappa^3(\kappa-\delta/2)$ for the fourth elementary symmetric sum. Each combined column debits exactly as much mass in each of its four-factor bins as it deletes from the terminal bin. All of these debits have the same sign across the combined columns.

Each possible four-prime bin has exponent at most $2\delta$. Use the preceding Brun–Titchmarsh bound with coefficient $C(2\delta)=2(1-2\delta)/(1/2-2\delta)$. Under logarithmic prime weights $u_q/q$, the limiting ordered volume of four exponents whose pair sums are at most $\delta$ is $\delta^4/8$. When the maximum is at most $\delta/2$ the volume is $(\delta/2)^4$. Otherwise choose its location and value $x$, giving $4\int_{\delta/2}^\delta(\delta-x)^3\,dx$. Prime partial summation on fixed exponent boxes yields Lebesgue volume for these weights, with boundary error tending to zero by inner and outer approximation. Divide by 24 for unordered distinct primes. For total deletion $D$ this gives
\[
\limsup D/H\le\frac{C(2\delta)\delta^4}
 {8\kappa^3(\kappa-\delta/2)}=\frac{6561}{3926816}<0.001671.
\]
At the ten tested heights $p^{.09}<8$, so four distinct primes cannot satisfy the pair-product cutoff $q_iq_j\le p^{.09}$ there. The high-cutoff ceiling comes from the argument above. The finite transfer at $K=49$ tests the cancellation mechanism under a different cutoff.

**Track decision.** Cross-pattern mixing does restore the triple bins, but the four-factor supply caps this new family far below ordinary terminal mass. Park both explicit families for full depletion. The next milestone is the independent A1_08 divisor-weighted endpoint proof. Reopen the transfer search for an arithmetic mechanism that also controls the higher bins or directly constrains a genuinely prime-deficient start.
