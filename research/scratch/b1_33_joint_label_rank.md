# B1_33. Can joint shared-prime changes move terminal mass?

Yes on six of the nine record windows at the larger row cutoff. At four of those six starts, every eligible prime label fails individually but a pair succeeds. At the other three starts the frozen rows span the terminal row exactly. At the largest start, every admissible simultaneous perturbation removes less than 5.244% of the original terminal log mass. This is a finite statement about perturbing prime log weights on their genuine sites. It permits arbitrarily small positive changes and gives no positive asymptotic proportion of terminal mass that can be removed. [Verifier and certificates](b1_33_joint_label_rank.py) · [B1_32 one-label calculation](b1_32_shared_labels.py)

## The implication tested

For a record prime start \(p\), use the full integer interval \(I=(p,Y]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(Y=p+H\), \(z=\lfloor p^{1/5}\rfloor\) and \(M=\lfloor p/z\rfloor\). Choose \(K=\lfloor p^{1/4}\rfloor\) or \(K=\lfloor Y/H\rfloor\). The variable \(y_r\) changes the log weight of a prime \(z<r\le\sqrt p\) at every one of its cofactor indices \(J_r=\{j\le M:p<jr\le Y\}\). Require at least two such indices. The other available variables are log-mass changes \(x_d\) on an actual prime with exactly one multiple in the entire window and cofactor \(d\le K\). Only \(d=1\) and composite \(d\) may receive these adjustments. The starting mass on every prime label is \(\log r\).

The tested implication asserts that preserving all divisor-row totals for \(1\le k\le K\), together with the stated label restrictions and nonnegativity, forces \(x_1=0\). All changes preserve the larger partner's weight at **each** semiprime site. A shared label is too small to be its larger factor, and all single-hit cofactor primes are frozen. A score multiplying both prime weights would also respond to a change of the smaller factor.

Let \(B_{k,r}=\#\{j\in J_r:k\mid j\}\). Row conservation reads \(\sum_{k\mid d,\ d\le K}x_d=-\sum_r B_{k,r}y_r\). Finite Möbius inversion gives
\[
 C_{d,r}=\sum_{a\le K/d}\mu(a)B_{ad,r},\qquad x_d=-C_d y.
\]
These \(C\)'s have the opposite sign to the compensation columns in B1_32. Let \(F\) consist of the rows \(C_d\) at prime \(2\le d\le K\) or at any \(d\ge2\) without a single-hit label. A terminal change is possible exactly when \(C_1\) is outside the rational row span of \(F\). The matrix is integral, so a witness can be chosen integral. For any displayed direction, put \(L=\max(|y_r|,|x_d|)\) and multiply it by \(1/(4L)\). Each changed prime retains log weight at least \(\log 2-1/4>0\). The terminal log mass decreases by \((C_1 y)/(4L)\).

## Exact finite results

Each cutoff entry gives \(K\), the rational rank before and after adjoining \(C_1\), and the number of eligible one-label directions that can change the terminal. The two label-count columns apply at both cutoffs. The omitted labels have \(\sqrt p<r\le H\) and at least two hits. All 18 configurations use ordinary prime factorizations, with no density selection and no numerical tolerance.

| Start | Eligible | Omitted | Quarter cutoff, ranks, one-label successes | Boundary cutoff, ranks, one-label successes |
|---:|---:|---:|---|---|
| 7 | 1 | 1 | 1, 0→1, 1 | 2, 1→1, 0 |
| 23 | 2 | 1 | 2, 1→2, 0 | 3, 2→2, 0 |
| 113 | 3 | 3 | 3, 2→3, 0 | 6, 3→3, 0 |
| 1,327 | 9 | 3 | 6, 3→4, 1 | 19, 8→9, 1 |
| 31,397 | 36 | 13 | 13, 6→7, 0 | 89, 31→32, 0 |
| 370,261 | 106 | 30 | 24, 9→10, 12 | 305, 98→99, 0 |
| 492,113 | 120 | 43 | 26, 9→10, 7 | 351, 117→118, 0 |
| 1,357,201 | 186 | 60 | 34, 11→12, 6 | 583, 182→183, 3 |
| 2,010,733 | 216 | 80 | 37, 12→13, 6 | 709, 210→211, 0 |

The implication fails in 9/9 quarter-cutoff systems and 6/9 boundary-cutoff systems. Three quarter and four boundary cases need a joint change. For the three boundary cases where the implication holds, the exact relations are \(C_1=C_2/2\) at 7, \(C_1=2C_2-3C_3\) at 23 and \(C_1=2C_6-C_3\) at 113. The corresponding full-column-rank minors have integer determinants \(2,-1,1\).

At the largest start, \(H=2837\) and \(K=709\). Increase the log mass of 941 by \(1/4\) at its three cofactor indices 2137, 2138, 2139. Decrease the log mass of 1171 by \(1/4\) at its two indices 1718, 1719. In units of \(1/4\), the remaining changes on actual single-hit primes are

| Cofactor | 1 | 9 | 69 | 93 | 573 |
|---|---:|---:|---:|---:|---:|
| Prime label | 2,010,881 | 223,423 | 29,147 | 21,647 | 3,511 |
| Change | −1 | +1 | −1 | −1 | +1 |

Every one of the 709 divisor-row changes is zero. The terminal log mass drops by \(1/4\). The verified six-dimensional kernel of the frozen rows has support contained in just nine shared labels, namely 677, 941, 1021, 1117, 1171, 1277, 1291, 1361 and 1399. Thus 207 of the 216 eligible labels stay fixed in every permitted direction at this start.

## A terminal capacity bound on the largest window

For \(p=2{,}010{,}733\) and \(K=709\), the six verified basis vectors all satisfy the same identity. Therefore every simultaneous perturbation in this system satisfies
\[
C_1y=-y_{1171}-y_{1361}+2C_{82}y+2C_{106}y+C_{394}y.
\]
The initial masses bound the first two terms by \(\log1171\) and \(\log1361\). Since \(C_dy=-x_d\), each remaining term before its multiplier is bounded by the original mass in the corresponding single-hit pool. The complete pools are \(\{24527,24533,24547,24551\}\) at 82, \(\{18973,18979\}\) at 106 and \(\{5107\}\) at 394. This gives
\[
C_1y\le \log\big(1171\cdot1361\cdot5107\cdot
(24527\cdot24533\cdot24547\cdot24551\cdot18973\cdot18979)^2\big)<143.088 .
\]
The 188 genuine terminal primes have total log mass greater than 2728.7721. Thus less than 5.244% can be removed by this whole family of transfers in this window. The verifier certifies the ratio with outward log enclosures. This calculation permits the full initial mass of each single-hit pool to fund negative changes.

## Certificates and scope

Run `python3 -B research/scratch/b1_33_joint_label_rank.py --certificates`. For all 15 movable configurations it prints an integral direction, every compensating cofactor and actual prime, the terminal coefficient, and a feasible rational amplitude. It verifies the divisor totals directly from actual multiples, independently of the Möbius formula. It verifies each larger semiprime factor against the perturbation.

A nonzero minor modulo 65,521 certifies each rational rank lower bound. For 17 configurations the number of frozen rows or the number of distinct nonzero column directions supplies the matching upper bound. For the remaining configuration, at \(p=2{,}010{,}733\), six exact integer null vectors with linearly independent free coordinates give the upper bound \(216-6=210\). The selected minor has determinant 41,424 modulo 65,521. The reproducible output lists the row and column indices and the null vectors. The direction at that start uses two of those shared labels.

A single-hit prime is admitted whenever its window actually contains exactly one multiple, including a label at or below \(H\). The only new adjustable composite row compared with requiring \(r>H\) is 305 at \(p=370{,}261\), supported by 1217. Its displayed witness already has \(x_{305}=0\). All nine record windows contain genuine primes. The additional shared labels above \(\sqrt p\), larger cofactor cutoffs, global compatibility across starts and terminal capacity at the other starts remain outside this test.
