# B1_36. A signed bound for shared prime labels

Suppose globally consistent prime-label changes preserve divisor rows 1 and 2 up to \(o(H)\). If only shared proper prime labels change and each changes by at most its original log mass in either direction, the total terminal log mass that can be removed is at most \((1/2+o(1))H\). At the 9-billion witness the exact finite coefficients give upper bounds of \(0.236772H\) and \(0.241637H\) at the two tested cutoffs. Both signs of a label’s change are allowed. This extends the even-row obstruction for positive-only lifts to a bounded signed class; the constant 1/2 is a universal upper bound. [B1_35 model](b1_35_rough_recipients.md) · [Exact verifier](b1_36_alternating_labels.py)

## What rows 1 and 2 determine

For \(Y=p+H\), \(H=1+\lfloor2\sqrt p\rfloor\), and any integer \(M\ge1\), let \(J_r=(p/r,Y/r]\cap[1,M]\cap\mathbb N\). A change \(\delta_r\) adds the same log mass at every retained occurrence of the prime \(r\). Set \(m_r=|J_r|\), \(e_r=\#\{j\in J_r:2\mid j\}\), and \(d_r=m_r-2e_r\). The cofactor indices are consecutive. Therefore \(d_r=0\) for even \(m_r\), and for odd \(m_r\) it is +1 or −1 according as the first index is odd or even.

Let \(L=-\Delta T_1\) be the net terminal loss. The prime labels from the actual interval have the sole cofactor 1 for the starts considered. Write \(\Delta B_k=\sum_{k\mid j,\ j\le M}\Delta T_j\), with the harmonic reference fixed. Exchanging the two finite sums gives the exact signed relation
\[
 L=\sum_{r\ {\rm proper}}d_r\delta_r-\Delta B_1+2\Delta B_2 .
\]
It follows from any hypothesis implying \(|\Delta B_1|+|\Delta B_2|=o(H)\), including the B1_31 row budgets for both sets of weights. At a finite start with nonzero row changes, the displayed discrepancy must be retained. [Row definitions and applicable cutoffs](b1_31_visible_cofactor_rows.md)

For the cutoff \(z=\lfloor p^\gamma\rfloor\), \(M=\lfloor p/z\rfloor\), any label with a retained hit has \(r\ge z+1\). Whenever \(Hz\le p\), we have \(Y/(z+1)\le p/z\), so **all** full-window hits of every such prime are retained. This holds eventually for fixed \(\gamma<1/2\) and on every configuration in the table. If \(r>H/2\), there are at most two hits in the full window. A shared prime in this range therefore has \(d_r=0\). If \(r>H/3\), a shared prime with nonzero coefficient must have exactly three hits.

For a uniform bound \(|\delta_r|\le C\log r\), write \(A(p,M)=\sum_{m_r\ge2}|d_r|\log r\). The support restriction gives
\[
 \left|\sum_{m_r\ge2} d_r\delta_r\right|\le C A(p,M)\le C\vartheta(H/2).
\]
The prime number theorem gives \(\vartheta(H/2)/H\to1/2\). For every fixed \(\varepsilon>0\), even allowing either sign and keeping every prime up to \(p^{1/2-\varepsilon}\), their total contribution is \(O_C(p^{1/2-\varepsilon})=o(H)\) when \(0<\varepsilon<1/2\); the smaller ranges are immediate. On ordinary starts with \(T_1/H\to1\), shared labels alone under the unit cap cannot delete all terminal mass. Nonnegative resulting weights alone impose no upper bound on positive increments. If arbitrary proper singleton labels also change, their separate signed sum must be retained.

The cap \(C A(p,M)\) is attained for the shared *linear functional* by selecting its maximizing sign at each nonzero coefficient under the symmetric box constraint. The resulting changes need not preserve the two individual rows. As an exact check that single-hit terms matter, at \(p=113\) move \(\log17\) from terminal label 127 to the proper label 17. Its only hit is \(119=7\cdot17\). At both tested cutoffs every frozen divisor row is preserved and the terminal mass decreases with no changes at shared labels. The individual prime-cofactor entry \(T_7\) changes in this control.

## Finite gate

The verifier factors all sites in the nine record windows and at \(p=9{,}000{,}000{,}001\). It compares the signed coefficients at every occupied prime with an independent floor calculation, enumerates all primes capable of multiple hits a second way, and checks the exact row discrepancy identity with a signed perturbation \(\delta_r=(r\bmod17)-8\). The latter test verifies the linear identity for unrestricted signs; the cap itself uses the stated log bounds.

Cutoffs A and B are \((\gamma,\kappa)=(1/3,1/4)\) and \((1/12,41/100)\), with \(K=\lfloor p^\kappa\rfloor\). Each positive table entry \(b\) encloses \(A(p,M)/H\) in \([(b-1)/10^6,b/10^6]\); the zero is exact. Underlying log enclosures for both \(A/H\) and \(A/T_1\) have width below \(10^{-15}\).

| Prime start | A | B |
|---:|---:|---:|
| 7 | 115525 | 115525 |
| 23 | 0 | 69315 |
| 113 | 161607 | 193114 |
| 1,327 | 204105 | 262303 |
| 31,397 | 179787 | 225230 |
| 370,261 | 187561 | 203491 |
| 492,113 | 211218 | 237786 |
| 1,357,201 | 189609 | 213630 |
| 2,010,733 | 221619 | 239639 |
| 9,000,000,001 | 236772 | 241637 |

All 20 computed caps were below both \(H/2\) and the observed terminal mass. Row 2 belongs to the actual frozen system in 19 configurations; at \(p=7\), cutoff A has \(K=1\), so its entry measures what the extra row would give. There is no density filter or claim that the unpadded finite test holds at all heights.

At the largest start, A has 11,989 shared labels, of which 2,094 have sign +1 and 2,211 have sign −1. B has 12,298 shared labels, of which 2,159 have sign +1 and 2,290 have sign −1. Both have 1,258 nonzero coefficients above \(H/3\), each from exactly three hits. The corresponding bounds as fractions of the actual terminal mass lie in \([0.236515,0.236516]\) and \([0.241375,0.241376]\). These finite bounds and the asymptotic shared-label argument leave open transfers using proper singleton donors or larger positive multipliers, and the ordinary arithmetic of an isolated prime-deficient start.
