# B1_68. A pointwise comparison that can be measured only on composite partners

The same-row transfers in B1_67 preserve genuine counts through the common divisor level \(p^{.03}\). In the very rows where the transfer takes place, the available estimate reaches farther. Use this additional information to remove small prime powers from the signed discrepancy of B1_64. What remains is a sum over three genuine prime labels and an integer cofactor at least two. The following is an unconditional paper reduction. [Same-row countermodel](b1_67_same_row_transfer.md) · [Uniform integer-partner reference](b1_64_triple_rows.md)

## The local divisor that sees the transfer

In the smaller rectangle \(t=\log_p q\le.19,\ u=\log_p b\le.23\), put \(b\) on the distinguished side of the separated estimate and group \(qk\) on the other. The two strict inequalities for \(k\le p^\gamma\) are
\[
 u+2(t+\gamma)<1,\qquad 3u+2(t+\gamma)<3/2 .
\]
They hold for every fixed \(\gamma<.195\), and the total exponent is below \(3/4\). Thus (1) of B1_64 holds there up to any such fixed level. In particular all prime divisors through \(p^{1/6}\) can be tested individually and with arbitrary signs on their pooled counts. In the B1_67 tag band the true count of divisors on each donor cofactor is zero, and each recipient has exactly one. Every unit moved adds one to this pooled statistic. Its change is \(\gg N\) at the typical starts of the construction, violating a local bound with power-saving error. The wider finite experiment also verifies this increase exactly for all 354 units moved in full windows. This detects the countermodel without inspecting the primality of its remaining partners. [Finite transfer verification](b1_67_same_row_transfer.py)

## An explicit reference for the remaining prime powers

Keep both prime-label ranges of B1_64. Put \(D=\lfloor p^{.19}\rfloor\) for \(b\le p^{.23}\), and \(D=\lfloor p^{.02}\rfloor\) for larger \(b\). Both levels have fixed slack. For each integer partner \(c\) of \(q,b\) write
\[
 w={A(t_q,t_b,t_c)\over\log c},\qquad
 C=\log(p/(qb)),\qquad w_0={A(t,u,1-t-u)\over C}.
\]
The first expression uses the genuine logs of the factors relative to \(qbc\). Define the following explicit reference and observed nonnegative composite sum, using the von Mangoldt function \(\Lambda\):
\[
 S_0=\sum_{q,b}{H\over qb}w_0
       \left(C-1-\sum_{d\le D}{\Lambda(d)\over d}\right),\qquad
 U=\sum_{q,b,c:\,qbc\in I,\ c\ {\rm composite}}
         w\sum_{\substack{d\mid c\\d>D}}\Lambda(d).
\]
Include \(d=c\) when \(c\) itself is a composite prime power. For \(\Delta=\sum w(\log c\,1_{c\ {\rm prime}}-1)\), the identity \(\sum_{d\mid c}\Lambda(d)=\log c\) gives the exact formula
\[
 \Delta+U=\sum_{q,b,c:\,qbc\in I} w
                  \left(\log c-1-\sum_{d\mid c,\ d\le D}\Lambda(d)\right).       \tag{1}
\]
Here \(c>D\) so a prime partner has zero small-divisor contribution. Freezing \(\log c=C+O(H/p)\) and the smooth weights costs \(o(N)\) uniformly. Indeed each site has boundedly many admissible label pairs, and its sum of log divisors is at most \(\log c\). For each of the two middle-factor ranges, apply the separated floor bound to the right side, with partial summation in \(q,b\) and divisor coefficients \(\Lambda(d)/\log p\). The weights and their partial derivatives on the normalized box cost at most powers of \(\log p\). Both errors have a power saving. Hence at *every* start
\[
                   \Delta+U=S_0+o(N).                                  \tag{2}
\]
Thus a uniform \(\limsup (U-S_0)/N\le .00122\) would give the required \(.030N\) credit, alongside the separate upper trial at the same start. Both \(S_0\) and \(U\) can be computed while assigning no contribution to prime partners in the observed sum. Their individual leading scales are of order \(H\).

Higher prime powers above \(D\) are negligible even at one start. Each partner is \(\le p^{.644}\) eventually. Every fixed \(d=\ell^k\), \(k\ge2\), gives at most \(O(H/d+1)\) incidences by counting multiples of \(d\) in the original window and using bounded label multiplicity. There are \(O(\sqrt Y\log Y)\) such powers up to \(Y\), and their reciprocal tail above \(D\) is \(O(D^{-1/2}\log p)\) by dyadic summation. Since \(D\gg p^{.02}\), their weighted total is \(O((Hp^{-.01}+p^{.322})\log^2p)=o(N)\). On writing \(c=dj\) the unresolved arithmetic term is therefore precisely the positive sum, up to \(o(N)\), over **prime** \(d>D\) and integer \(j\ge2\), with weight \(w\log d\) and \(p<qbdj\le p+H\).

The next test is to split this last sum by \(j\) and locate the signed excess relative to a reciprocal reference for the same range. A useful estimate must save on that excess at the actual start while controlling the complementary ranges. In particular, applying absolute errors separately to each \((q,b)\) in the upper band already spends more than the available margin. On the construction side the last genuine prime tested after \(30030^3\) had 29 intervening composites against 10,407,898 required at that height. No new height-bounded construction supported a larger search in these waves. [Row obstruction](b1_64_triple_rows.md) · [Genuine construction and exact height test](b3_09_polynomial_templates.md)

## Finite gate on the composite excess

The 141 full windows contain 37,077 integer-partner incidences, including 33,238 composite partners. For each partner the verifier factors the integer, independently tests small prime-power divisibility, and checks every coefficient of \(\log\ell\) in (1). It repeats the test on each strictly prime-free interior with its actual length replacing \(H\). Thirty starts have no eligible prime-label pairs, hence zero observed and reference sums. Of the remaining 111 full windows, 64 pass the upper trial, 64 pass the direct signed trial, and 54 pass both. [Verifier and exact failure lists with `--failures`](b1_68_partner_powers.py)

| Predicate at tolerance \(.00122N\) | Full windows passing | Short interiors passing |
| --- | ---: | ---: |
| \(U-S_0\le .00122N\) | 94/141 | 101/141 |
| \(\Delta\ge-.00122N\) | 94/141 | 88/141 |
| Both | 84/141 | 84/141 |
| \(\lvert\Delta+U-S_0\rvert\le.00122N\) | 60/141 | 30/141 |

Among the nine required record starts, the full-window upper trial failed at 1,357,201 and 2,010,733. The direct trial failed at 31,397 and 2,010,733. At \(p=9{,}000{,}000{,}001\) the two integer divisor cutoffs are 77 and 1, the normalized composite sum is 0.2797898417, and its reference is 0.2805909117. The direct signed score is \(-.0000378798\), while \((\Delta+U-S_0)/N=-.0008389498\). On the length-41 interior the composite excess is \(-.1867264031N\) and the direct score is \(-.0087922946N\). All score enclosures have width below \(10^{-15}\).

There are 108 composite prime-power partners in the full panel. Dropping every higher prime power from the finite composite sum would give 138 passes, compared with 94 for its defined value. The limiting estimate that discards these terms has no certified onset. Finite tests must keep them when evaluating (1).
