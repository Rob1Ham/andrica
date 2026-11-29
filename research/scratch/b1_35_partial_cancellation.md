# B1_35. How much negative Möbius weight must be retained?

Let \(U,V\) be the positive and negative cofactor masses from B1_34, normalized by the full window length \(H\). Write \(V_d\) for the portion of \(V\) with \(\Omega(j)\le d\), counting repeated prime factors. Test the two explicit bounds \(U-V_2\le0.99\) and \(U-V_3\le0.99\) at prime starts with \(P\log p/H<0.73948\). A uniform eventual bound for either would give \(\theta(I)/H\ge0.01-o(1)\) at those starts by the signed identity. All other sufficiently large starts already have a prime by the density filter. An effective onset would still have to meet the verified prefix. [Signed identity and cutoff definitions](b1_34_mobius_tail.md)

The screen covers 726,352 genuine prime starts through 11,000,000, starting at 1,000 and including the prescribed smaller record starts. Precisely 68 satisfy the density filter. The two choices of \((\gamma,\kappa)\) are A = \((1/3,1/4)\) and B = \((1/12,41/100)\). Each entry reports the number exceeding 0.99. The shortened control ends just before the next prime, uses its own length as denominator and keeps the same cofactor cutoffs. The nine record starts overlap the broader screen. [Exact screening and outward-rounded verifier](b1_35_partial_cancellation.py)

| Sample | Starts | A, through 2 | A, through 3 | B, through 2 | B, through 3 |
|---|---:|---:|---:|---:|---:|
| Full, density filter | 68 | 7 | 0 | 0 | 0 |
| Shortened, same starts | 68 | 24 | 13 | 24 | 14 |
| Full, nine records | 9 | 1 | 0 | 0 | 0 |
| Shortened, nine records | 9 | 7 | 5 | 5 | 2 |
| Full, 9,000,000,001 | 1 | 1 | 0 | 1 | 0 |
| Shortened, same start | 1 | 0 | 0 | 1 | 0 |

On the 68 full windows the maximum of \(U-V_2\) was 1.069282 (A, at 2,141) and 0.956524 (B, at 18,617), rounded to six decimals. For \(U-V_3\) it was 0.981017 (A, at 7) and 0.652616 (B, at 6,379). Both controls at the large ordinary-density start compare the same predicates outside the density filter. The prime counts and factorization classes are exact, all normalized enclosures have width below \(10^{-12}\), and the verifier rejects intervals crossing either threshold.

**Adversarial test.** At any fixed admissible pair of cutoffs, B1_35's transfer to occupied rough composite cofactors keeps all observed divisor-row sums, all proper prime-index masses, and every negative summand unchanged. The only recipient indices have \(w_K(j)=+1\). The model has zero terminal prime weight after the transfer, so its signed tail is \(1+o(1)\) and each partially cancelled upper estimate is at least \(1+o(1)\). This tests arguments using just those row data and marked incidences. Above the fourth-root cutoff these changes require different weights for different occurrences of a single prime. An arithmetic proof must exploit compatibility or another restriction on genuine factorizations. The universal behavior of either partial estimate at genuinely deficient starts remains open. [Construction, compatibility conditions and finite witnesses](b1_35_rough_recipients.md)

## Does the adjacent even cofactor supply a negative term?

For even \(k\), pairing each odd squarefree divisor \(d\) with \(2d\) gives
\[
w_K(k)=\sum_{d\mid k,\ d\ \mathrm{odd},\ K/2<d\le K}\mu(d).
\]
Only divisors in this last range remain. At \(p=492,113\) with cutoff A, \(K=26\) and the rough cofactor \(j=37\cdot47=1739\) occurs at \(283j=492,137\). Its sole in-window neighbor is \(1740=2^2\cdot3\cdot5\cdot29\). The only odd divisor of 1740 in \((13,26]\) is 15, so **both cofactor coefficients are +1**. The quarter-root neighbor theorem supplies an even row but cannot assign its Möbius sign.

The verifier checks every eligible cofactor through \(M\) and both adjacent retained indices at the eight prescribed starts above 16 and at 9,000,000,001. At this largest start, 1,213 of 1,525 eligible incidences in A and 605 of 767 in B had exclusively nonnegative neighboring coefficients. The other 312 and 162, respectively, had at least one negative neighbor. No eligible incidence there lost both neighbors at the cofactor cutoff. These are exact integers. Pairing each positive term with a negative immediate neighbor fails on actual full windows. A new signed estimate needs additional information about other multiples or other labels.
