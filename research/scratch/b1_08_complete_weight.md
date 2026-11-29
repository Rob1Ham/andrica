# Four complete lower weights for the narrow Type II band

**Follow-up.** [B1_12](b1_12_continuous_cells.md) extends the continuous obstruction to two full nearest-cell weight families. The four constructions below remain useful for their sign identities and necessary pair integrals.

**Active research priority.** The four complete tests take precedence over optimizing any single crossing term. [B1_09](b1_09_weight_search.md) tests new compensating coefficients. [B1_10](b1_10_baker_harman_coverage.md) strengthens the necessary conditions to capped pair-weight integrals and supplies one-sided estimates for the arithmetic terms remaining after regrouping. An eventual prime in every window remains open.

At \((\gamma,\theta,\nu)=(13/23,7/15,1/30)\), the two candidate constructions below satisfy the sign requirement of Ford–Maynard’s Theorem 7.3(a) on every residual composite. The theorem’s full right-hand side is negative for each construction, both with and without the proposed restriction on the second box. The negative result already follows from three-factor patterns, even if all required arithmetic comparisons were granted without loss. The following enclosures include every dimension.

| Pair support | Second-box crossing wedge | Enclosure of the full normalized lower-bound expression |
|---|---|---:|
| Earlier small-product region and both boxes | Off | \([-5.960,-1.347]\) |
| Earlier small-product region and both boxes | On | \([-5.942,-1.346]\) |
| Expanded support defined below | Off | \([-3.573,-0.424]\) |
| Expanded support defined below | On | \([-3.540,-0.423]\) |

The interval endpoints are outward-rounded bounds, not estimates of the exact integral. A negative expression gives no improvement on the trivial prime lower bound zero. The optimum over other weights is still undetermined. No RH or GRH assumption, window sampling, or new Lean declaration enters these calculations. [Original theorem, printed pp. 35–37](https://www.ford126.web.illinois.edu/wwwpapers/prime-producing-sieves.pdf) · [Reproducible integer calculation](b1_08_complete_weight.py)

## The candidates and the sign proof

Use normalized prime factors relative to the integer being factored, including repeated factors as separate positions. A residual vector \(x\in\mathcal H\) has at least two coordinates, all at least \(\nu\), and sum one. It is a coagulation of a vector in \(\mathcal R\), so it has no proper subset sum in \([\theta,1-\theta]=[7/15,8/15]\). The upper half of this excluded band follows by taking complements.

Sort each subvector. For all four weights define

- \(g(\varnothing)=1\), and \(g(a)=-1\) for \(\nu\le a<\theta\).
- \(g(a,b)=1\) if the pair is enabled and zero otherwise.
- \(g(z,a,b)=-1\) if \(z\le a\le b\), the pair \((a,b)\) is enabled, and \(z+a+b<\theta\).
- All other values are zero. Restrict every nonempty support to \(\mathcal Z\) and coordinates at least \(\nu\), and extend symmetrically.

The first pair support is \(D\cup R_1\cup R_2\), using \(D=\{a+b<1/5\}\) and the open rectangles from the [earlier calculation](b1_05_harman_chapter_7.md). The expanded support enables every pair with \(a+b<\theta\) and \(2a+b\le1-\theta\). Each support is tested with the whole of \(E=R_2\cap\{2a+b>37/75\}\) removed and with \(E\) included. Even when \(E\) is included, every enabled pair in either construction satisfies the expanded support inequalities.

**Support.** Every nonzero subvector has total less than \(\theta\). Starting at this total and appending any available coordinates smaller than \(\nu\), crossing \(\theta\) would produce a subset sum in \([\theta,\theta+\nu]\). This gives \(|y|+\psi(y)\le\theta<\gamma\). Thus the nonzero weights lie in \(\mathcal G_1\), including on a residual vector that admits tiny-factor completions. The pointwise interval convention handles boundaries; the weights are piecewise constant on finitely many polytopes by Lemma 7.6.

**Sign in every dimension.** List the \(m\) coordinates less than \(\theta\) in increasing order, with ties ordered by position. There is at least one, since a smallest coordinate is at most \(1/2\) and avoids the forbidden band. For an enabled pair in positions \(i<j\) (one-based), each of the \(i-1\) earlier entries extends it to a negative triple. Its total is at most \(2x_i+x_j\le1-\theta\), so band avoidance forces that total below \(\theta\). Every negative triple is counted exactly once in this way, also with repeated factors. The convolution therefore equals

\[
 h(x)=1-m+\sum_{\substack{i<j\\(x_i,x_j)\ {\rm enabled}}}(2-i).
\]

For each \(j\ge2\), only \(i=1\) can contribute positively, and it contributes at most one. The sum is at most \(m-1\), proving \(h\le0\) everywhere. Thus unexamined residual patterns can only lower the resulting prime bound.

## Which patterns exhaust the margin

Write \(d\mu=du\,dv/(uvw)\) on ordered triples \(u<v<w=1-u-v\). The sets in each row pair below are disjoint; the two row pairs are separate arguments. The lower bounds count certified interior cells only.

| Residual triples | Certified lower bound for \(\mu\) | Consequence |
|---|---:|---|
| \(w<1-\gamma\) | 0.2234140702 | Every singleton is forced to be at most \(-1\) by its two-factor merger; every pair exceeds \(\gamma\). Thus \(h\le-2\) for any admissible weight. |
| \(w>\gamma,\ u,v<1-\gamma,\ (u,v)\notin D\cup R_1\cup R_2\) | 1.1615107372 | Only the two small singletons and their pair can enter. Thus \(h\le-1+g(u,v)\). |
| \(w<\theta\) | 0.3954688166 | If the weight is supported at total less than \(\theta\), all three singleton weights are forced to be at most \(-1\), and every pair is unavailable. Thus \(h\le-2\). |
| \(w>1-\theta,\ 2u+v>1-\theta\) | 0.3918474472 | For the same low-total class, the large coordinate is unavailable. Thus \(h\le-1+g(u,v)\). |

The first two rows alone give a full margin at most \(-0.6083388776\) for **any admissible weight whose pair terms vanish outside \(D\cup R_1\cup R_2\)**. Singletons and higher-order coefficients can otherwise vary throughout \(\mathcal G_1\). Conversely, a successful weight needs a pair-weight integral **strictly greater than \(0.6083388776\)** over the second row. This follows by adding its inequality to the first row and using \(h\le0\) everywhere else. The projection from ordered triples to \((u,v)\) is one-to-one.

The last two rows give a full margin at most \(-0.1827850804\) for **any admissible weight supported at totals below \(\theta\) whose pair weights vanish when \(2u+v>1-\theta\)**. For that low-total class to have a positive margin, the pair-weight integral over the fourth row must exceed \(0.1827850804\). These necessary integrals refer to overlapping sectors and should not be added. Reopening \(E\) cannot fix either obstruction; \(E\) is already inside the two boxes and entirely below \(2u+v=1-\theta\).

For the triple certificates, partition \((u,v)\) into open squares of side \(1/3000\). Test membership in \(\mathcal H\) by splitting \(w\) into \(j=1,\ldots,5\) equal parts. For a certificate, every refined coordinate must be below \(1-\gamma\) and all proper subset sums must avoid the band throughout the cell. Each subset sum is affine in \(u,v\); its extrema are checked with integer arithmetic. Existence of one successful refinement suffices. Each square contributes its area divided by an upper bound on \(uvw\), rounded down to \(10^{-10}\). The computation does not infer nonmembership from a failed refinement.

## Checking the entire integral

In dimension \(k=2\) the convolution is zero. In dimensions 3 through 9 the script brackets the loss \(-\int_{\mathcal H}h\,d\mu\) on sorted coordinate cells of width \(1/N\). A cell with a guaranteed forbidden subsum is excluded. A cell wholly inside \(\mathcal R\) is included for the lower bound. All remaining possible cells are included for the upper bound, using the least and greatest possible pair contributions in the rank formula. The separate fine triple bound can replace the coarser lower bound in dimension three. The resulting enclosures reflect uncertainty in both cell membership and density.

For floor indices \(l_i\), put \(s=N-\sum l_i\). The slice volume in projection measure is
\(\mathrm A(k-1,s-1)/[(k-1)!\,N^{k-1}\prod_j m_j!]\), where \(\mathrm A\) is an Eulerian number and the \(m_j\) are the multiplicities of equal indices. This follows by slicing the unit cube at an integer height (or inclusion–exclusion on its upper faces) and using permutation symmetry within tied bins. Bounding each coordinate by its two endpoints gives integer lower and upper quadrature weights, rounded outwards. Mesh denominators for \(k=3,\ldots,9\) are \(600,240,120,90,60,60,60\).

For \(10\le k\le30\), the rank identity gives the uniform loss bound \(k-1+\binom{k-1}{3}\). To bound the mass of all ordered rough vectors, write \(1=\sum x_i\) in the integrand, drop ordering by symmetry, and eliminate one coordinate. This gives the integral of \(\prod_{i<k}dx_i/x_i\) over \(\sum_{i<k}x_i\le1-\nu,\ x_i\ge\nu\), divided by \((k-1)!\). Summing upper bin weights by integer polynomial convolution bounds the **combined loss from all these dimensions by 0.148741**. Dimensions above 30 are empty. The program also checks the sign and rank identity directly on all 433 composite partitions of 30 avoiding the forbidden band, and checks its ordered-cell volume normalization independently. The continuous sign proof and the continuous integral enclosures supply the result.

## What a different weight would have to do

The triple \((0.16,0.24,0.60)\) lies in the fourth row. Refining the last entry to \((0.30,0.30)\) witnesses membership. The missing pair \((0.16,0.24)\) itself is in \(\mathcal G_1\). The difficulty is how to assign it positive weight while controlling overlaps in longer factorizations. For example, blindly extending the pair by another \(0.16\) calls for a negative coefficient on \((0.16,0.16,0.24)\). Its total is \(0.56<13/23\), but it has an available tiny completion of \(0.008\) in the residual refinement \((0.008,0.16,0.16,0.216,0.216,0.24)\). Since \(0.568>13/23\), this proposed triple coefficient is in \(\mathcal G_2\), outside Theorem 7.3. The witness and its band avoidance are checked over exact rationals.

This gives a concrete task for the next weight search. Allow positive pair coefficients across the fourth row, solve jointly for their sizes and the admissible compensating coefficients on longer patterns, and impose the two integral thresholds above before estimating any short-interval terms. Another possibility is to exploit verified \(\mathcal G_1\) coefficients above the lower band edge, where the last two rows' obstruction need not apply. The upper bound for the one-prime crossing from the previous experiment is not the binding constraint for these candidates. The underlying Andrica prime-or-semiprime theorem is unchanged. [Earlier crossing calculation](b1_07_harman_crossing_bound.md)
