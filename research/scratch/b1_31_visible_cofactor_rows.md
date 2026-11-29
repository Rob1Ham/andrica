# B1_31. Which prime-cofactor transfers can the divisor rows detect?

At a prime start \(p\), set \(H=1+\lfloor2\sqrt p\rfloor\), \(Y=p+H\). For the integer cofactor \(j\), including \(j=1\), set
\[
T_j=\sum_{p<jr\le Y,\ r\ {\rm prime}}\log r,\qquad E_j=T_j-H/j,\qquad
B_k(M)=\sum_{\substack{j\le M\\k\mid j}}E_j .
\]
The following are unconditional paper estimates for the actual prime weights. Each holds uniformly in the start as \(p\to\infty\).

| Cofactor endpoint \(M\) | Proven absolute row budget |
|---|---|
| Original \(M=\lfloor p/\lfloor p^{1/3}\rfloor\rfloor\) | \(\sum_{k\le p^\kappa}|B_k(M)|=o(H)\) for every fixed \(0<\kappa<5/18\) |
| Auxiliary \(M_\gamma=\lfloor p/\lfloor p^\gamma\rfloor\rfloor\) | The same bound for every fixed \(0<\kappa<1/2\), on choosing a fixed \(0<\gamma<\min(1/3,1/2-\kappa)\) |

The larger second endpoint changes the ordinary row sums. Reweightings confined to terminal primes and proper primes larger than \(H\) give the *same changes* for both choices, for large \(p\). Möbius inversion now excludes any order-\(H\) terminal transfer confined to proper indices \(j\le p^u\) with fixed \(u<1/2\) if the modified data retain the absolute row budgets. This includes arbitrary signed changes in that range. A boundary argument also excludes all single-hit transfers supported on uniformly rough proper indices, provided the modified masses obey the same nonnegative boundary bound described below. No joint effective onset is known. The pointwise prime and semiprime correlation needed for Andrica remains open. [Original cofactor identities](b1_26_divisor_balance.md) · [Signed-transfer model](b1_29_signed_model.md)

## Derivation of the row budgets

Write \(z=\lfloor p^\gamma\rfloor\), \(M=\lfloor p/z\rfloor\), \(K=\lfloor p^\kappa\rfloor\) and \(h_k=H/k\). Sum \(\log m=\sum_{s\mid m}\Lambda(s)\) over \(p<km\le Y\). There are \(h_k+O(1)\) choices of \(m\), each with \(\log m=\log(p/k)+O(H/p)\). The left side is \(h_k\log(p/k)+O(\log p)\), since \(H^2/p=O(1)\). The part with \(s\le z\) equals
\[
h_k\sum_{s\le z}\Lambda(s)/s
 + \sum_{s\le z}\Lambda(s)r_{ks},\qquad
r_d=\lfloor Y/d\rfloor-\lfloor p/d\rfloor-H/d .
\]
For \(s>z\) first retain prime \(s=r\). Switching \(m=\ell r\) gives \(j=k\ell\) and every prime counted at \(j\le M\) automatically exceeds \(z\). The fringe \(M<j\le Y/z\) contains \(O(1+H/z)\) integers and each prime interval there has length \(H/j<1\) eventually. Summing over every \(k\) counts such a row at most \(\tau(j)=p^{o(1)}\) times. The total positive log cost is \(O((1+H/z)p^{o(1)})\).

The observed higher powers \(r^a>z,\ a\ge2\), summed first over the original window, cost \(O(H\log z/\sqrt z+p^{1/3}\log^2p)\). Indeed their reciprocal sum is \(O(\log z/\sqrt z)\) by separating bases at \(\sqrt z\) and summing geometric tails. The \(O(1)\) floor errors for \(a\ge3\) cost \(O(p^{1/3}\log^2 p)\). For squares use floor errors up to \(r\le p^{1/3}\). For larger bases parametrize \(n=jr^2\) with \(j\ll p^{1/3}\). The interval for \(r\) has length \(O(1/\sqrt j)\), so each \(j\) costs \(O(\log p)\). Each occurrence in \(\log m\) maps to one in the original \(n=km\). Summing over \(k\) costs at most \(\max_{n\le Y}\tau(n)=p^{o(1)}\). Thus the higher-power cost remains \(o(H)\) for either fixed positive \(\gamma\).

The reference subtracted in \(B_k\) is \(h_k\sum_{\ell\le M/k}1/\ell=h_k(\log(M/k)+\gamma_{\rm E})+O(H/M)\), with Euler's constant \(\gamma_{\rm E}\). Using \(\log(p/(zM))=O(1/M)\) and \(\sum_{s\le z}\Lambda(s)/s=\log z-\gamma_{\rm E}+O(1/\log^2 z)\), the summed absolute cost of replacing these reference terms is \(O(H\log(2K)/\log^2 z+KH/M)=o(H)\). The summed endpoint log error is \(O(K\log p)=o(H)\). Consequently only the signed short-interval remainder below still needs an estimate. [Ramaré, equation (1.1) and the corollary to Theorem 1.1](https://ramare-olivier.github.io/Maths/PsiTildeSimple-Acta-2.pdf)

**At the original cutoff**, choose \(a_k\) to be the sign of the actual inner sum \(\sum_{s\le z}\Lambda(s)r_{ks}\). The needed \(\ell^1\) norm then becomes \(\sum_{k\le K,s\le z}a_k\Lambda(s)r_{ks}\). These coefficients separate between \(k\) and \(s\); \(\Lambda(s)/\log Y\) is bounded by one. On dyadic \(k\asymp p^a,s\asymp p^b\), set \(\beta=a+b\) and distinguish \(k\). When \(\beta\ge1/2\) the Robert–Sargos reciprocal-phase estimate requires \(2\beta-1<a<3/2-2\beta\) and \(\beta<3/4\). The first two inequalities read \(a+2b<1\) and \(3a+2b<3/2\). With \(b\le1/3\) both hold with fixed slack for \(a\le\kappa<5/18\), and \(\beta<3/4\). For clarity, short-interval endpoint subtraction via Vaaler harmonics \(h\asymp L\) uses the smaller of the \(O(1/L)\) endpoint weight and the \(O(H/p^\beta)\) integrated-derivative weight. The normalized four exponents relative to \(p^{1/2}\) are \((2\beta-1-a)/4,(2\beta-3/2+a)/4,\beta-1/2-a/2,\beta-3/4\). The positive Fejér errors are covered by the same bounds plus a constant mode \(O(p^\beta/J)\), with truncation \(J\asymp p^\xi\max(1,p^\beta/H)\). Small \(\xi>0\) and the power loss in the exponential-sum theorem can be chosen below the margins. The bounds persist just below \(\beta=1/2\); further below use \(|r_{ks}|\le1\). Logarithms from the rectangles and the von Mangoldt coefficient are absorbed. This gives a power saving for the signed sum and proves the first row. The sign depends only on \(k\); arbitrary signs on the product \(ks\) would have a different status. [Robert and Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2) · [Complete low-frequency and rectangle estimate](b3_04_factorable_sieve.md)

**At the auxiliary cutoff**, \(\sum_{k\le K,s\le z}\Lambda(s)|r_{ks}|\le Kz\log Y=o(H)\) because \(\kappa+\gamma<1/2\). The preceding higher-power, fringe and reference bounds still apply. This proves the second row without an exponential-sum estimate. The parameters are fixed before the limit.

## What the earlier transfer changes

In the narrow B1_29 construction, let \(A\) be the logarithmic mass removed from proper indices \(ab\) and \(abt\), with distinct primes \(a,b\le p^{1/6}\). Each unit goes to each of two indices of form \(a\ell\) or \(b\ell'\), with \(p^{0.17}<\ell,\ell'\le p^{0.19}\). Let \(C\) be the extra mass placed directly on sixth-root-rough indices \(st\) with \(p^{0.167}<s<t\le p^{0.199}\). The terminal mass removed from \(j=1\) is \(A+C\). Old divisor rows through \(p^{1/6}\) balance exactly by construction. Let \(A_1\le A\) be the mass removed on triples for which \(p^{1/6}<t\le p^{1/5}\). On summing the changes over *prime divisor rows* \(k\in(p^{1/6},p^{1/5}]\), the exact increase is
\[
2A+2C-A_1\ \ge\ A+2C .
\]
Each recipient contributes once for its new prime, a rough-bin site contributes twice, and a negative site contributes at most once. Thus an order-\(H\) transfer is incompatible with the ordinary fixed-cutoff budget already at \(\kappa=1/5\). This is a sum over all cofactors divisible by \(k\). Fixing the individual proper prime-indexed entries \(T_k\) does not fix this sum.

## The full signed comparison by Möbius inversion

Suppose the original and perturbed nonnegative prime masses each satisfy the auxiliary \(o(H)\) budget at fixed \((\kappa,\gamma)\). Write \(\Delta T_j\) for the change and \(\Delta B_k=\sum_{k\mid j,\ j\le M_\gamma}\Delta T_j\). The shared harmonic reference cancels, so \(\sum_{k\le K}|\Delta B_k|=o(H)\). This is a genuine additional hypothesis on a reweighted model.

All changed prime labels \(r>H\) have at most one multiple \(jr\) in the window, and \(j\le Y/H\). For sufficiently large \(p\), this bound is below both cofactor endpoints. Assume all changed proper indices have \(j\le p^u\), for fixed \(u<1/2\). Choose \(u<\kappa<1/2\) and \(0<\gamma<1/2-\kappa\) with \(\gamma<1/3\). The full divisor identity \(\sum_{k\mid j}\mu(k)=1_{j=1}\) gives
\[
\Delta T_1=\sum_{k\le K}\mu(k)\Delta B_k=o(H).
\]
The same conclusion holds for any changes supported on those indices if the full list \(\Delta T_j\) is given directly. The single-hit assumption explains why the old common-prime perturbations have that support. The inversion admits arbitrary signs, multiplicities of divisors and changes on more than two recipient rows.

For general single-hit support \(j\le Y/H\), let
\[
b_K(j)=\sum_{k\mid j,\ k\le K}\mu(k).
\]
The exact quantitative alternative is
\[
|\Delta T_1|\le \sum_{k\le K}|\Delta B_k|+
   \sum_{K<j\le Y/H}|b_K(j)|\,|\Delta T_j|.
\]
Take \(R=\operatorname{rad}(j)\). For \(j>1\), \(b_K(j)=0\) if \(R\le K\). For \(R>K\),
\[
b_K(j)=-\mu(R)\sum_{d\mid R,\ d<R/K}\mu(d).
\]
The complementary sum also vanishes whenever the product of the primes dividing \(R\) that are strictly less than \(R/K\) is nontrivial and itself strictly less than \(R/K\). In that case its divisors are exactly the summands. This offers a finite filter on the remaining boundary sites.

**Rough boundary indices.** Fix \(\alpha>0\). Suppose every perturbed proper index has \(P^-(j)>p^\alpha\). On \(p^{1/2-\eta}<j\le Y/H\) use the positive boundary estimate
\[
\sum_{\substack{p^{1/2-\eta}<j\le Y/H\\ P^-(j)>p^\alpha}}T_j
 \le \left(\frac{2\eta(1/2+\eta)}{\rho^2}+o_{\alpha,\rho,\eta}(1)\right)H
\]
for fixed \(0<\rho<\min(\alpha,1/8)\) and all sufficiently small fixed \(\eta>0\). To derive the bound count pairs \((j,r)\) in the product window, enlarging the upper endpoint of \(j\) to \(\sqrt Y\). No prime through the sieve radius \(p^\rho\) divides the \(\alpha\)-rough \(j\) or the prime \(r\gg p^{1/2}\), so the two-coordinate Selberg square applies. Its quadratic main factor is at most \((2+o(1))/(\rho^2\log^2p)\), whereas the area is \((\eta\log p+o(1))H\). The lattice errors are \(p^{o(1)}(p^{1/3+4\rho/3}+p^{2\rho}(1+p^\eta))=o(H/\log p)\). Lastly \(\log r\le(1/2+\eta+o(1))\log p\). This also bounds any subfamily requiring \(r>H\). [Lattice count and Selberg square](b3_02_fermat_centers.md)

Impose the same \(O_\alpha(\eta)H+o_\eta(H)\) positive upper bound on the *modified* boundary mass at each small fixed \(\eta\), with an implied coefficient independent of \(\eta\). A fixed uniform bound on the modified prime weights suffices. For these indices \(|b_K(j)|\le\tau(j)\le2^{\Omega(j)}=O_\alpha(1)\), uniformly in \(\eta\). Nonnegativity bounds \(|\Delta T_j|\) by the sum of the two actual boundary masses. Taking \(\kappa=1/2-\eta\) in the quantitative alternative, then \(p\to\infty\) before \(\eta\downarrow0\), gives \(\Delta T_1=o(H)\). This rules out an order-\(H\) change even if the altered rough indices approach the square root in exponent. Removing both the upper-bound and distortion hypotheses would allow a model to assign arbitrarily high mass to sparse sites.

**Exact arithmetic references have a different strength.** At the original \(z=\lfloor p^{1/3}\rfloor\), keep the observed \(\sum_{p<km\le Y}\log m\) and the exact floor counts for every prime power \(s\le z\) in each row reference. After also subtracting the exact harmonic reference, this predicts \(B_k(M)\) up to its observed omitted higher powers and fringe. Their *summed* error is \(p^{1/3+o(1)}=o(H)\) even over \(k\le Y/H\), by the divisor multiplicity argument. Inversion then excludes all single-hit perturbations if the perturbed data are required to match these more detailed arithmetic references. The unconditional small **harmonic** budgets above are simpler. The exact references themselves contain arithmetic fluctuations, so the stronger test gives no lower bound for the unknown ordinary terminal prime mass.

## Finite gates

The [verifier](b1_31_visible_cofactor_rows.py) factors every site, builds \(T_j\) counting each eligible prime once at its cofactor, and includes terminal row 1. On all nine full record windows it independently reconstructs the entire row vector by enumerating primes \(r\) and their multiples. The tenth start is the earlier \(9{,}000{,}000{,}001\) witness. It uses complete segmented factorization there. For each start both the full and the genuinely prime-free interior are measured. On the latter, replace \(H\) in observations and references by \(g-1\) for \(g=p^+-p\), retaining the exponent cutoffs at \(p\).

The table gives ordinary full-window \(\sum_{k\le p^\kappa}|B_k|/H\) at \((\gamma,\kappa)=(1/3,1/4),(1/3,11/40),(1/12,41/100)\). The three transfer columns use the actual narrow B1_29 families and show integer log mass removed from the terminal primes, the exact new-prime-row increase, and the magnitude recovered by truncated inversion at \(K=\lfloor p^{0.41}\rfloor\). The finite implementation rounds each donor's usable log mass down to whole units, caps direct-bin increments at three times initial log mass and endpoint increments at 200 times initial log mass. It allocates donor mass only when both endpoints have enough recipient capacity. Terminal negative changes are funded by genuine terminal prime labels with nonnegative final weights. This is one explicit feasible transfer, with no claim of finite optimality.

| \(p\) | \(H\) | Original \(1/4\) | Original \(11/40\) | Auxiliary \(0.41\) | Terminal transfer | New prime-row increase | Inversion |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 0.784699 | 0.784699 | 1.018975 | 0 | 0 | 0 |
| 23 | 10 | 1.197456 | 1.197456 | 1.940686 | 0 | 0 | 0 |
| 113 | 22 | 0.820031 | 0.820031 | 2.595927 | 0 | 0 | 0 |
| 1,327 | 73 | 0.772653 | 0.812044 | 4.300647 | 0 | 0 | 0 |
| 31,397 | 355 | 0.984541 | 1.074553 | 4.604589 | 99 | 192 | 99 |
| 370,261 | 1,217 | 0.665070 | 0.740384 | 5.694026 | 354 | 678 | 354 |
| 492,113 | 1,404 | 0.439908 | 0.496261 | 5.654384 | 390 | 734 | 390 |
| 1,357,201 | 2,330 | 0.699667 | 0.755742 | 6.119888 | 624 | 1,147 | 624 |
| 2,010,733 | 2,837 | 0.323818 | 0.359672 | 6.094984 | 983 | 1,914 | 983 |
| 9,000,000,001 | 189,737 | 0.150969 | 0.207621 | 5.742491 | 98,256 | 187,921 | 98,256 |

At \(p=1327\) the narrow model has four possible negative labels and zero eligible \(a\ell\) receivers. The B1_29 finite example there allowed additional receiving indices. Its four donor primes \(223,227,229,233\) all have \(j=6\). Take their total log mass \(L\), give \(L\) to each of the actual recipients \((j,r)=(10,137),(15,89)\), and remove \(L\) proportionally from the five terminal primes. In units of \(L\) the exact row changes for \(k=1,\ldots,6\) are \((0,0,0,0,2,-1)\), with \(L/H=0.2974915376\ldots\). Even dispersing receipts across the original one-visible-divisor pools leaves row 6 down by \(L\), since none of those receiving \(j\)'s can be divisible by both 2 and 3.

At the largest start there are 5,485 candidate negative labels, 1,733 endpoint labels and 119 rough-bin labels. The realized negative donor mass is 93,106, plus a direct-bin transfer of 5,150. Every old row change through \(p^{1/6}\) is exactly zero, every new prime-row sum equals \(2(A+C)-A_1\), and each inversion identity returns the exact signed terminal change. The three post-transfer normalized row norms at that start are \(1.89176127,2.07046181,8.11665003\). All 30 ordinary full-window and all 30 interior norms exceed the diagnostic tolerance \(0.10\). The auxiliary \(p^{1/12}\) still rounds to a single digit even at the largest start. The row theorem supplies no numerical onset.

The boundary gate uses \(\alpha=1/8,\rho=0.12,\eta=0.05,0.08,0.12\), counting genuine prime incidences on \(p^{1/2-\eta}<j\le Y/H\), with the actual \(H\). These are separate from the transfer's narrower support. Harmonic numbers through 4,000 use outward fixed-point summation. Larger ones use the Euler–Maclaurin expansion to the \(n^{-4}\) term with the first omitted term bounding the error. All logs use correctly rounded 55-digit decimal values with checked enclosing neighbors. All normalized row-norm enclosures have width below \(10^{-13}\); transfer incidence and inversion comparisons are integer identities.

All 30 positive boundary caps passed. The largest start had 1,223, 3,057 and 5,350 qualifying incidences, carrying \(0.0797821H,0.2049087H,0.3710509H\), respectively. With \(K=\lfloor p^{0.41}\rfloor\), the separate boundary filter on *all* composite single-hit cofactors \(j>K\) there found 18,068 incidences. The radical and small-prime tests discharged 8,904 exactly. The other 9,164 had nonzero \(b_K(j)\), carrying \(0.62124556H\) after weighting by \(|b_K(j)|\). At \(p=2{,}010{,}733\) the corresponding counts were 170, 71 and 99, with weighted mass \(0.28816228H\). These figures concern finite \(\kappa=0.41\), while the limiting obstruction asks what remains as \(\kappa\uparrow1/2\).

~~~sh
python3 -B research/scratch/b1_31_visible_cofactor_rows.py
~~~

## Decision

Retire typical-start signed transfer models that move order-\(H\) terminal weight and keep all changed cofactors a fixed power below \(\sqrt p\), if they are meant to preserve the expanded ordinary harmonic budgets. The same applies to uniformly rough single-hit cofactors through \(Y/H\) with the stated two-sided control on positive boundary masses. An informative next arithmetic test is the size of \(\sum |b_K(j)|T_j\) on **nonrough boundary indices** where the radical filter leaves a nonzero coefficient, alongside evidence for any proposed modified mass cap. Allowing altered prime labels with multiple sites introduces another incidence structure and also requires separate verification. These restrictions concern perturbations of typical starts. The sign and size of the marked cofactor excess at an actual exceptionally prime-deficient start are still unknown.
