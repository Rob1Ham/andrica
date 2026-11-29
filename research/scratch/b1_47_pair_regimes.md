# B1_47. The signed cofactor excess at actual differences and in residue classes

At a failed prime start the coprime excess of B1_46 would be large in each pair of adjacent mesoscopic cells. We tested whether the condition can be localized further using the actual differences \(h=kr-jq\), the size of \(jk\) and residues of the two physical sites. The conclusion on paper is that **every pair of reduced residue classes of each fixed even modulus** must show positive signed excess at a positive proportion of differences. The constants may depend on the modulus, the roughness exponent and the crop exponent. The signs in this statement include two mixed terms and the harmonic reference. [Unrestricted pair estimate](b1_46_rough_excess.md)

## Missing prime mass in each reduced residue class

Keep the notation of B1_46, fix \(Q\ge2\), and let \((a,Q)=1\). Set
\[
 T_j^a(I)=\sum_{\substack{jq\in I,\ jq\equiv a\bmod Q\\q\ {\rm prime}}}\log q,
 \qquad
 E_j^a(I)=T_j^a(I)-\frac{|I|}{\varphi(Q)j}\,1_{(j,Q)=1}.
\]
For every fixed \(\epsilon>0\) one can choose fixed \(\nu,\eta>0\) so that, for \(L=|I|\ge p^{1/2-\eta}\) inside the window and \(\mathcal R=\{2\le j\le J:P^-(j)>p^\nu\}\),
\[
 \left|\frac{\varphi(Q)}{L}\Big(T_1^a(I)+\sum_{j\in\mathcal R}E_j^a(I)\Big)-1\right|
 \le \epsilon                                                        \tag{1}
\]
at every sufficiently large start, simultaneously for every reduced \(a\). At large heights \((j,Q)=1\) throughout \(\mathcal R\). We give the changes to the proof, since imposing \(jq\equiv a\bmod Q\) only in its conclusion would be unjustified.

For a divisor row \(d\le p^\kappa\) coprime to \(Q\), let \(m=n/d\). The integers now obey \(m\equiv a\bar d\bmod Q\). Their total log mass is \((L/(dQ))\log(p/d)+O_Q(\log p+LH/(dp))\). Their small prime powers \(u\le Z\) have \((u,Q)=1\); after dividing by \(u\), the allowed class is \(c\equiv a\overline{du}\bmod Q\). The count in a crop \((b_1,b_2]\) of \(m\) is the difference of the floors of \((b_i/u-c)/Q\), with reference \((b_2-b_1)/(Qu)\). In the Vaughan proof of B1_41 split each of the two factors of \(u\) into its finitely many residue classes modulo \(Q\). The endpoint Fourier phase then differs from the reciprocal phase at \(b_i/Q\) by the scalar \(e(-hc/Q)\) of modulus one at frequency \(h\). Type II accommodates these coefficients. In Type I the smooth inner sum is on a fixed progression; the second-derivative bound survives with constants depending on \(Q\), by substituting \(n=Qt+r\). The Fejér errors are handled on the same residue rectangles (or progressions for Type I). The same strictly subcritical exponents therefore give a power saving uniformly in these crops and \(d\). Higher powers and terminal fringes retain the upper bounds in (3) of B1_46.

Two finite-prime corrections cancel. Put \(B_Q=\sum_{\ell\mid Q,\ \ell\ {\rm prime}}\log\ell/(\ell-1)\). Removing those prime powers gives
\[
 \sum_{u\le Z,(u,Q)=1}\frac{\Lambda(u)}u
   =\log Z-\gamma-B_Q+O_{A,Q}((\log p)^{-A}).
\]
Möbius inversion over the divisors of \(Q\) gives
\[
 \sum_{t\le Y,(t,Q)=1}1/t
   =\frac{\varphi(Q)}Q(\log Y+\gamma+B_Q)+O_Q(1/Y).
\]
The reference for the row \(d\) is \(L/(d\varphi(Q))\) times the latter sum at \(Y=\lfloor J/d\rfloor\). This proves \(\sum_{d\le p^\kappa}|\sum_{d\mid j,\,j\le J}E_j^a(I)|=o_Q(L)\); for \((d,Q)>1\) both sides of the individual comparison vanish. Apply the two nonnegative sieve bounds of B1_46. Their harmonic sandwich width on the reduced labels is at most the all-label width divided by \(\varphi(Q)\). Removing \(j=1\) proves (1). The argument is for each fixed \(Q\); it asserts no uniform saving as \(Q\) grows. [Cropped divisors](b1_41_prime_divisor_cutoff.md) · [Sieve of the harmonic reference](b1_46_rough_excess.md)

## A signed contribution at each lag

Take adjacent disjoint integer cells \(I,I'\) of length \(L\) (a one-site difference is harmless). For unit residues \(a,b\bmod Q\) center each row at a reference on the same sites as its residue class. For \(j\in\mathcal R\) write
\[
 u_j^a(n)=1_{n\equiv a\bmod Q}
  \left(1_{j\mid n,\ n/j\ {\rm prime}}\log(n/j)
               -\frac{Q}{\varphi(Q)j}\right)
\]
where the observed term is zero unless the indicated prime exists. Summation on a cell differs from \(E_j^a(I)\) by \(O_Q(1/j)\). Also \(\sum_{j\in\mathcal R}1/j\ll_\nu1\), by the Euler product over primes between \(p^\nu\) and \(J\). Set
\[
 C_h^{a,b}=
 \sum_{n\in I,\ n+h\in I'}\sum_{\substack{j,k\in\mathcal R\\(j,k)=1}}
                    u_j^a(n)\,u_k^b(n+h).
\]
At a failed start, (1) on the two cells, followed by the bound \(O_{Q,\nu}((\log p)^2/p^\nu)\) for cofactor pairs sharing a prime after normalization, gives
\[
 \sum_h C_h^{a,b}\ \ge\big((1-\epsilon)^2/\varphi(Q)^2-o(1)\big)L^2 .
\]
For the replacement of the cell references and the discarded pairs use \(|E_j^a|\ll_{Q,\theta} L/j\) from Brun–Titchmarsh. Each term has \(h\equiv b-a\bmod Q\). Choosing \(Q\) even puts the reference and the observations on odd sites in both cells.

Uniformly for \(1\le h\le 2L+1\), one has \(|C_h^{a,b}|\ll_{\nu,Q} L h/\varphi(h)\). For the observed-observed term each site has at most one partner prime \(>Z>\sqrt{p+H}\) and both sites are free of primes at most \(p^\nu\). A two-dimensional upper sieve on \(n,n+h\) gives at most \(O_\nu(L(h/\varphi(h))/\log^2p)\) such pairs. Indeed sieve to \(z_0=\min(p^\nu,L^{1/20})\) with level \(L^{1/2}\). For each prime the number of excluded residues is two, or one when it divides \(h\). If both classes modulo two are excluded there are no pairs. Otherwise the local product is \(\ll (h/\varphi(h))/\log^2 z_0\) by Mertens. For a squarefree modulus \(d\) the interval count of simultaneous excluded residues differs from its reference by \(O(2^{\omega(d)})\). Bounded upper sieve weights sum these errors to \(O(L^{1/2+o(1)})\). The dimension-two fundamental lemma gives an absolute constant multiple of the local product at this level (the dimension product bound follows from Mertens, with a fixed small-prime constant). Multiply by at most \(O(\log^2p)\) for the two prime weights. For either mixed term the one-dimensional upper sieve on the observed site costs \(O_\nu(L/\log p)\), and the sum of reference weights per other site is \(O_{Q,\nu}(1)\). The reference-reference term is \(O_{Q,\nu}(L)\). These bounds permit arbitrary subsets of the coprime cofactor pairs in the absolute majorants. [Two-site sieve derivation](b1_39_separated_semiprimes.md) · [Fundamental lemma in fixed dimension](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

The elementary bound \(\sum_{h\le 2L+1}(h/\varphi(h))^2\ll L\) follows by expanding \(\prod_{\ell\mid h}(1+v_\ell)\), where \(v_\ell=(1-1/\ell)^{-2}-1=O(1/\ell)\), and summing the convergent product \(\prod_\ell(1+v_\ell/\ell)\). Thus any set of \(o(L)\) lags carries \(o(L^2)\) even in absolute contribution, by Cauchy–Schwarz. The preceding positive signed sum forces \(\gg_{\nu,Q}L\) distinct \(h\equiv b-a\bmod Q\) with \(C_h^{a,b}\gg_{\nu,Q} L\), for **each** choice of the two unit residues. An ordinary window may also have positive contributions on selected lags; the necessary lower bound concerns their sum with signs on each pair of cells.

## Where determinant information enters

For fixed coprime \(j,k\), the observed pair \(n=jq,\ n+h=kr\) lies in one residue class \(n\equiv0\bmod j,\ n\equiv-h\bmod k\). If \(jk>L\), at most one site in \(I\) can realize this pair of labels at that lag. Also \((h,jk)=1\) for genuine pairs here, because \(q,r>J\). For \(jk\le L\) the intersection has at most \(1+L/(jk)\) candidates. These are statements about the observed-observed term. The signed statistic also contains the two mixed terms and the double reference.

The divisor budgets, the residue marginals and the cofactor coprimality restriction alone do not force the excess into either product range or into prime-indexed rows. As in B1_46, delete terminal density one and put it onto labels with normalized weights proportional to \(1/j\). For \(\theta=.59\) and sufficiently small \(\kappa,\nu<.002\), there are four options. Primes of exponent in \([.10,.20]\) or \([.27,.39]\) put the product of any two chosen labels below or above \(L\), respectively, when \(\eta<.02\). For composite labels take products of a prime of exponent in \([.002,.02]\) and another in \([.08,.16]\) or \([.27,.36]\). Their reciprocal mass tends to \(\log 10\) times \(\log 2\) or \(\log(4/3)\), respectively. The two prime-only masses tend to \(\log2,\log(13/9)\). Thus all four densities are bounded constant multiples of \(1/j\). No divisor \(2\le d\le p^\kappa\) sees any changed index. The cofactor-collision contribution tends to zero by the same shared-prime estimate as before. To satisfy each fixed reduced residue marginal in this control, split the moved continuous mass equally over the reduced classes; start the other rows at their stated reduced references. Prime locations at integer sites and the actual fixed-lag determinant identities are unverified. These models justify retaining the full four-term comparison when testing the arithmetic at fixed \(h\).

## Finite tests at the actual differences

The paired-cell lab used 139 genuine starts, including every required record, 970 adjacent pairs of eighths and 119 pairs of shorter gap halves. In 648 of the 957 adjacent pairs containing a terminal prime, the signed totals for \(jk\le L\) and \(jk>L\) had opposite signs. In 692 of those 957 pairs the sum of the four absolute class totals exceeded twice the absolute combined total. The large-product contribution exceeded the small-product contribution in all 8 adjacent pairs and in 31 of 32 shorter half-pairs whose combined normalized excess reached 0.8. Independent enumeration agreed on 175 class checks and 148,901 CRT comparisons. All 9,341 observed hits with \(jk>L\) were unique for their ordered labels and lag. [Signed pair and determinant verifier](b1_47_pair_regimes.py)

At \(p=9{,}000{,}000{,}001\) use two consecutive 20-site cells from the actual gap. The least eligible cofactor was 5. In units of \(L^2\), the prime–prime cofactor term was \(-0.78393947\), the contribution involving a composite cofactor was \(+2.50660021\), and their sum was \(+1.72266075\). With the parity-adjusted site reference (\(Q=2\)), all 19 odd lags vanished. Of the 20 even lags, 10 were positive, 9 negative and 1 zero. Nine reached \(C_h/L\ge0.1\). Examples of \(C_h/L\) were 22.183198142, 15.673771946 and −21.855265700 at \(h=24,30,22\), respectively. The sum over all lags agreed with the signed cell product within \(1.12\times10^{-17}\) after normalization.

A separate lab used 40 starts, the nine records, 28 primes in \([1000,1200]\) and three larger primes, and all reduced classes for \(Q=3,6,10\). Equation (1), tested with tolerance 0.25, passed for 213/320 full-window residue cases, 26/320 true interiors, 639/2,544 eighths and 1,021/4,112 prescribed mesoscopic cells. The normalized coprime product reached 0.8 on 7/960 ordered residue pairs for full-window halves, 105/816 for true gap halves and 52/960 for the two outer mesoscopic cells. All 2,232 direct gcd cross-checks agreed. The arithmetic enclosures had width at most \(10^{-12}\) for products and \(10^{-14}\) for linear statistics. At the largest start the gap halves reached 0.8 in 3/4 residue pairs for each of \(Q=3,6\) and 10/16 for \(Q=10\). The latter values ranged from −11.07566 to 24.58481. These are finite tests with fixed cutoffs. The eventual implication concerns a failed full Andrica window. [Residue-cell verifier](b1_47_residue_cells.py)
