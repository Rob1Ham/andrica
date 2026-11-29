# B3_10. Composite certificates from two quadratic norms

An integer with two inequivalent representations as the norm of an algebraic integer in one imaginary quadratic field is composite. This gives genuine factorizations even when no polynomial translate splits. For example, in the gap between the consecutive primes 139 and 149,
\[
145=1^2+12^2=8^2+9^2=5\cdot29 .
\]
The two vectors yield \(\gcd(145,116,87)=29\) and \(\gcd(145,-100,105)=5\). But \(143=11\cdot13\equiv23\bmod24\) has **no** representation in any of the fields with fundamental discriminants \(-3,-4,-8\). Both sites escape trial division through \(139^{.30}\) and the previous near-square divisor band. The gap contains 9 composites. A failure at 139 needs all \(H=1+\lfloor2\sqrt{139}\rfloor=24\) successors composite. A gap of 10 could violate Andrica only at \(p\le\lfloor9^2/4\rfloor=20\).

The following obstruction holds at individual candidate heights. Let \(I=(p,p+H]\), \(N=H/\log p\), and allow any collection of imaginary quadratic fields whose fundamental discriminants divide a modulus \(Q\) in absolute value. Write \(r\) for the rank over \(\mathbf F_2\) of their quadratic characters on the units modulo \(Q\). Give the construction every site having an integral norm representation in even one of its fields, including single representations. The following numbers of sites still escape, for sufficiently large \(p\).

| Additional sites credited | Modulus range | Lower bound for escaped sites |
|---|---|---:|
| All factors through \(p^{.24}\) | \(Q\le p^{.004}\) | \( .16\,2^{-r}N\) |
| All factors through \(p^{.30}\) | \(Q\le p^{\xi_1}\) | \( .208\,2^{-r}N\) |
| The preceding factors and every divisor in \([p^{.498},\sqrt{p+H}]\) | \(Q\le p^{\xi_2}\) | \( .00012\,2^{-r}N\) |

Here \(\xi_1,\xi_2>0\) are sufficiently small absolute constants depending on the fixed exponent margins in the two estimates below. These are unconditional paper deductions. Only the first row uses the elementary distribution level. The newer rows depend on the earlier factorable and lattice arguments, with the necessary progression changes given below. None of these asymptotic estimates gives a numerical starting height. In a genuine counterexample all the escaped sites would need other compositeness certificates. At other starts some escaped sites are prime.

## Quadratic character obstruction

If \(n\) is a rational prime, a principal ideal of norm \(n\) lies over \(n\); there are at most two such prime ideals, and when two exist they are conjugate. Generators of the same ideal are associates. Thus a valid pair of representations must be inequivalent under the units and conjugation of the **maximal order of the same field**. This condition prevents signs, conjugates, and passing to a smaller order from making a prime look composite. A representation in each of two different fields does not give this certificate.

For a negative fundamental discriminant \(\Delta\), let \(\chi_\Delta(n)=(\Delta/n)\) be the primitive quadratic character. At primes \(\ell\nmid\Delta\) with \(\chi_\Delta(\ell)=-1\), every ideal norm has even \(\ell\)-valuation because the inert prime ideal has norm \(\ell^2\). Consequently \((n,\Delta)=1\) and \(\chi_\Delta(n)=-1\) exclude all integral ideal norms in the field. In particular they exclude every element norm in each of its orders. [Kimball Martin, *Quadratic forms and quaternion algebras*, Chapter 1, Corollary 1.3.7 and the quadratic decomposition law](https://math.ou.edu/~kmartin/quaint/ch1.pdf#page=38)

Every \(\chi_\Delta\) here has \(\chi_\Delta(-1)=-1\). The map on units taking all the character values has image of order \(2^r\). Its fiber through \(-1\) is nonempty and has exactly \(\phi(Q)/2^r\) members. Every member is forbidden in every field. For all negative fundamental \(|\Delta|\le B\), one may take \(Q=8\prod_{3\le\ell\le B}\ell\), where \(\ell\) ranges over primes. Every negative unit square modulo this \(Q\) is simultaneously forbidden. Its class count is \(\phi(Q)/2^{\pi(B)+1}\) for \(B\ge2\), since the squaring kernel has four roots at 8 and two at each odd prime. For \(B=c\log p\) with \(c>0\) sufficiently small, the prime number theorem gives \(\log Q=(c+o(1))\log p\). Hence even the last row of the table leaves \(\gg N\exp[-O(\log p/\log\log p)]\) sites when **all** these fields may be used in the same candidate window. The first row alone gives this order for trial division through \(p^{.24}\), with any \(0<c<.004\). A single field with a varying discriminant of absolute value \(\le p^{\xi_1}\) already leaves at least \( .104N\) sites after the \(p^{.30}\) trial division.

## First row. Ordinary sieve in one progression

Fix a unit \(a\bmod Q\). For squarefree \(d\) coprime to \(Q\), there are \(H/(Qd)+O(1)\) multiples of \(d\) congruent to \(a\) in \(I\), by the Chinese remainder theorem. For \((d,Q)>1\) the count is zero. Take the sieving primes to be those outside \(Q\), \(\omega(\ell^k)=1\) there, and \(X=H/Q\). Iwaniec's (1) and (2) are both **one-sided upper bounds**. Deleting primes preserves them with the same absolute constants. Once \(z=p^v\) exceeds every prime dividing \(Q\), his product is \(V_Q(z)=V(z)Q/\phi(Q)\), where \(V\) denotes the full Mertens product. For \(D=p^{.49}\) the total absolute remainder is \(O_\epsilon(D\log D)\), since there are \(O(D\log D)\) pairs of integers of product at most \(D\). Uniformly for \(Q\le p^{.004}\) this is \(o(N/\phi(Q))\). At \(v=.24\) the lower coefficient multiplying \(N/\phi(Q)\) therefore has liminf at least
\[
 \frac{2}{.49}\log(.49/.24-1)=\frac{200}{49}\log(25/24)>.16 .
\]
Here \(f(s)=2e^\gamma\log(s-1)/s\) for \(2\le s\le4\). First pass to the large-\(p\) limit at fixed sieve tolerance, then let that tolerance decrease. Summing the uniform inequality over the forbidden fiber proves the first row, and monotonicity gives the same lower bound for any smaller trial-division cutoff. This argument needs no exponential sums or prime number theorem in arithmetic progressions. [Iwaniec, Theorem 1, equations (1), (2), (8), (9)](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=4)

## Second row. The factorable sieve in a progression

For every fixed \(.60<\theta<5/8\) set \(D=p^\theta\). There is \(\xi(\theta)>0\) such that uniformly for unit \(a\bmod Q\), \(Q\le p^{\xi(\theta)}\),
\[
 \#\{n\in I:n\equiv a\bmod Q,\ P^-(n)>p^{.30}\}
 \ \ge\left(\frac{2}{\theta}\log(\theta/.30-1)-o(1)\right)
 \frac{N}{\phi(Q)}. \tag{1}
\]
Use the same separated factors \(i\le p^{1/4},j\le p^{\theta-1/4}\) as in B3_04. For \((ij,Q)=1\) take \(c\equiv a(ij)^{-1}\bmod Q\); the actual row is the difference of the two floors \(\lfloor x/(Qij)-c/Q\rfloor\) at \(x=p+H,p\). Its reference is \(H/(Qij)\). Split the \(i,j\) ranges by their residues at a cost at most \(Q^2\) so that \(c\) is constant on each pair. Residue and individual smoothness indicators remain in the bounded separate coefficients.

In the Vaaler endpoint polynomials and the positive Fejér errors the multiplier \(e(-hc/Q)\) is a bounded coefficient in frequency \(h\). The Robert–Sargos monomial now has size parameter \(F/Q\) in place of \(F\). Of its four normalized bounds in B3_04 the first acquires \(Q^{-1/4}\), the middle two remain unchanged and the last acquires \(Q^{1/2}\). Integrating the difference of endpoints still gives the original small-frequency saving since its width multiplier is reduced by \(1/Q\). Keep the original Vaaler cutoff, so the Fejér constant mode costs at most its original bound per pair of residue classes. Thus for the whole rectangle the cost is at most \(Q^{5/2}\) times the prior strict \(p^{1/2-\sigma}\) bound for some \(\sigma(\theta)>0\), after choosing the original Vaaler cutoff slack and source exponent. In the smaller rectangles the direct per-entry remainder bound is still 1. [Full bounds and strict margins](b3_04_factorable_sieve.md) · [Robert and Sargos, Theorem 1, formula (1.3)](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

To retain the squarefree restriction \(ij\mid P(z)\), the common-divisor Möbius insertion over \(k\le p^\nu\) costs \(O(p^{1/2-\sigma+\nu}Q^{5/2})\). For \(p^\nu<k\le p^{1/4}\), \(k^2\mid n\) on every counted site, so the unconditioned actual counts majorize these contributions by \(p^{o(1)}(Hp^{-\nu}+p^{1/4})\), counting the possible divisor representations. The main-term tail costs \(O(Hp^{-\nu}(1+\log D)^2)\). Choose \(\nu=\sigma/4\), decreasing \(\sigma\) first if necessary, then \(\xi<\min(.01,\nu/4,\sigma/10)\). Even after multiplication by \(\phi(Q)\) all three errors have power savings. The ordinary sieve hypotheses on \(V_Q\) are those verified above, uniformly in \(Q\); its finite number of factored forms depends only on its fixed tolerance. This proves (1). The choice \(\theta=.62\) gives \((100/31)\log(16/15)>.208\). [Related progression splitting](b1_50_residue_profile.md) · [Iwaniec's uniform hypotheses](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=3)

## Third row. The balanced band in one unit class

Write \(p^{1/2-e}\le q\le\sqrt{p+H}\), \(e=.002\), \(p<qt\le p+H\), and impose \(qt\equiv a\bmod Q\). Both factors of a \(p^{.30}\)-rough product are rough. Fix a Selberg radius \(R=p^\rho,\ \rho<1/8\), and restrict its divisors to primes outside \(Q\). Split the hyperbolic band dyadically in \(q\), and into \(\phi(Q)\) pairs of residue classes \(q\bmod Q,t\bmod Q\) with product \(a\). For a pair of squarefree coordinate moduli \(A,B\) coprime to \(Q\), impose \(A\mid q,B\mid t\). In the scaled coordinates \(i=q/A,\ j=t/B\), this gives one fixed residue on each coordinate. Put \(X=p/(AB)\), \(h=H/(AB)\), and write \([v,w]\) for the scaled dyadic \(i\)-range. The lattice main term per residue pair is \(hQ^{-2}\log(w/v)\). The B3_02 error is bounded by
\[
 O\big((1+Q)^2(1+X^{1/3}+h/v+hv/X)\big) .
\]
To see the dependence, first sum over \(i\equiv u\bmod Q\) with \(i\asymp L\ll\sqrt X\). The floor in \(j\) has a centered-sawtooth argument \(X/(Qi)-v_0/Q\) for a fixed integer \(v_0\), and likewise for \(X+h\). If \(L\le X^{1/3}\) or \(L\le Q\), count the terms. Otherwise on \(i=Qk+u\), the second derivative in \(k\) of frequency \(b\) has absolute size \(\asymp bQX/L^3\). The second derivative test bounds the sum by
\[
 O\big((1+L/Q)\sqrt{bQX/L^3}+\sqrt{L^3/(bQX)}\big).
\]
Erdős–Turán through \(J\asymp L/X^{1/3}\) followed by integration of the discrepancy bounds the sawtooth sum by \(O(1+X^{1/3})\) on each cropped interval. For \(v>\sqrt X\), exchange the roles of \(i,j\) as in B3_02; constant-endpoint strips contain \(O(1+h/v)\) relevant integers. Replacing the piecewise monotone slice width by its integral along a single progression costs at most its maximum, \(O(hv/X)\) on the exchanged side and \(O(h/v)\) on the original side. These bounds allow the displayed polynomial loss. After the \(\phi(Q)\) residue pairs and the Selberg weights are summed the total error is
\[
 \ll (1+Q)^3p^{o(1)}
 \{p^{1/3}R^{4/3}+R^2(1+p^e)\}.
\]
The same diagonalized weights as in B3_02 have modulus at most one, with divisor labels restricted to primes outside \(Q\). This bound is \(o(N/\phi(Q))\) uniformly for \(Q\le p^{\xi_2}\) when \(\xi_2\) is chosen after fixing \(\rho<1/8\) and below \(\xi(\theta)\); it suffices to take \(4\xi_2<\min(1/6-4\rho/3,\ 1/2-2\rho-e)\) with strict spare margin. [Dyadic lattice argument, exchange of coordinates and Selberg weights](b3_02_fermat_centers.md)

The diagonalizing denominator \(G_Q\) is bounded below by \(\sum_{uv\le R,(uv,Q)=1}1/(uv)\) by grouping by coordinate radicals. Put \(W=p^\delta\), \(2\delta<\rho\), and \(\alpha=\phi(Q)/Q\). Möbius inversion on \((u,Q)=1\) gives
\[
 \sum_{W<u\le L,\,(u,Q)=1}\frac1u
   =\alpha\log(L/W)+O(\tau(Q)/W),\qquad L\ge W.
\]
Indeed the harmonic sum on multiples of each \(d\mid Q\) differs from its integral by \(O(1/W)\), uniformly even for \(d>W\). Apply this first to \(W<v\le R/u\), then by partial summation to \(W<u\le R/W\). As \(\tau(Q)=p^{o(1)}\) and \(1/\alpha=p^{o(1)}\), this proves \(G_Q\ge(\tfrac12-o(1))\alpha^2\log^2(R/W^2)\). Multiplying the summed area density \(\phi(Q)/Q^2\) by \(1/G_Q\) gives a uniform upper coefficient \(2e/(\rho-2\delta)^2+o(1)\) in units \(N/\phi(Q)\). This upper bound counts all admissible pairs, even if several pairs identify the same site.

Use \(\theta=.624999,\ \rho=.124999,\ \delta=.0000001\). Subtraction from (1) leaves a coefficient
\[
 \frac2\theta\log(\theta/.30-1)
   -\frac{.004}{(\rho-2\delta)^2}
 =.0001223129\ldots>.00012 .
\]
The verifier certifies this last strict comparison by rational arithmetic. This proves the last table row by summing the uniform lower bounds over the forbidden fiber. For a **fixed** list one can let the parameters tend to their limiting values after \(p\to\infty\); the liminf coefficient improves to \(3.2\log(13/12)-.256=.0001366645\ldots\). The prior \(o(p^{.30})\) polynomial-height donors or the template families of B3_09 that cover \(o(N)\) additional sites can therefore all be included for a fixed list. For growing rank these extra mechanisms would have to cover \(o(2^{-r}N)\) to justify the same subtraction. [Donor cost](b3_08_phase_lists.md) · [Reducible polynomial translates](b3_09_polynomial_templates.md)

## Finite test at prime starts

The three classes of forms are \(x^2+y^2,\ x^2+2y^2,\ x^2+xy+y^2\). Direct enumeration of all \(24^2\) residue pairs for each form excludes 23. The Gaussian orbit count is independently checked against actual coordinates for every \(1\le n\le25000\). If an inert prime has odd exponent there are no representations. Otherwise the number of unit orbits is \(J=\prod_{q\equiv1(4)}(v_q(n)+1)\), by choosing the prime-ideal exponents at split primes in the Gaussian integers. Conjugation fixes a unit orbit exactly on the axes or diagonals, so the required count is \((J+1_{n=\square\ \mathrm{or}\ n=2\square})/2\). A collision needs at least two of these orbits. As negative controls, counting signed swaps falsely certifies the prime \(5=1^2+2^2\), and the real quadratic norm \(23=5^2-2\cdot1^2\) defeats the proposed common-residue obstruction for real fields.

The [verifier](b3_10_norm_collisions.py) factors every site in each full window and its genuine next-prime interior. Column \(E\) counts \(p^{.30}\)-rough sites congruent to 23 modulo 24, including primes. Column \(C\) counts composites in \(E\) after also removing the old near-square band. Column \(G\) counts genuine Gaussian collisions passing both previous factor cutoffs. Columns give full-window and interior counts, respectively. Counts sum site incidences and use exact integer cutoffs.

| Prime start \(p\) | \(H\) | Gap | \(E\), full/interior | \(C\), full/interior | \(G\), full/interior |
|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 4 | 0 / 0 | 0 / 0 | 0 / 0 |
| 23 | 10 | 6 | 0 / 0 | 0 / 0 | 0 / 0 |
| 113 | 22 | 14 | 1 / 1 | 1 / 1 | 1 / 1 |
| 1,327 | 73 | 34 | 3 / 1 | 2 / 1 | 0 / 0 |
| 31,397 | 355 | 72 | 10 / 2 | 5 / 2 | 9 / 2 |
| 370,261 | 1,217 | 112 | 21 / 2 | 10 / 2 | 17 / 2 |
| 492,113 | 1,404 | 114 | 21 / 1 | 12 / 1 | 25 / 2 |
| 1,357,201 | 2,330 | 132 | 31 / 2 | 12 / 2 | 25 / 4 |
| 2,010,733 | 2,837 | 148 | 39 / 1 | 17 / 1 | 39 / 1 |
| All nine records | | | 126 / 10 | 59 / 10 | 116 / 12 |
| 28 holdouts | | | 11,978 / 6 | 5,591 / 6 | 10,795 / 8 |

The holdouts take the first four primes at or above each of \(10^4,10^5,10^6,10^7,10^8,10^9,9\cdot10^9\). Before excluding balanced factors, 5,635 of their 11,978 full-window escapes were composite, and 10,927 sites were Gaussian collisions. At the largest start, \(p=9{,}000{,}000{,}089\), the full counts \(E,C,G\) are \(1908,909,1735\); its 11-site interior has all three counts zero. For each of the three table rows the script tests the actual escaped-site count in the forbidden class against its unpadded coefficient times \(L/(8\log p)\), at the exact exponent and factor cutoffs of that row. Each predicate fails on 2/9 record full windows (7 and 23) and 0/28 holdout full windows. With \(L=g-1\) each fails on 2/9 records. For the 28 holdout interiors the three failure counts in table order are 20, 22 and 22. The proof concerns the full length. Every comparison uses outward logarithm endpoints with zero tolerance. A search in increasing prime order finds the first joint interior example at 113, with \(125=2^2+11^2=5^2+10^2\) and escape \(119=7\cdot17\). Requiring a squarefree semiprime collision gives the first example at 139 above.

The surviving possibilities include unbounded-conductor families beyond the modulus constraint, real quadratic norms, different fields with additional certificate conditions, and unrelated proper factors at the escaped sites. A new candidate must explain how those factors are supplied at its actual height. The computed collisions and escapes concern composite certificates; their coexistence in a short gap gives no Andrica counterexample.
