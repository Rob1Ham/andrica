# B1_54. A signed divisor weight that cancels squarefree semiprimes

Let \(p\) be a prime start, \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), and take the integers in \(I\) with no prime divisor at most \(p^\beta\). Define \(\Lambda_k(n)=\sum_{d\mid n}\mu(d)\log^k(n/d)\). For \(n>1\) set
\[
 U(n)=\frac{3\log n\,\Lambda_2(n)-2\Lambda_3(n)}{\log^3 n}.
\]
These are genuine divisor weights with the same logarithm of the actual site in both terms. The coefficients cancel the entire class of products of two distinct primes, independently of the relative sizes of the two factors. This addresses the obstruction in B1_53. [Genuine semiprime control](b1_53_semiprime_density.md) · [Ford, generalized von Mangoldt functions and asymptotic sieve models](https://ford126.web.illinois.edu/wwwpapers/asymsieve.pdf)

## Values at every factorization

Put \(f(t)=3t^2-2t^3\). Expanding the definitions gives \(U(n)=\sum_{d\mid n}\mu(d)f(\log(n/d)/\log n)\). Only squarefree divisors contribute. Taking a finite difference for each distinct prime divisor of \(n\) gives the following complete list. Write \(x=\log n\), \(a=\log \ell\), \(b=\log r\), \(c=\log s\) for the distinct prime labels in a row.

| Distinct prime factors of \(n\) | \(U(n)\) |
| --- | --- |
| One, \(n=\ell^e\) | \((3e-2)/e^3\), including 1 at every prime |
| Two | \(-6ab(x-a-b)/x^3\), exactly zero at \(n=\ell r\) |
| Three | \(-12abc/x^3\) |
| At least four | Zero |

In particular subtract the positive terms from pure powers \(\ell^e,e\ge2\) and call the resulting rough sum \(W^\circ_\beta(I)\). Then \(W^\circ_\beta(I)\le P(I)\) exactly, where \(P(I)\) counts primes. All pure powers together cost \(O(\log p)\) even before subtraction, since for each exponent at most a bounded number of bases have their power in \(I\). All rough sites with a repeated prime and another distinct prime also number \(o_\beta(N)\) uniformly for fixed \(\beta>0\). Their repeated prime is at most \(((p+H)/p^\beta)^{1/2}\); summing \(H/\ell^2+1\) over labels above \(p^\beta\) gives \(O(Hp^{-\beta}+p^{(1-\beta)/2})\). Thus only primes and rough squarefree triples contribute at leading order to this particular signed statistic.

For \(0<\beta<1/3\), the reference for the rough triple debit on a **long** interval, in units of its length divided by its logarithm, is \((1-3\beta)^2\). To see this, order the three distinct prime factors in all six ways. Prime partial summation for the two factor exponents \(t,u\), and the prime number theorem for the last factor of exponent \(v=1-t-u\), give density \(dt\,du/(6tuv)\). Multiplication by \(12tuv\) leaves twice the area of \(t,u,v\ge\beta\), namely \((1-3\beta)^2\). One can first partition the fixed exponent region into rectangles bounded away from its edges and then take inner and outer sums; \(t,u,v\ge\beta\) keeps the integrands bounded. Repeated primes have zero limiting contribution. The prime reference is 1. Hence the signed long-interval coefficient at \(\beta=1/6\) is **0.75**. Transferring this positive coefficient to an individual square-root interval is open.

## A uniform bound for the triple correction close to the cube root

For \(1/4<\beta<1/3\) fixed, every prime factor of a rough triple lies between \(p^\beta\) and \((p+H)/p^{2\beta}\). Its debit per site is at most \(4/9\) by the arithmetic-geometric mean inequality. Count each squarefree triple once for each of its three prime labels \(q=p^t\). The other coordinate is \(p^\beta\)-rough in an interval of length \(H/q\). Use the one-dimensional upper Selberg sieve with radius \(R=p^{(.5-t)/2-\delta}\), for a sufficiently small fixed \(\delta>0\). It uses only primes below the roughness cutoff. Its main term is at most \((H/q)/\log R\); the summed interval-count remainder is \(O(R^2p^{o(1)})\) per row. Since \(t\le1-2\beta+o(1)<.5\), the bounds are uniform. Sum over genuine prime labels by partial summation and let \(\delta\) decrease to zero after taking the limsup. Including the negligible repeated factors gives the unconditional paper estimate
\[
 0\le\limsup_{p\to\infty}\frac{P(I)-W^\circ_\beta(I)}{N}
 \le \frac8{27}\int_\beta^{1-2\beta}\frac{dt}{t(1/2-t)} .
\]
The upper coefficient at \(\beta=.32\) is less than 0.218725, and at \(\beta=.33\) it is less than 0.053617. There is also a uniform narrow-band version: for fixed \(C>1\), take the roughness cutoff \(p^{1/3}/C\). The possible triple labels then lie in a fixed factor-of-\(O_C(1)\) interval at the cube root. Their reciprocal prime mass is \(O_C(1/\log p)\) by the prime number theorem or an upper sieve. The same row bound now gives \(P(I)-W^\circ(I)=O_C(H/\log^2 p)\), including the repeated factors by the preceding count with any fixed slightly smaller exponent. These estimates control the composite debit in a single window; they leave the sign of the underlying divisor sum unresolved. [Upper-sieve row calculation](b3_08_phase_lists.md)

The two fixed-cutoff numerical bounds were tested on the same 141 full windows and 141 shorter prime-free interiors. At 0.32 all comparisons with 0.218725 passed; at 0.33, 140/141 full windows and all interiors met 0.053617. The full-window failure was at 7. At 9,000,000,001 the respective normalized debits were 0.001447989 (27 sites) and 0.000107371 (2 sites).

## The missing parity-sensitive term

For squarefree \(n>1\), write \(\lambda(n)=(-1)^{\Omega(n)}\). Complementary divisors have Möbius values differing by the factor \(\lambda(n)\). Since \(f(t)+f(1-t)=1\), pairing them gives the exact identity
\[
 U(n)=\frac{1-\lambda(n)}2\,V(n),\qquad
 V(n)=\sum_{d\mid n,\ d<\sqrt n}\mu(d)\left[1-2f\!\left(\frac{\log d}{\log n}\right)\right].
\]
For odd parity this follows term by term. For even parity the full paired sum is \(\sum_{d<\sqrt n,d\mid n}\mu(d)=\tfrac12\sum_{d\mid n}\mu(d)=0\). At a prime \(V=1\). At a squarefree semiprime with smaller exponent \(t\), \(V=2f(t)>0\), while its signed contribution \(U\) vanishes. Dropping the parity factor would restore precisely the semiprime contamination being tested. The nonnegative parity reweighting \(1+\lambda(n)\) annihilates the prime and squarefree-triple signal on the genuine sites. After correcting for powers, the remaining reweighted contributions are nonpositive. This control retains real factor labels and divisor identities; it does not certify the distribution of the new twisted sum in the unweighted interval.

At \(\beta=1/6\) the verifier checked 86,181 rough-site incidences across the full and shorter intervals in the 141-start panel, including the nine records. It checked the complementary-divisor identity on all 84,728 squarefree incidences and independently enclosed the literal divisor expansion in 3,448 cases. All 141 corrected full-window sums were positive and none of the 141 corrected prime-free interiors were positive. Four interiors gave a positive uncorrected sum solely from powers. The uncorrected normalized sum was within 0.1 of 0.75 on 96/141 full windows and 0/141 interiors. At 9,000,000,001 the full-window normalized contributions were +1.001080991 from primes, −0.001216130 from two distinct primes with repetition, and −0.229596064 from three distinct primes. The 12,848 squarefree semiprimes contributed exactly zero. In the 41-site interior four semiprimes gave zero and one triple gave a normalized −0.170033664. Numerical enclosures had width below \(10^{-16}\). [Independent divisor and factorization checks](b1_54_cubic_minorant.py)

## A one-sided reduction to a single prime-divisor sum

At \(\beta=1/6\), a squarefree divisor below \(\sqrt n\) cannot have three prime factors: three distinct integers exceeding \(y=p^{1/6}\) have product greater than \(y(y+1)(y+2)>\sqrt p+1\ge\sqrt n\). Write \(k(t)=1-2f(t)\); it is nonnegative on \([0,1/2]\). Thus on the squarefree rough set the only folded divisors are 1, primes contributing with a minus sign, and products of two primes contributing with a plus sign. For a lower bound we can discard *all* the latter terms. Define
\[
  B(n)=1-\sum_{r\mid n,\,r\ {\rm prime},\,r^2<n} k(\log r/\log n).
\]
The sum of \((1-\lambda(n))B(n)/2\) on genuine squarefree rough sites, with the actual nonsquarefree composite debits subtracted, is an exact lower bound for \(W^\circ\). This reduces the negative part to single marked primes.

The discarded nonnegative mass also leaves a positive long-interval margin. Set \(z_0=1/6\). For discarded labels of prime exponents \(v,w\ge z_0\), \(v+w\le1/2\); write \(s=1-v-w\in[1/2,2/3]\). On an odd squarefree site the complementary factor is a prime or a product of three primes. Relative to a prime of exponent \(s\), the latter contributes at most
\[
 \frac{s}{6}\int_{x,y,\,s-x-y\ge z_0}\frac{dx\,dy}{xy(s-x-y)}
 \ \le\ \frac{s(s-3z_0)^2}{12z_0^3}\le\frac13 .
\]
The prime reference for the whole dropped sum is \(\frac12\int k(v+w)\,dv\,dw/(vws)\), by prime partial summation as in the rough-triple calculation. Since \(1/s\le2\), \(k(v+w)\le k(1/3)=13/27\) and both \(v,w\in[1/6,1/3]\), the complete dropped coefficient is at most \((52/81)(\log 2)^2<0.309\). Hence the one-sided statistic still has long-interval mean greater than \(0.441N\) when scaled by the local length over its logarithm. This is a macroscopic reference calculation.

For a squarefree \(n\) the unmarked Liouville term can be distributed onto the *actual* prime labels, using \(\sum_{r\mid n}\log r=\log n\) over primes \(r\). With \(t_r=\log r/\log n\),
\[
 \lambda(n)B(n)=
 \sum_{r\mid n,\,r\ {\rm prime}}\lambda(n/r)
     \big(1_{r^2<n}k(t_r)-t_r\big).
\]
The terminal incidence \(r=n\) still enters at primes. For \(r>\sqrt n\) the complementary rough factor has at most two distinct prime divisors by the same spacing argument as above. For \(r\le\sqrt n\) both the true cofactor sign and the varying coefficient are essential. The next question is whether a uniform signed bound on a positive-width range of these prime labels, together with bounds for the complementary ranges at the *same* start, can earn a strictly positive lower bound at scale \(H/\log p\). An estimate that replaces the cofactor sign by its absolute value must be tested against the parity model. [Single-prime and two-prime terms at genuine sites](b1_54_folded_rows.py)

On the 141-start test, deleting all the positive double-divisor contributions and keeping the nonsquarefree debits left a normalized lower bound above 0.1 on every full window; it was positive on none of the shorter prime-free interiors. At 9,000,000,001 the odd squarefree site count contributed +1.622000057 and the single-prime debits −0.889587537, giving 0.732412520. The nonsquarefree debit reduced the lower bound to 0.730060722. The double-divisor contribution +0.040208075 restores the full corrected 0.770268797. The cofactor-sign identity was checked on all 84,728 squarefree incidences.

## Pricing the transition in the signed coefficient

On \(p^{.35}<r\le p^{.40}\) the true coefficient in the last displayed identity is \(c(t)=1-t-6t^2+4t^3\). It crosses zero inside this band. An unconditional bound uniform over prime starts for the **absolute** mass of these terms, hence for either sign of the Liouville-weighted sum, is
\[
 \limsup_{p\to\infty}\frac1N
 \sum_{\substack{p^{.35}<r\le p^{.40}\\ r\ {\rm prime}}}
 \sum_{\substack{rm\in I,\ rm\ {\rm squarefree}\\P^-(rm)>p^{1/6}}}
 |c(\log r/\log(rm))|
 \le 2\int_{.35}^{.40}\frac{|c(t)|}{t(1/2-t)}\,dt <0.106 .
\]
Indeed fix \(r\); its complement is rough in a true interval of length \(H/r\). The same upper Selberg sieve applies at radius \(p^{(.5-t)/2-\delta}\), below \(p^{1/6}\) throughout. Replacing \(\log(rm)\) by \(\log p\) in the smooth coefficient costs \(o(N)\) after summation by the mean value theorem and this upper bound. Sum the reciprocal prime masses on fixed exponent intervals, first taking \(p\) to infinity and then \(\delta\) to zero. A 2,048-rectangle upper sum using rational arithmetic is less than 0.105257. Neither a distribution law for \(\lambda(m)\) nor an assumption of terminal prime absence enters. After the factor \(1/2\), this band costs at most 0.053 in the normalized one-sided lower bound. This prices the twisted term on this band only, not its untwisted companion.

On the nine required records and three larger starts the direct unsigned bound 0.106 passed on 11/12 full windows and 11/12 shorter prime-free interiors. At 9,000,000,001 the 3,505 full-window label incidences had signed sum +0.0003910704 in units of \(N\) and absolute sum 0.0202108231. No eligible label occurred in the 41-site interior. The remaining bands, including the large prime label paired to the small cofactor, must now be estimated jointly at the original prime-deficient start. [Integral certificate and signed-row gate](b1_54_transition_band.py)
