# B1_34. Can the positive Möbius tail alone isolate a prime?

The full signed cofactor tail equals \(1-\theta(I)/H+o(1)\) uniformly at the Andrica length. The proposed stronger estimate would majorize it by its positive part and prove that this positive part stays below one. **That majorant exceeds 1.01 at a positive proportion of genuine prime starts**, for every fixed pair of cutoffs admitted below. This is an unconditional paper obstruction using ordinary primes in the stated windows. A conditional argument about an isolated deficient prime start still needs arithmetic specific to that case.

## The exact observable and its harmonic reference

Let \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(z=\lfloor p^\gamma\rfloor\), \(M=\lfloor p/z\rfloor\), \(K=\lfloor p^\kappa\rfloor\). Write \(T_j=\sum_{jr\in I,\ r\ {\rm prime}}\log r\), \(E_j=T_j-H/j\), and \(B_k=\sum_{k\mid j, j\le M} E_j\). B1_31 gives \(\sum_{k\le K}|B_k|=o(H)\) uniformly for the original \(\gamma=1/3,\ 0<\kappa<5/18\), and for \(0<\kappa<1/2,\ 0<\gamma<\min(1/3,1/2-\kappa)\). The parameters are fixed before the limit. [B1_31 row estimates and inputs](b1_31_visible_cofactor_rows.md)

Set \(w_K(j)=\sum_{k\mid j,k\le K}\mu(k)\). Write \(U=H^{-1}\sum_{K<j\le M}(w_K(j))_+T_j\) and \(V=H^{-1}\sum_{K<j\le M}(-w_K(j))_+T_j\). As \(w_K(1)=1\) and \(w_K(j)=0\) for \(1<j\le K\), exchanging finite sums gives exactly
\[
\frac{\theta(I)}{H}+U-V=R(K,M)+\frac1H\sum_{k\le K}\mu(k)B_k,
\qquad R(K,M)=\sum_{k\le K}\frac{\mu(k)}{k}\sum_{m\le M/k}\frac1m .
\]
At \(K=M\) the harmonic expression is exactly 1 by the divisor identity. For general \(K\le M\), the omitted portion is
\[
1-R(K,M)=\sum_{m\le M/K}\frac1m\sum_{K<k\le M/m}\frac{\mu(k)}k.
\]
For any fixed \(A>2\), the classical unconditional bound \(\sum_{k\le x}\mu(k)\ll_A x/(\log x)^A\) and partial summation give a uniform \(O_A((\log K)^{1-A})\) for the inner sum. Thus \(R(K,M)=1+O_A((1+\log(M/K))(\log K)^{1-A})=1+o(1)\). This invocation needs a rate for the Möbius prime number theorem. The row estimate now gives the signed identity in the opening paragraph. [Lee and Leong, unconditional Mertens bounds](https://arxiv.org/abs/2208.06141)

## Gate −1 at genuine prime starts

**Hypothesis tested.** For all sufficiently large primes \(p\), ordinary prime weights at the indicated cutoffs satisfy \(U(p)<1-\delta\), for some fixed \(\delta>0\). This would imply \(\theta(I)/H\ge\delta+o(1)\). Two explicit classes of positive indices already defeat it. They share all the genuine row estimates, since their incidences come from actual factorizations.

1. Each prime cofactor \(K<j\le M\) has \(w_K(j)=1\). On a fixed relative shell around \(X\), trim the exponent range to \(\kappa+s<\log_X j<1-\gamma-s\) for fixed small \(s>0\). Its reciprocal prime mass tends, as \(s\downarrow0\) after \(X\to\infty\), to \(\log((1-\gamma)/\kappa)\).
2. Take \(j=\ell_1\ell_2\ell_3\) with distinct ordered primes \(\log_X\ell_i=\kappa(a,b,c)_i\). In \(0<a<b<c\), \(b+c<1<a+b+c\), all proper subsets are counted by the Möbius sum, giving \(w_K(j)=1-3+3=1\). The exponent of \(j\) is less than \(3\kappa/2<1-\gamma\) in both cutoff regimes. Restrict to closed inner exponent boxes with strict slack at the cutoff boundaries. Reciprocal prime summation on each box gives \(\iiint da\,db\,dc/(abc)\). Fixed finite unions suffice throughout. [Matomäki and Zuniga-Alterman, §2.1](https://arxiv.org/html/2405.19063v3#S2.SS1)

To see the triple mass analytically, restrict \(0<b<1/3\), \(1-2b<c<1-b\), \(1-b-c<a<b\). Integrate in \(a\) and set \(c=1-b-bu\). The mass here is at least
\[
\int_0^{1/3}\int_0^1\frac{\log(1/u)}{1-b-bu}\,du\,db\ \ge\ \frac13.
\]
There is also a certificate with fixed endpoints bounded away from zero. Use cells of side \(1/128\) with lower corners \((i,j,k)/128\), \(1\le i<j<k<128\), \(i+j+k>128\) and \(j+k+2<128\). Use half-open cells for unique assignment. Their cutoff slack is at least \(1/128\). The 22,820 cells have combined mass at least \(\sum 1/((i+1)(j+1)(k+1))>0.33963\) by integrating the minimum in each coordinate. Adjacent cells can share endpoints, a measure-zero boundary. The verifier rounds each rational summand **down** to units of \(10^{-23}\). Thus the combined limiting coefficient of these classes is at least
\[
C_*=\log((1-\gamma)/\kappa)+0.33963.
\]
The ratio inside the logarithm exceeds 2 in the auxiliary regime and \(12/5\) in the original regime. Even the weaker ratio 2 gives \(C_*>1.03277\). For the two tested cutoffs the bounds are \(1.32045\) and \(1.14421\), respectively. These are long-average coefficients and lower bounds for the prime-start limsup, allowing arbitrarily small fixed trimming and shell losses.

**Why this average reaches prime starts.** Fix a short relative shell \([X,(1+\eta)X]\) and \(h=\lfloor2\sqrt X\rfloor\). Freeze the selected cofactor exponents at \(X\), using the prime range with slack and the fixed triple cells. Their inequalities persist for every prime start in the shell once \(X\) is sufficiently large. At a site \(n\) define \(A(n)=\sum_{n=jr,\ j\ {\rm selected},\ r\ {\rm prime}}\log r\). Each \(r\mid n\) has just one \(j\), so \(0\le A(n)\le\log n\), even when several incidences share a site. Over the shell the ordinary prime number theorem on \(X/j<r\le(1+\eta)X/j\) gives
\[
\sum_n A(n)=(C+o(1))\eta X,
\]
where \(C\) is the reciprocal prime mass limit of the selected cofactor sets. The relative error is uniform because \(X/j\gg X^{c_0}\) for a fixed \(c_0>0\). Discarding an endpoint strip of \(O(h)\) sites costs \(O(h\log X)=o(X)\).

For every remaining integer \(n\), anchors \(p\in[n-h,n)\) in the shell give \(n\in I_p\). The square-root length is within the range of Zaccagnini's unconditional mean-square theorem with \(\varepsilon(X)=0\). It bounds the integral of \(|\pi(t)-\pi(t-h)-h/\log t|^2\) on \([X,2X]\) by \(O(Xh^2(\log\log X)^2/\log^4X)\). For fixed \(e>0\), at most \(O_e(X(\log\log X)^2/\log^2X)=o(X/\log X)\) integers \(n\) have fewer than \((1-e)h/\log X\) such prime anchors. Here \(h\) is integral, so the observed count is constant between successive integers, changing interval endpoint convention costs at most one and \(\log t=\log X+O(1)\). The bad sites cost \(o(X)\) in \(A(n)\). The shell has \((1+o(1))\eta X/\log X\) prime starts and \(h\le H_p\le(\sqrt{1+\eta}+o(1))h\). Switching the order of summation lower bounds the prime-start mean of the **selected** positive mass divided by \(H_p\) by \((1-e)C/\sqrt{1+\eta}-o(1)\). [Zaccagnini, *Primes in almost all short intervals*, theorem on p. 225](https://matwbn.icm.edu.pl/ksiazki/aa/aa84/aa8432.pdf#page=1)

**Positive proportion.** All prime factors of a selected \(n=jr\) exceed \(X^c\) for some fixed \(c>0\) depending on the cutoffs and inner boxes. The dimension-one upper sieve on \(I_p\) gives \(O_c(H_p/\log X)\) such sites, uniformly over the shell. For example, sieve through \(X^{\min(c/2,1/8)}\) with level \(X^{1/3}\). The moduli have counts \(H_p/d+O(1)\), so their total remainder through that level is \(o(H_p/\log X)\). Multiplying by \(A(n)\le\log n\) uniformly bounds the normalized selected mass by a constant depending only on the fixed choices. Choose trimming, \(e\), and \(\eta\) so that its prime-start mean exceeds 1.02. This gives a positive proportion of shell primes with \(U>1.01\). For each fixed tolerance, forward application of the same mean-square theorem at two fixed lengths bracketing \(H_p\) shows \(\theta(I_p)/H_p\) lies within that tolerance of one except at \(o(X/\log X)\) starts. Cover the shell by a fixed finite number of sufficiently narrow relative subshells for this bracketing. Forward counts are the backward counts at translated endpoints, and \(\log r=\log X+O(1)\). Equivalently one may choose the tolerance tending to zero sufficiently slowly. Therefore a positive proportion have ordinary prime density, \(U>1.01\), and, by the signed identity, \(V>1.005\) for all sufficiently large \(X\). No assumption on primes inside an isolated deficient window enters the argument. [Matomäki and Zuniga-Alterman, linear upper sieve, Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3)

## Gate 0 on actual factorizations

Use cutoffs A \(=(1/3,1/4)\) and B \(=(1/12,41/100)\), in the order \((\gamma,\kappa)\). Factor every site, enumerate each distinct prime divisor \(r\) once and attach \(j=n/r\le M\). The class is \(\Omega(j)\) with multiplicity. All nine record windows additionally check every \(w_K(j)\) against an independent divisor loop and verify the integer log coefficients with the signed row sum. The script certifies the primality of the individually supplied starts. It records failures of \(U<0.95\) and \(U<1\), plus the separate finite diagnostic \(|\theta/L+U-V-R|>0.10\). Here \(L=H\) for full windows and \(L=p^+-p-1\) for genuinely prime-free interiors. For the latter all observed masses use \(L\), with the same cutoffs as their full window. No \(o(L)\) row estimate is asserted for the interiors. [Reproducible verifier](b1_34_mobius_tail.py)

| Prime start | \(H\) | Interior \(L\) | Full \(\theta/H\) | A \(U\) | A \(V\) | B \(U\) | B \(V\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 3 | .827141 | .981017 | .000000 | .298627 | .000000 |
| 23 | 10 | 5 | .680128 | .620456 | .000000 | .340120 | .230259 |
| 113 | 22 | 13 | .441790 | .837352 | .404440 | .816067 | .247969 |
| 1,327 | 73 | 33 | .495002 | 1.260961 | .458354 | .953341 | .671169 |
| 31,397 | 355 | 71 | .875591 | .952291 | 1.232533 | 1.104526 | .927694 |
| 370,261 | 1,217 | 111 | .916732 | 1.276733 | 1.213380 | 1.270972 | 1.327873 |
| 492,113 | 1,404 | 113 | .914947 | 1.339735 | 1.061317 | 1.382480 | 1.231902 |
| 1,357,201 | 2,330 | 131 | .939436 | 1.229779 | 1.185477 | 1.329728 | 1.286078 |
| 2,010,733 | 2,837 | 147 | .961851 | 1.338677 | 1.325352 | 1.396729 | 1.387677 |
| 9,000,000,001 | 189,737 | 41 | 1.001081 | 1.918858 | 1.928792 | 2.165431 | 2.149927 |

Each count triple below gives \(U\ge.95, U\ge1, |\theta/L+U-V-R|>.10\), in that order. The primary set is every prime in \([1000,20000]\), the disjoint holdout every prime in \([10000001,10002000]\). The low-density subset requires \(P\log p/H<0.803\), where \(P\) is the observed full-window prime count. It includes 170 primary starts and none in the holdout. The record and primary groups overlap at 1,327. Adjacent starts in the holdout have overlapping windows.

| Group | Starts | Full A | Full B | Interior A | Interior B |
|---|---:|---|---|---|---|
| Nine records | 9 | 7, 5, 4 | 6, 5, 3 | 8, 8, 8 | 6, 6, 9 |
| Primary | 2,094 | 574, 301, 217 | 484, 248, 308 | 774, 731, 2047 | 810, 775, 2051 |
| Primary low-density subset | 170 | 138, 106, 29 | 120, 90, 43 | 88, 84, 161 | 87, 83, 168 |
| Holdout | 121 | 121, 121, 0 | 121, 121, 0 | 66, 66, 118 | 81, 80, 113 |
| Large start | 1 | 1, 1, 0 | 1, 1, 0 | 1, 1, 1 | 1, 1, 1 |

Over the full holdout, the observed minima and maxima rounded to five decimals are \(1.42728,1.45752\) for A and \(1.51961,1.57525\) for B. At the largest start the actual finite harmonic references are .993860 and 1.019016. The full signed reference discrepancies are −.002712 and −.002430. Its 41-site interior has \((U,V)=(2.348697,2.398117)\) and \((2.150046,1.328992)\). Its short-length discrepancies have much larger magnitudes, 1.043280 and .197962.

**Which cofactors carry the budgets?** Each vector gives the arithmetic mean of the normalized full-window masses in the order \(\Omega(j)=1,2,3,\ge4\), rounded to three decimals. Rows average across starts, with an equal weight per start.

| Start set | Cutoffs | Positive \(U\) by class | Negative magnitude \(V\) by class |
|---|---|---|---|
| Primary | A | .815, .057, 0, 0 | 0, .274, .310, .194 |
| Primary | B | .649, .008, .054, .151 | 0, .390, .315, .174 |
| Holdout | A | .936, .064, .081, .360 | 0, .440, .565, .460 |
| Holdout | B | .733, .007, .169, .635 | 0, .562, .532, .473 |
| Large start | A | .969, .072, .135, .743 | 0, .541, .710, .677 |
| Large start | B | .780, .010, .247, 1.128 | 0, .656, .637, .857 |

Prime indices always contribute on the positive side. For a squarefree semiprime \(j=ab>K\), the sign is \(1-1_{a\le K}-1_{b\le K}\). A repeated-prime semiprime \(a^2>K\) has coefficient \(1-1_{a\le K}\). Composites with three or more prime factors contribute on both sides. Their positive contribution alone is 1.3754 at the large start with B. Finite absence of positive triple indices in primary A is compatible with the asymptotic triple contribution above.

Run `python3 -B research/scratch/b1_34_mobius_tail.py`. Exponent cutoffs are integer-verified, segmented factorization reconstructs each site, and logarithms have certified width \(10^{-20}\) using 55-digit correctly rounded decimal logs with checked neighbors. B1_31 supplies outward-rounded harmonic enclosures, including an Euler–Maclaurin remainder beyond 4,000. All threshold decisions are disjoint from their enclosure boundaries, each normalized aggregate interval has width below \(10^{-13}\), and each normalized class interval has width below \(10^{-14}\). The separate table means floor each lower endpoint to units of \(10^{-23}\) before averaging.

## Decision

Retire the uniform positive-part majorization. The analytic obstruction applies at arbitrarily large prime starts with ordinary prime density, and the finite experiment separates the sources of the cancellation. For a hypothetical sequence of empty Andrica windows the signed identity would instead force \(U-V=1+o(1)\). The remaining target is an **independent pointwise constraint on this signed excess** at exceptionally prime-deficient starts. A statement estimating \(U-V\) from its observed terminal prime count alone returns the identity. Reopen this route when a specific cofactor subclass or correlation provides a uniform deficit with controlled remainder in that exceptional case.
