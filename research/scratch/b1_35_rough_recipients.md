# B1_35. What do frozen divisor and prime-cofactor rows allow?

At each fixed admissible cutoff there is a positive proportion of ordinary prime starts where nonnegative weights on genuine prime-factor incidences can erase all terminal prime mass, preserve every truncated divisor-row sum exactly, and preserve every proper prime-index entry and every semiprime site. The weights can be chosen uniformly bounded along those starts. The construction uses genuine prime triples. The additional requirement that a weight apply to every occurrence of its prime label changes the answer at the exact exponent \(1/4\). Applying one multiplier to every factor at an integer site instead changes it at \(1/3\). The exclusions at these two cutoffs concern transfers using only positive additions to the recipient primes or sites and deletion from terminal primes. Joint signed changes elsewhere have different constraints. [Finite verifier](b1_35_rough_recipients.py) · [Earlier signed-label tests](b1_33_joint_label_rank.md)

## The weighted hypothesis and the missing distinction

Put \(I_p=(p,Y]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(Y=p+H\), \(K=\lfloor p^\kappa\rfloor\) and \(M=\lfloor p/\lfloor p^\gamma\rfloor\rfloor\). Let \(T_j=\sum_{jr\in I_p,\ r\ {\rm prime}}\log r\) and \(B_k=\sum_{k\mid j,\ j\le M}(T_j-H/j)\). B1_31 proves \(\sum_{k\le K}|B_k|=o(H)\) for the original \(\gamma=1/3,\ 0<\kappa<5/18\), or for \(0<\kappa<1/2,\ 0<\gamma<\min(1/3,1/2-\kappa)\). Both imply \(2\kappa<1-\gamma\). Each pair of exponents is fixed before taking the large-start limit. [Divisor estimates](b1_31_visible_cofactor_rows.md) · [Signed identity](b1_34_mobius_tail.md)

Consider the implication from these row estimates plus all ordinary values of proper prime-indexed \(T_j\) to positive terminal mass. In an incidence model the nonnegative multiplier may depend on the pair \((n,r)\) with \(n=jr\). Choose disjoint fixed exponent intervals \([a_0,a_1],[b_0,b_1]\) with \(\kappa<a_0<a_1<b_0<b_1\) and \(a_1+b_1<1-\gamma\). Select genuine incidences \(n=qsr\in I_p\) with \(q,s,r\) distinct primes in which \(q,s\) are in the first and second exponent intervals. The receiving cofactor is \(j=qs\). It lies below \(M\), and its only divisor through \(K\) is 1. Denote the total selected \(\log r\) by \(A_p\).

Give every terminal incidence weight zero and every selected incidence weight \(1+T_1/A_p\), with the original unit weights elsewhere. The gain in divisor row 1 is exactly \(T_1\). None of the receiving cofactors is divisible by \(2\le k\le K\). Thus every \(B_k\) is unchanged, every proper prime-index \(T_j\) is unchanged, and the mass at every semiprime site is unchanged. Each receiving cofactor has signed Möbius coefficient \(w_K(qs)=1\), so the positive signed-tail contribution increases by precisely the lost terminal mass. This constructs a counterexample to the **weighted implication** on ordinary starts. The actual primes in the window still have their original arithmetic locations.

## Positive capacity at ordinary prime starts

Fix a narrow relative shell \([X,(1+\eta)X]\). Use exponents based on \(X\) with strictly interior endpoints so that the actual \(K,M\) conditions hold uniformly there; equivalently trim any prescribed boxes by a fixed arbitrarily small amount. Write \(C=\log(a_1/a_0)\log(b_1/b_0)>0\) for the reciprocal mass of the chosen boxes. Ordinary prime partial summation gives this product because the prime ranges are disjoint. For fixed \(j=qs\), the macroscopic prime number theorem counts \(\log r\) in the shell divided by \(j\), uniformly since \(X/j\gg X^{1-a_1-b_1}\). Summing over \(j\) gives selected mass \((C+o(1))\eta X\). The requirement that \(r\) differ from \(q,s\) discards \(o(X)\) mass: the affected sites are divisible by \(u^2\) for a prime \(X^c<u\ll\sqrt X\) for fixed \(c>0\). Their total log mass is \(O((X^{1-c}+\sqrt X)\log X)\). Multiple selected incidences at one site contribute at most \(\sum_{r\mid n}\log r\le\log n\).

For \(h=\lfloor2\sqrt X\rfloor\), use the reverse interval \([n-h,n)\) to count prime starts whose window contains an interior site \(n\). For any fixed \(e>0\), the short-interval mean-square theorem leaves only \(O_e(X(\log\log X)^2/\log^2 X)=o(X/\log X)\) integers with fewer than \((1-e)h/\log X\) such starts. These exceptions have total selected mass \(o(X)\), and shell endpoint strips of width \(O(h)\) do as well. After switching the prime starts and sites, the mean of \(A_p/H\) over shell primes is at least \((1-e)C/\sqrt{1+\eta}-o(1)\). The forward estimate at two lengths bracketing \(H\) gives \(1/2<T_1/H<2\) outside a vanishing proportion of those starts; arbitrarily small fixed tolerances about one are available by narrowing the bracketing shells. [Zaccagnini, theorem on p. 225](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/84/3/110125/primes-in-almost-all-short-intervals) · [Shell argument with the error bounds](b1_34_mobius_tail.md)

Every selected site is \(X^c\)-rough for fixed sufficiently small \(c>0\). The ordinary dimension-one upper sieve bounds the count of such sites uniformly by \(O_c(H/\log X)\): sieve through \(X^{\min(c/2,1/8)}\) at level \(X^{1/3}\), with individual floor errors bounded by 1. Consequently \(A_p/H\) has a fixed upper bound. Choose \(e,\eta\) small enough that the mean exceeds \(C/2\). A positive proportion of starts then have \(A_p/H>C/4\) and ordinary terminal density in the stated range. The recipient multiplier is at most \(1+8/C\) there. This conclusion applies to each fixed choice of boxes; it makes no simultaneous claim over all cutoffs. [Matomäki and Zuniga-Alterman, Lemma 2.5](https://arxiv.org/html/2405.19063v3#S2.SS3)

## Which changes can use common prime or site weights?

**One weight per prime label.** If \(\kappa<1/4\), choose the boxes also satisfying \(a_1+b_1<1/2\). All receiving partners then exceed \(H\) eventually. Each has exactly one multiple in the full window, so its weight change is consistent across all of its occurrences. Each removed terminal prime likewise occurs just once.

At \(\kappa\ge1/4\) and \(p\ge16\), every \(K\)-rough composite \(j\) is odd and \(j\ge(\lfloor p^{1/4}\rfloor+1)^2>\sqrt p\). A prime \(r\) with only one multiple in the full window must satisfy \(r>H/2>\sqrt p\). Put \(L=\lfloor\sqrt p\rfloor\). The odd integers \(r,j\) are distinct, so \(rj\ge(L+1)(L+3)=L^2+4L+3\), whereas \(Y\le L^2+2L+(2L+2)\). This also excludes square cofactors and covers primes in \((H/2,H]\).

In a fixed interior box, every multiple of any selected \(r\) in the window has cofactor at most \(M\) eventually: all such cofactors are within a factor \(Y/p\) of \(qs\). If there are \(m\ge2\) consecutive cofactor indices, at least \(\lfloor m/2\rfloor\) are even and at most \(\lceil m/2\rceil\) can be selected odd indices. For any nonnegative increments on these prime labels, the gain in row 2 is at least half the gain on the selected incidences. Removal of terminal mass affects only row 1. Hence a common-prime lift placing \(T_1\) on the designated recipients changes row 2 by at least \(T_1/2\) on these ordinary starts.

**One weight per integer site.** For \(\kappa<1/3\), choose both boxes close enough to \(\kappa\) that \(1-a_1-b_1>\kappa\). All three factors then exceed \(K\). On every selected site all three possible cofactors are rough composite pairs. Let \(A'_p\) be the sum over the **distinct sites** of every genuine prime-factor log whose cofactor is retained through \(M\). Then \(A'_p\ge A_p\). Multiply every incidence on each such site by \(1+T_1/A'_p\) and delete the terminal mass. This gives exactly the original divisor rows and proper prime-index entries using one multiplier per integer.

For \(\kappa\ge1/3\) in the admissible auxiliary range, the distinct primes \(q,s>K\) on an eligible site force \(r\le K\) eventually. Otherwise all three exceed \(p^{1/3}\), and at least one exceeds \(p^{1/3}+1\) because \(q,s\) are distinct integers. Their product exceeds \(p+p^{2/3}>Y\) for sufficiently large \(p\). Both other cofactors \(qr,sr\) lie below \(M\) since \(q,s>p^\kappa\) and \(\gamma<\kappa\). They both enter divisor row \(k=r\). A nonnegative site increment gaining \(\log r\) per unit at the intended incidence gains at least \(\log q+\log s\ge2\log r\) per unit across rows \(k\ge2\). Each selected site has only one small partner, so the sum over distinct sites gives at least twice the intended gain, with no cancellation. Thus the twice-counted row gain also rules out an order-\(H\) positive site lift through the cube-root endpoint. Compensating negative changes on other proper labels or sites are outside both arguments.

## Finite gate

The verifier factors the entire window at all nine mandated record starts and at 9,000,000,001. It tests \(A_p/H>C/4\), \(1/2<T_1/H<2\), every divisor index through \(K\), the actual full-window multiplicity of each prime label and preservation of all semiprime sites. The input uses three distinct prime factors, with left-open, right-closed boxes and exact integer-power comparisons. The multiplier uses the true log mass symbolically. Enclosures for reported numeric multipliers have width below \(10^{-12}\) before display rounding.

| Case | \(\gamma,\kappa\) | Exponents for \(q\) and \(s\) | Occupied and passing | Empty | Incidences | Single-hit incidences |
|---|---|---|---:|---:|---:|---:|
| A | \(1/3,1/6\) | (.17,.20], (.21,.24] | 5/10 | 5 | 272 | 272 |
| B | \(1/3,1/4\) | (.26,.29], (.32,.35] | 5/10 | 5 | 204 | 0 |
| C | \(1/12,.41\) | (.414,.430], (.438,.460] | 4/10 | 6 | 96 | 0 |

The incidence counts for the individual starts are

| Start | 7 | 23 | 113 | 1,327 | 31,397 | 370,261 | 492,113 | 1,357,201 | 2,010,733 | 9,000,000,001 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 0 | 0 | 0 | 0 | 1 | 1 | 5 | 0 | 4 | 261 |
| B | 0 | 0 | 0 | 0 | 0 | 3 | 2 | 5 | 6 | 188 |
| C | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 1 | 1 | 92 |

At 9,000,000,001, \(H=189{,}737\) and the window contains 8,287 primes. The following outward bounds give the multiplier that deletes their complete log mass. Extra and even incidences count the additional effects of giving every occurrence of each receiving prime the incidence multiplier.

| Case | Actual triple \((q,s,r)\) | Different receiving primes | Incidence multiplier | Extra incidences | Even incidences | Whole-site multiplier |
|---|---|---:|---|---:|---:|---|
| A | (79,191,596461) | 261 | [54.83014,54.83015] | 0 | 0 | [54.83014,54.83015] |
| B | (691,3041,4283) | 174 | [113.93137,113.93138] | 4,321 | 2,255 | [76.42700,76.42701] |
| C | (14621,36209,17) | 5 | [704.03881,704.03882] | 50,443 | 25,267 | Positive gain on divisor rows |

Independently of the exponent boxes and \(M\), the verifier examined all **23,239** prime-partner incidences with quarter-rough composite cofactor on the nine starts above 16, including repeated cofactor factors. None had a single-hit partner. The additional start 7 had three such incidences and zero singleton partners. Lean also proves the adjacent even cofactor lies in the same full window at every integer start at least 16. For the signed calculation, the two neighboring Möbius coefficients can both be positive. [Kernel-checked neighbor theorem](../../Andrica/RoughCofactorNeighbor.lean) · [Signed coefficients and exact witness](b1_35_partial_cancellation.md) The upper sieve, the finite transfers and the capacity estimates concern the stated data on ordinary starts. A pointwise estimate excluding a genuine prime-free Andrica window remains open.
