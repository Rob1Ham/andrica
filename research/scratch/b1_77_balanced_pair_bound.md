# B1_77. A stronger bound for nearly equal rough factors

At every sufficiently large prime start the number of rough factor pairs in a fixed strip of smaller-factor exponents of width \(w\) has upper limiting coefficient \((6050/49)w\) in units of \(N=H/\log p\). The previous coefficient was \(128w\). This difference rules out a model that places all the typical prime mass on genuine semiprimes in \((p^{.485},p^{.494}]\) by smaller factor. The wider strip starting at \(p^{.480}\) still fits the sharper estimate. These are unconditional paper deductions. [Previous two-coordinate estimate](b3_02_fermat_centers.md) · [Balanced-semiprime model](b1_76_balanced_transfer.md)

## The bound at an individual start

Let \(H=1+\lfloor2\sqrt p\rfloor\), \(Y=p+H\), \(d=117/800\). Fix \(.475\le A<B\le.5\). Count pairs \((q,r)\) with \(p^A<q\le p^B\), \(p<qr\le Y\), and no prime divisor of either coordinate at most \(p^d\). Neither coordinate needs to be prime. Write the count as \(V_{A,B}\). Then
\[
 \limsup_{p\to\infty} V_{A,B}/N \le (6050/49)(B-A).
\]
The same bound holds on extending the top endpoint from \(\sqrt p\) to \(\sqrt Y\) when \(B=1/2\), by the area calculation below. The estimate has no effective onset here.

In the two-coordinate sieve, impose \(a\mid q,b\mid r\) and put \(X=p/(ab), h=H/(ab)\). In a dyadic piece with left endpoint \(Q\) for \(q\), put \(v=Q/a\). The error against the exact area in B3_02 is bounded by the sum of \(1+h/v+hv/X\) and the largest partial dyadic sawtooth discrepancy at \(X\) or \(X+h\) on scale \(M\ll\sqrt X\). The option to sum by either coordinate gives this last condition even for very unequal \(a,b\).

Use the classical exponent pair \((k,l)=(11/30,8/15)\), obtained by applying \(BA^3\) to \((1/2,1/2)\). On any subinterval of \([M,2M]\) the reciprocal-phase sawtooth sum at \(X\) is
\[
 \ll X^{k/(1+k)}M^{(l-k)/(1+k)} + M^2/X
 \ll 1+ X^{27/82}.
\]
Indeed the absolute derivative scale is \(X/M^2\). The partial-interval sawtooth theorem bounds the first term by the displayed expression and the inverse derivative gives the second. The first power increases with \(M\) since \(l>k\). The same bound applies at \(X+h\asymp X\). Thus the estimate is uniform in the truncated dyadic pieces needed by the lattice count. [Montgomery and Vaughan, Theorem 17.22 and its reciprocal-phase application](https://public.websites.umich.edu/~hlm/math775/ch17.pdf#page=36) · [Graham and Kolesnik on van der Corput's exponent](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

Set \(\theta=27/82\) and take a two-coordinate Selberg square of radius \(R=p^\rho\). Its combined coefficient for each least common multiple \((a,b)\) is \(p^{o(1)}\), supported on \(ab\le R^2\). The total error from the reciprocal sums is bounded by
\[
 p^{\theta+o(1)}R^{2(1-\theta)}.
\]
This follows by summing \((ab)^{-\theta}\) over the support, including the dyadic partition. The remaining errors total \(O(p^{o(1)}R^2(1+p^{.025}))\) since \(h/v=H/(bQ)\) and \(hv/X=HQ/(ap)\). Both are \(o(N)\) whenever \(0<\rho<7/55\), since \((1/2-\theta)/(1-\theta)=14/55\). Such a radius lies below the roughness threshold. The Selberg main term is at most the area divided by \(\frac12\log^2 R-O(\log R)\). The area is \(H((B-A)\log p+o(1))\), including the possible square-root endpoint shift. Letting \(\rho\) increase to \(7/55\) gives the coefficient \(2/(7/55)^2=6050/49\). [Selberg diagonal, divisibility lattice count and endpoint treatment](b3_02_fermat_centers.md)

## Which concentration the estimate detects

At typical prime starts the genuine density of these pairs per unit exponent at \(t\) is \(b_d(t)b_d(1-t)\), where \(b_d(s)=\omega(s/d)/d\). In the narrow strip \((.485,.494]\) both Buchstab arguments lie between 3 and 3.55. There \(.55<\omega(u)<.57\). For the lower bound use \(3\omega(3)=1+\log2\) and \((u\omega(u))'=\omega(u-1)\ge.5\) on this interval. For example \(\omega(v)=(1+\log(v-1))/v\ge.5\) on \([2,3]\) by concavity. The upper bound follows from the same formula on \([2,3]\) and the delay equation thereafter. [Typical factor-pair density](b1_76_balanced_transfer.md)

Let \(w=.009\), \(C=\int_{.485}^{.494}dt/[t(1-t)]\). Erase the weight at every terminal prime and distribute it evenly over the genuine semiprimes in that strip. Each recipient adds one counted pair per unit transferred. The limiting normalized **whole-strip** pair count is at least \(1+w(.55/d)^2>1.127\), whereas the improved cap is \((6050/49)w<1.112\). The older cap admits the transfer even on every fixed substrip: the new limiting density anywhere in the strip is bounded by \((.57/d)^2+1/[4w\cdot.485(1-.485)]<128\), using \(C\ge4w\). The B1_55 rough single-prime upper tests also admit it, since \(3.42+1/[4w(1-.494)]<2/(1-2\cdot.485)\). Both kinds of marked tests outside the strip keep their previous values.

For the wider strip \((.480,.494]\), the model's total density is below 86.69 per unit exponent. It passes the new cap on every fixed subinterval. Even if the lattice error vanished, taking \(R\le p^d\) in the same displayed Selberg main bound only lowers its coefficient toward \(2/d^2>93.50\). Improving the reciprocal-sum exponent alone in this particular bound cannot distinguish that model. The unsifted count of *all* pairs in the strip already detects it: apply the same dyadic lattice estimate with \(a=b=1\) and sum. Its true value is \(Hw\log p+O(p^{27/82+o(1)})\), while the transfer adds exactly the deleted prime mass. A repair retaining the positive transfer would have to cancel this count in the same window. Matching it on every crop and every arithmetic row places additional conditions. The signed balance after imposing these raw observations remains open.

## Finite gate

For each of the 141 prime starts in B1_74, including the nine specified maximal-gap starts and the holdout at 9,000,000,001, count the actual divisors in each strip separately. For each strip move up to 30 units per recipient from the terminal primes. The earlier B1_76 finite gate uses its own cap of 19. All factorizations and cutoffs here are integral, with outward normalized comparisons of width below \(10^{-15}\). The count includes multiple eligible factorizations of one integer.

| Full windows | Genuine failures, old / new | Active transfers | Completely erased | Weighted failures, old / new |
| --- | ---: | ---: | ---: | ---: |
| \((.480,.494]\) | 0 / 0 | 125 | 113 | 0 / 0 |
| \((.485,.494]\) | 0 / 0 | 112 | 64 | 13 / 28 |

At the largest start the narrow strip has 1,052 genuine pairs. Moving all 8,287 prime units gives 9,339 weighted pairs, which passes 128 and fails \(6050/49\) after division by \(wN\). The wider strip has 1,673 genuine and 9,960 weighted pairs and passes both. On the 141 shorter prime-free interiors no mass moved. With their own length in \(N\), wide-strip failures were 6 / 7 and narrow-strip failures were 5 / 5. The theorem concerns full windows. [Reproducible finite gate and exact constant checks](b1_77_balanced_pair_bound.py)
