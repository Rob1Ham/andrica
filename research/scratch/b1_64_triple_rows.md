# B1_64. Two prime factors can be counted at every start

Let \(I=(p,p+H]\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), \(z=1/6\), and \(v=.19\). In each row fix two primes \(p^z<q\le p^v<b\le p^{.39}\), where the middle inequality means \(b>p^v\). Count *all* integers \(c\) with \(qbc\in I\). Always \(c>b\) for sufficiently large \(p\). When \(c\) is prime this produces one distinct eligible triple. Define \(e(x)=x(1-x)^{42}-(1-x)x^{42}\) and
\[
 A(t,u,s)=t-e(t)-2e(u)-2e(s).
\]
With \((t,u,s)=(\log q,\log b,\log c)/\log(qbc)\), this is the credit of the triple in B1_63. Use the same positive formula on unrestricted partners. All estimates in this note are unconditional paper deductions. [Definition of the triple credit](b1_63_marked_composites.md)

## Uniform count with an integer third factor

Write \(M_p=H\sum_q 1/q\sum_b1/b\). If \(x,y\) are any common endpoints in \([p,p+H]\), \(|a_q|,|d_b|\le1\), and \(D=p^{.03-\epsilon}\) for fixed \(0<\epsilon<.03\), then for some \(\delta>0\)
\[
 \sum_{k\le D}\left|\sum_{q,b}a_qd_b
 \left(\left\lfloor {y\over qbk}\right\rfloor-
 \left\lfloor {x\over qbk}\right\rfloor-{y-x\over qbk}\right)\right|
 \ll_\epsilon p^{1/2-\delta}.                                           \tag{1}
\]
This permits arbitrary common prime-label masks and arbitrary signs on the cofactor divisor \(k\). To see why, absorb the sign for each \(k\) into its coefficient and group \(qk\) on one side and \(b\) on the other. The convolution coefficient is divisor-bounded. On a dyadic box put \(i=\log_p(qk)\), \(j=\log_p b\), \(\beta=i+j\), up to \(O(1/\log p)\). The separated sawtooth estimate uses \(i+2j<1\), \(3i+2j<3/2\) and \(\beta<3/4\). At the largest exponents the three left sides are at most \(1-\epsilon,1.44-3\epsilon,.61-\epsilon\). The estimates retain slack near \(\beta=1/2\). Below that transition the floor error bounded by one suffices. The Fourier endpoint difference gains a factor bounded by \(\min(1,K H/p^\beta)\) on a frequency block of length \(K\), also for any shorter common crop. These are exactly the four exponent estimates in B3_04. Sum dyadic boxes and absorb the divisor bound into the power saving. [Endpoint and frequency calculation](b3_04_factorable_sieve.md) · [Robert and Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

Taking \(k=1\) gives \((.0942253935\ldots+o(1))H\) incidences in every full window, since \(M_p/H\to\log(v/z)\log(.39/v)\). To price these incidences, apply partial summation in the two prime-label coordinates to (1). Freeze \(s=1-t-u\), \(t=\log_p q\), \(u=\log_p b\). Using \(qbc\in I\) changes each coordinate by \(O(H/(p\log p))\), and the weights and their derivatives are bounded on this compact rectangle. The reciprocal-prime sums converge by Mertens' theorem. Thus at every start
\[
 {1\over N}\sum_{q,b,c:\,qbc\in I}{A(t_q,t_b,t_c)\over\log c}
  =\mathcal M+o(1),\qquad
 \mathcal M=\int_z^v\int_v^{.39}
 {A(t,u,1-t-u)\over tu(1-t-u)}\,du\,dt .                           \tag{2}
\]
The left side uses the actual logs relative to the product. The certified range for the integral is \([.0312270815,.0312286111]\). Below the middle cutoff \(3/8\) it is \([.0291433631,.0291448900]\), and the extension contributes \([.0020837183,.0020837211]\).

The remaining lower estimate is now explicitly signed. A uniform liminf of at least \(-.00122\) for
\[
 {1\over N}\sum_{q,b,c:\,qbc\in I}
 {A(t_q,t_b,t_c)\over\log c}\big(\log c\,1_{c\ {\rm prime}}-1\big)       \tag{3}
\]
would give more than \(.030N\) credit eventually. The upper trial \((J_v+T)/N\le2.826\) at the same start is also open. An eventual positive conclusion would still require a finite bridge.

## Two tests of how much the row estimate supplies

* At \(u>3/8\), \(qb>p^{13/24}\), and each row contains at most one integer partner eventually. Give a row its continuous reference \(m_{qb}=H A(t,u,1-t-u)/(qb(1-t-u)\log p)\). At most \(O(H)\) rows are occupied since each site has boundedly many such labels. Their total reference is \(O(Hp^{-1/24}/\log p)=o(N)\). Empty rows alone therefore contribute \((\mathcal M_{\rm ext}+o(1))N\) to the sum of absolute row errors, exceeding the entire \(.00122N\) allowance. A signed bound across rows can still hold.
* Equation (1) gives a positive population of *genuine composite* partners surviving a power cutoff. Apply the dimension-one lower linear sieve at \(p^{.0075}\) and the upper sieve for primes at \(D^{1/2}\). The sequence counts incidences, the local density is \(1/k\), and (1) supplies the total remainder. Let \(\epsilon\downarrow0\) after taking the limiting bounds. The normalized lower and upper coefficients respectively tend to \((M_p/H)2\log(3)/.03\) and \((M_p/H)2/.03\), since \(s\to4\) and \(s=2\). Subtracting gives a liminf **above \(.61945\)** for the number, divided by \(N\), of incidences with composite \(c\) and all its prime divisors greater than \(p^{.0075}\). Repeated incidences count with their actual label multiplicity. [Linear sieve normalization](b1_24_prime_deficit.md)

## Direct finite checks

Factor each full window at the nine record starts and 129 distributed starts from \(10^3\) to \(10^7\), with holds at \(10{,}000{,}019\), \(1{,}300{,}000{,}003\), and \(9{,}000{,}000{,}001\). Deduplication gives 141 starts. Repeat on their 141 strictly prime-free interiors, normalizing by the actual length over \(\log p\). Numerical enclosures for discrete scores have width below \(10^{-15}\). A separate directed midpoint bound encloses each continuum integral. The verifier can print every failure. [Reproduce the gates](b1_64_triple_rows.py)

| Predicate | Full windows passing | Short interiors passing |
| --- | ---: | ---: |
| Actual triple credit at least \(.030N\) | 34/141 | 15/141 |
| Actual credit minus discrete continuous-length reference at least \(-.001N\) | 92/141 | 46/141 |
| Integer-carrier score minus that reference at least \(-.001N\) | 126/141 | 74/141 |
| Frozen prime score minus integer-carrier score at least \(-.001N\) | 93/141 | 87/141 |

At \(p=9{,}000{,}000{,}001\), the full window of length 189,737 has 6,629 rows, 15,319 integer partners and 1,245 prime partners. The normalized reference using the actual two prime labels is 0.026928874. Rounding to integer partners gives 0.026846558, replacing their reference by the observed prime count gives 0.026808654, and using exact product weights gives 0.026808642. At this height the largest loss relative to (2) is already present in the discrete prime-label ranges. The sample gives no onset for (3).
