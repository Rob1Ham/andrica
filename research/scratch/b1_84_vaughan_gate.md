# B1_84. Finite Vaughan decomposition on actual prime-partner rows

At \(p=287347\) the centered weighted \(\Lambda-1\) excess in the smaller-prime sector \((p^{.40},p^{.47}]\) is \(+0.065663\). Its centered Type I contribution after subtracting the integer reference is \(+0.141909\), and its Type II contribution is \(-0.076246\). At \(p=359761\) the corresponding contributions are \(-0.045130\) and \(+0.117067\). Assigning the sign or magnitude of the observed sector excess to Type II alone already fails at genuine starts. The finite reference uses a second interval of length \(8H\) with exactly the same left endpoint and prime labels.

## Measured quantities

For \(H=1+\lfloor2\sqrt p\rfloor\) and \(L=H,8H\), use all primes \(p^{.40}<q\le p^{.47}\). Write \(C_q(L)=\{k>q:p<qk\le p+L\}\), \(w_q=1+2\log q/\log p\), and \(W_q=w_q/\log(p/q)\). This \(w_q\) is exactly B1_80's frozen score on the sector. Define \(T_L(f)=(\log p/L)\sum_q W_q\sum_{k\in C_q(L)}f(k)\) and \(\Delta T=T_H-T_{8H}\). The widths have separate normalizations. Equivalently, the unnormalized contrast uses \(1_H-\tfrac18 1_{8H}\) and then divides by \(N=H/\log p\). Both include all their actual integer endpoints. [Original sector and frozen weights](b1_80_semiprime_sectors.md)

The prime-partner excess \(E_L\) uses \((\log p/L)\sum_q(w_q\#\{k\in C_q(L):k\text{ prime}\}-W_q|C_q(L)|)\). The weighted von Mangoldt excess \(A_L=T_L(\Lambda-1)\) satisfies the exact relation
\[
 A_L-E_L = T_L\big(\Lambda\,1_{\text{proper prime powers}}\big)
   + \frac{\log p}{L}\sum_q W_q
      \sum_{\substack{k\in C_q(L)\\ k\ {\rm prime}}}\log\!\frac{qk}{p} .
\]
Both corrections are nonnegative at each individual width. They can have either sign after the short-minus-long subtraction.

Take \(U=V=\lfloor p^{8/125}\rfloor\). With Dirichlet convolution and \(\ell(k)=\log k\), evaluate
\[
 I=\mu_{\le U}*\ell-\mu_{\le U}*\Lambda_{\le V}*1+\Lambda_{\le V},\qquad
 II=B_U*\Lambda_{>V},\qquad
 B_U(a)=1_{a=1}-\sum_{d\mid a,\ d\le U}\mu(d).
\]
The script checks \(I(k)+II(k)=\Lambda(k)\) separately at each rational prime's logarithm for every encountered cofactor \(k\). Thus \(A_L=T_L(I-1)+T_L(II)\). For the raw centered logarithmic moment, \(\Delta T(\Lambda)=\Delta T(I)+\Delta T(II)=\Delta A+\Delta T(1)\). For example at 287347 the floor-population contrast \(\Delta T(1)\) is \(+0.010905\); the raw centered \(\Lambda\) moment is \(+0.076569\). The script reports the latter quantities independently at every start.

## Exact counts and centered contributions

All entries are dimensionless. The two prime-count columns give the actual \((q,k)\) prime-partner incidences in \(H\) and \(8H\); the weight \(w_q\) varies across them. \(E_H\) compares the short window to its own integer-site reference. \(\Delta E,\Delta A,\Delta T(I-1),\Delta T(II)\) give the finite centered comparison. The \(8H\) row overlaps the entire short row. No limiting formula for the reference is used.

| \(p\) | \(U\) | Prime labels | Prime partners \(H/8H\) | \(E_H\) | \(\Delta E\) | \(\Delta A\) | \(\Delta T(I-1)\) | \(\Delta T(II)\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 0 | 0 / 0 | 0 | 0 | 0 | 0 | 0 |
| 23 | 1 | 0 | 0 / 0 | 0 | 0 | 0 | 0 | 0 |
| 113 | 1 | 1 | 2 / 7 | .361002 | .458362 | .365888 | −.229207 | .595095 |
| 1,327 | 1 | 3 | 4 / 17 | .278626 | .323542 | .279000 | −.019590 | .298590 |
| 31,397 | 1 | 13 | 9 / 69 | .022085 | .026730 | .037665 | −.061850 | .099515 |
| 370,261 | 2 | 41 | 26 / 196 | .014928 | .033955 | .037399 | −.013615 | .051014 |
| 492,113 | 2 | 49 | 31 / 232 | .002068 | .026590 | .033646 | .016807 | .016839 |
| 1,357,201 | 2 | 74 | 49 / 356 | .058695 | .055833 | .049645 | −.012462 | .062107 |
| 2,010,733 | 2 | 89 | 55 / 431 | .006065 | .010277 | .016266 | −.013634 | .029900 |
| 287,347 | 2 | 37 | 28 / 193 | .094596 | .073204 | .065663 | .141909 | −.076246 |
| 637,883 | 2 | 53 | 34 / 268 | .020909 | .009918 | .009046 | .007157 | .001889 |
| 638,159 | 2 | 53 | 31 / 270 | −.029019 | −.041773 | −.043152 | .015487 | −.058638 |
| 359,761 | 2 | 41 | 29 / 205 | .064663 | .068353 | .071937 | −.045130 | .117067 |
| 1,000,000,007 | 3 | 1,409 | 845 / 6,950 | −.012208 | −.014788 | −.014862 | −.003477 | −.011385 |
| 9,000,000,001 | 4 | 3,731 | 2,365 / 18,765 | .003301 | .003846 | .003962 | −.004045 | .008007 |

At 637883 and its comparison start 638159 the 34 and 31 short-window counts reproduce the B1_80 values. The \(H\)-only differences \(A_H-E_H\) at these two starts are about .008123 and .008104. One proper prime-power partner in each window accounts for about .008031 and .008030. The remaining positive prime-log corrections are .000092 and .000074. At 359761 the two short prime powers account for .016643 and prime-log drift adds .000149.

Among the 13 nonempty sectors, the sign of \(\Delta T(II)\) opposes \(\Delta A\) once, at 287347. The magnitude of the centered Type I excess exceeds that of centered Type II twice, at 287347 and 637883. These tests concern normalized signed differences between two finite intervals. All 15 original decompositions, including both empty sectors, reproduced the direct logarithmic mass.

## Cutoff effects

At \(U=1\), every \(a>1\) has \(B_1(a)=-1\). Pointwise \(II(k)=\Lambda(k)-\log k\). At \(U=2\), \(B_2(a)=-1\) for odd \(a>1\) and \(0\) for even \(a\) and for \(a=1\). Thus Type II has only negative or zero summands before centering at all nine records and all four B1_80 controls. For example the *uncentered* \(T_H(II)\) values at 287347, 637883, 638159, and 359761 are respectively \(-1.437211,-1.482891,-1.568226,-1.307722\). Subtracting the observed \(8H\) contribution accounts for the smaller centered quantities in the table.

At \(U=3\) or 4 and \(a>1\), \(B_U(a)=-1+1_{2\mid a}+1_{3\mid a}\), positive on multiples of six, negative on integers coprime to six, and zero otherwise. The coefficient at 4 is unchanged since \(\mu(4)=0\), although \(\Lambda(4)\) moves to the small factor sum when \(V=4\). At \(10^9+7\) the short window has 4,314 positive and 8,657 negative nonzero \((q,a,b)\) terms in the Type II convolution. Its signed \(T_H(II)\) is \(-.824586\), against the absolute sum \(T_H(|B_U|*\Lambda_{>V})=2.444161\). These signs are detected on the actual factor pairs.

At \(9\cdot10^9+1\), \(H=189737\). There are 30,444 short-row integer incidences, including 2,365 prime and five proper prime-power partners. Type II has 12,276 positive and 24,493 negative subproducts in the short rows. Its signed value is \(-.905974\), against an absolute sum of \(2.725053\). The observed \(8H\) reference has 243,352 integer incidences and 18,765 prime partners, and \(T_{8H}(II)=-.913981\).

## Verification

All cutoff and divisibility tests use integer powers and exact integer arithmetic. A smallest-prime-factor sieve factors the cofactor. For each rational prime \(\ell\mid k\), the coefficient in \(\mu_{\le U}*\log\) is computed as \(\sum_{d\mid k,\ d\le U}\mu(d)v_\ell(k/d)\); the other pieces enumerate prime powers \(\ell^j\mid k\) and the appropriate cofactor Möbius sum. The sum of the coefficients must equal \(1_{k=\ell^j}\). This equality has zero tolerance. At each of the nine records and four comparison starts the verifier also factors every original site through \(p+8H\), independently checking both widths' integer incidences, prime partners and higher prime powers.

For numerical weights, each prime logarithm is bounded on the \(10^{-20}\) grid. The script verifies that the sum of absolute integer prime-log coefficients of each log term at each observed \(k\) is at most 200, then propagates the resulting error and the frozen-weight errors with outward integer interval arithmetic. Every normalized interval, including the width contrasts, has width less than \(10^{-10}\). The table rounds their midpoints to six decimal places. The two empty sectors test the endpoint convention. This finite decomposition gives no pointwise bound on Type II or on the conjecture's worst gap. [Executable gate](b1_84_vaughan_partners.py)
