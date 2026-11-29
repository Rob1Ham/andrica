# B3_06. Large prime factors at neighboring sites

Let \(p\) be an integer tending to infinity, \(H=1+\lfloor2\sqrt p\rfloor\), and \(Y=p+H\). A site \(n\in(p,Y]\) is marked if its greatest prime factor \(q\) exceeds \(H\). Call the mark clipped if also \(q\le p^{199/200}\). A prime above \(H\) hits one site at most, and \(H^2>Y\) for \(p\ge2\), so there is at most one such prime per site. Every clipped site is a composite \(n=jq\) with \(p^{1/200}<j<Y/H\).

Fix any function \(1\le W(p)=o(\log p)\). Uniformly over integers \(1\le w\le W(p)\) and **all** residue classes \(a\bmod w\), let \(L\) be the number of sites in the class. The following strict rational lower bounds hold eventually. An edge counts two consecutive positions in that progression, of difference \(w\). The second column uses the additional prime-divisor estimate B1_41.

| Fraction of the \(L\) positions | All stated progressions | Whole window, \(w=1\), with B1_41 |
|---|---:|---:|
| Marked sites | 0.53249 | 0.60296 |
| Edges between marked sites | 0.06499 | 0.20593 |
| Clipped sites | 0.51239 | 0.58286 |
| Edges between clipped sites | 0.02479 | 0.16573 |

In particular each sufficiently large Andrica window contains more than \(0.16573H\) consecutive pairs of genuine composites \(jq,j'q'\) with \(j'q'-jq=1\), coprime cofactors exceeding \(p^{1/200}\), and distinct single-hit primes. This necessary local pattern also occurs at ordinary starts. The estimates give no effective starting height or direct lower bound on the prime count.

## Valuations at the actual height

Set \(g=(a,w)\), \(k=w/g\). After dividing each site by \(g\), the resulting integers \(m_i=m_0+ki\), \(0\le i<L\), are coprime to \(k\). The following quotient is an integer:
\[
 B=\frac{\prod_{i<L}m_i}{\prod_{\ell\nmid k}\ell^{v_\ell(L!)}} .
\]
Products and valuations here use primes \(\ell\). For every \(\ell\nmid k\), the indices with \(\ell^e\mid m_i\) form one class mod \(\ell^e\), so their count minus \(\lfloor L/\ell^e\rfloor\) is zero or one. For \(\ell\mid k\) numerator and denominator have valuation zero. At \(w=1\) this gives \(B=\binom{p+H}{H}\).

The primes \(\ell\le H\) have total log weight \(O(\pi(H)\log Y)=O(H)\) in \(B\), because each power-level carry is at most one. Each larger prime occurs once if it marks a site. Such primes exceed \(g\) and \(L\) for large \(p\), so they survive division by \(g\) and the factorial. Moreover
\(\sum_{\ell\mid k}v_\ell(L!)\log\ell\le L\sum_{\ell\mid k}\log\ell/(\ell-1)\le L\log k\).
Stirling's estimate, \(L=H/w+O(1)\), and \(p<n\le Y\) give
\[
 \sum_{i\text{ marked}}\log q_i
 =\tfrac12 L\log p+O(H+L\log(2w)).
\]
The absolute implied constant covers every class, including \(a=0\). The error is \(o(L\log p)\) for \(w=o(\log p)\). This measures the full factorization at the actual sites, regardless of the proper divisor a cover chooses. The repository already proves the binomial prime-detection equivalence and uniqueness of a large multiple. [Existing binomial equivalence](../../Andrica/Counterexample.lean) · [Earlier carry decomposition](../../Andrica/HyperbolicBinomialEquiv.lean)

## The upper tail and the edge count

Write \(A(u)\) for the number of class sites with prime factor \(q>p^{1-u}\). For \(0\le u\le t=7/60\), uniformly in \(u,w,a\),
\[
 A(u)/L\ \le\ 2\log(1/(1-2u))+o(1).
\]
Indeed \(n=giq\) with \((i,k)=1\) and \(i<(Y/p)p^u/g\le2p^u\). For each such \(i\), \(q\) lies in the real interval \((p/(gi),Y/(gi)]\) and a single reduced class modulo \(k\). Montgomery–Vaughan give the upper bound \(2H/[gi\varphi(k)\log(H/(wi))]\), since \(H/(wi)>1\) uniformly at large \(p\). Enlarging the \(i\)-range to \(2p^u\) includes boundary cofactors at no leading cost. [Montgomery–Vaughan, Theorem 2, inequality (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

Möbius inversion and the harmonic-sum estimate give, uniformly for \(x\ge1\),
\[
 \sum_{i\le x,\ (i,k)=1}1/i=(\varphi(k)/k)\log x+
 O(\tau(k)(1+\log(2k))).
\]
When \(x<k\), the omitted divisors \(d\mid k\), \(d>x\), contribute at most \(\sum_{d\mid k,d>x}(\log d)/d\) to the log approximation. Partial summation against \(1/\log(H/(wi))\) costs \(O(\tau(k)(1+\log(2k))/\log p)\) in the harmonic sum. After multiplying by \(k/\varphi(k)\) this is \(o(1)\), uniformly for \(k\le\log p\), since \(\tau(k)=k^{o(1)}\) and \(k/\varphi(k)\le\tau(k)\). The remaining integral is \(\log(\log(H/w)/\log(H/(2wp^u)))=\log(1/(1-2u))+o(1)\). Replacing \(L\) by \(H/w\) costs \(o(1)\) after normalization. At \(u=0\) the \(o(1)\) allows primes in the window.

Each marked \(\log_p q\) contributes at most \(1-t\) plus the area of its upper-tail indicator on \([0,t]\), with an extra \(\log_p(Y/p)\) for \(q>p\). Thus the marked fraction is at least \(m_0-o(1)\), where
\[
 I(t)=2t+(1-2t)\log(1-2t),\qquad
 m_0=(1/2-I(t))/(1-t)=0.5324970872\ldots.
\]
Removing \(q>p^{199/200}\) costs at most \((2\log(100/99)+o(1))L\), leaving a fraction at least \(m_c-o(1)\), \(m_c=0.5123964155\ldots\). A length-\(L\) binary sequence with \(C\) occupied sites has at most \(L-C+1\) occupied runs, hence at least \(2C-L-1\) occupied edges. At index distance \(s\) the intersection count similarly gives at least \(2C-L-s\) pairs for \(1\le s<L\). For a reduced class, any common prime of two neighboring cofactors divides \(w\), while each cofactor is coprime to \(w\).

## Adding B1_41 on the whole window

For each fixed \(1/2<\theta<3/5\), B1_41 gives power-saving discrepancy for the ordinary von Mangoldt weighted multiple counts through \(p^\theta\), uniform in the upper cutoff. Write \(D_d=\lfloor Y/d\rfloor-\lfloor p/d\rfloor\). Subtracting prime-power terms \(d=\ell^e\), \(e\ge2\), in this range costs \(O(p^{\theta/2}\log^2 p)\) in discrepancy by \(|D_d-H/d|\le1\). Partial summation by \(1/\log q\) on \((H,p^\theta]\), together with Mertens' reciprocal-prime sum, gives
\[
 H^{-1}\sum_{H<q\le p^\theta}D_q=\log(2\theta)+o(1).
\]
Each contributing prime hits once at a distinct site. Partial summation or Mertens' weighted sum similarly gives log mass \((\theta-1/2+o(1))H\log p\) in this band. Subtract it from the binomial mass above. Primes exceeding \(p^\theta\) must supply \((1-\theta+o(1))H\log p\). [Prime-divisor cutoff estimate](b1_41_prime_divisor_cutoff.md)

Apply the same upper-tail integral on this latter group for \(t=19/200\), and add the disjoint band count. The lower limit of the marked fraction is at least \(\log(2\theta)+(1-\theta-I(t))/(1-t)\). Taking \(\theta\uparrow3/5\) **after** the large-height limit gives
\[
 m_*=\log(6/5)+(2/5-I(19/200))/(1-19/200)
 =0.6029668997\ldots .
\]
The clipped fraction has lower limit at least \(m_*-2\log(100/99)=0.5828662280\ldots\). The two neighbor fractions follow by the same binary path count. This use of B1_41 concerns \(w=1\) only.

One can also remove the bottom of the large-prime range. From the clipped set discard \(H<q\le p^{0.54}\), costing \((\log(1.08)+o(1))H\). This gives more than **\(0.50590H\) sites and \(0.01181H\) consecutive pairs** with \(p^{0.54}<q\le p^{199/200}\); each full cofactor lies between \(p^{0.005}\) and \(Y/p^{0.54}\). The limiting lower bounds before rounding are \(0.5059051868\ldots\) and \(0.0118103737\ldots\). For the raw set the cutoff \(p^{0.55}\) gives \(0.5076567199\ldots\) and \(0.0153134398\ldots\), respectively. These last raw marks may be primes. At a lag \(s\) the edge lower bound loses at most an additional \(s/H\) in fraction.

## Which construction this excludes

Consider a wheel \(w=o(\log p)\). Give a proposed low-height construction every site divisible by a wheel prime. On the remaining sites allow every \(H\)-smooth integer and every product \(jq\) with \(q>H\) prime and full cofactor \(j\le p^{1/200}\). More than \(0.51239\) of each reduced class escapes both prescriptions, and more than \(0.02479L\) adjacent progression pairs simultaneously escape. Summing over reduced classes costs at least \((m_c-o(1))H\varphi(w)/w\) other sites. Thus reserving the exceptions for one alternating phase of each residual progression fails. For \(w=1\) the stronger bounds above apply. Earlier period and log-width tests constrain assigned divisors and factor ranges. The present test constrains actual neighbors. A different construction can still certify a clipped site using a small prime factor of its larger cofactor, or can deliberately populate neighboring clipped pairs. [Period test](b3_04_factorable_sieve.md) · [Range test](b3_05_cubic_scales.md)

## Adversarial controls

The half-log mass, injectivity, and prime size ceiling alone allow zero occupied edges. Take an even number \(L\asymp\sqrt p\) of formal positions and assign distinct primes from \((0.9p,p)\) to the \(L/2\) even positions. The prime number theorem supplies enough labels, and their mass is \((1/2+o(1))L\log p\). This violates the high-tail bound for small fixed \(u>0\) and does not impose \(q\mid n\) at the advertised positions. At the opposite end of the proof, \(54\) occupied sites among \(100\) can have exactly seven edges, attaining \(2C-L-1\).

## Finite tests

The [verifier](b3_06_large_prime_neighbors.py) completely factors each integer in the full window. The dense sample comprises all 2,094 prime starts in \([1000,20000]\). The second sample comprises the nine specified record starts and \(9{,}000{,}000{,}001\), overlapping the dense sample at 1327. The interior stops immediately before the next prime. To isolate the effect of removing sites, the interior tests retain the original full-window factor cutoffs and normalize by the actual interior class length. Empty classes are skipped. All count thresholds and power comparisons are exact rational or integer tests. Fractions below the stated comparison value count as failures, with no tolerance.

The counts below give the number of failures for marked sites, marked edges, clipped sites and clipped edges respectively, at the four general-progression thresholds in the first column of the headline table. These are tests of eventual constants without error allowances.

| \(w\) | Dense full classes and failures | Dense interior classes and failures | Records + large full classes and failures | Records + large interior classes and failures |
|---:|---|---|---|---|
| 1 | 2094 (3, 0, 1723, 0) | 2094 (912, 727, 867, 725) | 10 (3, 2, 4, 2) | 10 (3, 2, 3, 2) |
| 2 | 4188 (1200, 0, 2479, 0) | 3881 (2092, 1981, 2091, 1980) | 20 (5, 2, 7, 5) | 20 (6, 5, 6, 5) |
| 6 | 12564 (3204, 307, 6517, 318) | 9639 (5136, 7900, 5136, 7900) | 60 (21, 15, 26, 15) | 56 (24, 15, 23, 14) |
| 30 | 62820 (24206, 14743, 36450, 22945) | 16806 (7611, 16764, 7611, 16764) | 248 (76, 59, 107, 65) | 231 (103, 128, 103, 128) |

For each row below the four full-window counts are given in the same order. The last column counts clipped sites and clipped edges in the actual prime-free interior.

| Start | Full length | Interior length | Full counts | Interior clipped |
|---:|---:|---:|---|---|
| 7 | 6 | 3 | 2, 0, 0, 0 | 0, 0 |
| 23 | 10 | 5 | 4, 0, 2, 0 | 1, 0 |
| 113 | 22 | 13 | 10, 3, 8, 3 | 6, 3 |
| 1327 | 73 | 33 | 42, 25, 37, 20 | 19, 11 |
| 31397 | 355 | 71 | 219, 126, 189, 96 | 43, 26 |
| 370261 | 1217 | 111 | 771, 462, 684, 364 | 65, 40 |
| 492113 | 1404 | 113 | 890, 540, 792, 437 | 72, 48 |
| 1357201 | 2330 | 131 | 1497, 933, 1342, 764 | 90, 65 |
| 2010733 | 2837 | 147 | 1811, 1133, 1623, 926 | 83, 47 |
| 9000000001 | 189737 | 41 | 124945, 81742, 116658, 71726 | 29, 18 |

At the ten selected starts, direct prime-power progression counts verify all valuations of the quotient on **338 nonempty full progressions**, with zero discrepancies versus the segmented factorizations. For all samples the exact binary edge inequality passes on both lengths. The finite upper-tail bound also passes on all 244,998 dense and 1,014 record-plus-large full-progression tests at \(u=0,1/200,7/60\): the verifier sums the smaller of the elementary progression count and a rational upper enclosure of each applicable Montgomery–Vaughan bound. The mass itself lies strictly below \(\tfrac12 H\log p\) on all full starts tested. The proof retains its two-sided error; replacing the asymptotic identity by this unpadded lower bound would fail every one of those comparisons.

For the whole-window B1_41 comparisons, the eight thresholds in order are \(0.60296,0.20593,0.58286,0.16573,0.50590,0.01181,0.50765,0.01531\). Each pair counts sites and then edges, first raw, then clipped, then clipped above \(p^{0.54}\), then raw above \(p^{0.55}\). Lower cutoffs always include \(q>H\), both on the full window and in its shortened interior.

| Sample | Starts | Failures, in order |
|---|---:|---|
| Dense, full | 2094 | 1214, 4, 2094, 70, 1514, 0, 0, 0 |
| Dense, interior | 2094 | 1413, 1154, 1168, 896, 867, 725, 867, 725 |
| Records + large, full | 10 | 4, 3, 9, 3, 3, 2, 3, 2 |
| Records + large, interior | 10 | 6, 2, 5, 2, 3, 2, 3, 2 |

At \(p=9{,}000{,}000{,}001\) the band \(p^{0.54}<q\le p^{199/200}\) gives 113,212 full-window sites and 67,571 adjacent pairs. The raw \(q>p^{0.55}\) band gives 118,057 sites and 72,938 pairs. Both exceed their unpadded bounds at this height. The raw sites can include genuine primes. The clipped pairs consist entirely of composites at every height.
