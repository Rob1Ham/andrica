# B1_43. Prime cofactor mass immediately beyond the three-fifths cutoff

Put \(D=x^\beta\), \(\beta=3/5+\delta\), and fix \(c=e\) or \(c=2\). For every fixed \(0\le\delta\le 1/10000\), and \(I=(x,x+\sqrt x]\), there is an unconditional paper bound
\[
 \limsup_{x\to\infty}
 \left|\frac{1}{\sqrt x\log c}
 \sum_{x/(cD)<j\le x/D}\ \sum_{\substack{r\ {\rm prime}\\jr\in I}}\log r-1\right|
 \le 750\delta . \tag{1}
\]
The cofactor \(j\) ranges over **all integers**. At \(\beta=.60001\) this gives an eventual relative error less than \(0.75\%\) with fixed slack in the calculation below, on a factor band of multiplicative width \(c\) and cofactor exponent \(0.39999\). At \(\beta=.6\) the relative error goes to zero on this single band. There is no rate asserted for that limit. The result applies at every sufficiently large start, including starts with a prime deficit. It follows from the arithmetic information and first Buchstab decomposition of Baker and Harman. Their published final theorem detects a prime factor above \(x^{.7428}\) on this interval. [Baker–Harman, §§1–5](https://citeseerx.ist.psu.edu/document?doi=c28b2497ae41b7760a0d684cddb6ac7d2994b8ac&repid=rep1&type=pdf)

## Keeping the omitted Buchstab terms on both sides

Begin with the authors' exact physical length \(y=\sqrt x\) and label shell \(D<r\le eD\). Their set \(\mathcal A\) consists of the integers in the shell that divide a site in \(I\). Since \(D>y\), each such label divides a unique site. Their comparison \(\mathcal B\) gives each shell integer \(r\) weight \(y/r\). Its prime count is \((1+o(1))y/(\beta\log x)\) by the prime number theorem and partial summation. With a fixed upper endpoint \(cD\), the numerator becomes \(y\log c\). At a square-root cutoff one possible boundary prime square costs \(O(1)\) and is harmless.

Baker–Harman §5, equation (5.1), writes this prime count for each measure as \(S_1-S_2-S_3-S_4\). They give asymptotics for \(S_1=S(\mathcal A,w)\) and \(S_3\), the latter for the two good smaller-prime ranges. Write \(E_{\mathcal A}=S_2+S_4\), a **positive** sum of counts \(S(\mathcal A_\ell,\ell)\) over a smaller prime \(\ell\); write \(E_{\mathcal B}\) for its comparison. A term requires that \(r=\ell m\) is in the shell, and \(m\) has no prime below \(\ell\). For the good terms the cited sieve tolerance can first be held fixed, and then sent to zero after \(x\to\infty\). The good comparison counts are \(O(y/\log x)\) uniformly as that tolerance shrinks, by their Buchstab estimate (Lemma 3), since the exponents here stay bounded away from zero. Consequently the prime-count excess over \(\mathcal B\) lies between \(-E_{\mathcal A}\) and \(E_{\mathcal B}\), up to a term tending to zero on scale \(y/\log x\). Both comparisons are needed. [Baker–Harman, definitions (3.6), (5.1) and the sentence following (5.1)](https://citeseerx.ist.psu.edu/document?doi=c28b2497ae41b7760a0d684cddb6ac7d2994b8ac&repid=rep1&type=pdf#page=11)

In their first exponent range \(\tau(\beta)=2-3\beta\). Their \(a,b,c,d,w=b/a\) have limiting exponents \(.1+\delta,\ .2-3\delta,\ .2+2\delta,\ .3-2\delta,\ .1-4\delta\), respectively. The upper cutoff of the smaller prime has exponent \(\beta/2+o(1)\). After including strips of width \(O(\epsilon)+O(1/\log x)\) from the source cutoffs, the three discarded intervals of exponents are
\[
 [.1-4\delta,.1+\delta],\quad [.2-3\delta,.2+2\delta],
 \quad [.3-2\delta,.3+\delta/2].
\]
The total reciprocal prime mass in these intervals is at most
\[
 \left(\frac5{.099}+\frac5{.199}+\frac{2.5}{.299}\right)\delta+
 O(\epsilon)+o_\epsilon(1)<85\delta+O(\epsilon)+o_\epsilon(1).
 \tag{2}
\]
Prime partial summation gives each \(\log(\text{upper}/\text{lower})\), where the arguments are the exponents. The bound uses \(\log(1+s)\le s\); the three denominators are strict lower bounds on the lower exponents. Endpoints shared by adjacent source ranges can be enlarged once in this upper estimate.

Pool the three bad ranges of \(\ell\). In \(S(\mathcal A_\ell,\ell)\) the complementary \(m\) certainly survives sieving at \(z=x^{.07}\). Sieve from above at level \(L=x^{.14}\). For a divisor \(k\le L\) of \(m\), the reference is
\[
  y\sum_{\ell\ {\rm bad}}\ \sum_{D<\ell k n\le cD}\frac1{\ell k n}
  =\frac{y\log c}{k}\sum_{\ell\ {\rm bad}}\frac1\ell
       +O\!\left(\frac{y\,\#\{\ell\}}{D}\right).
\]
Summing the latter error over \(k\le L\) costs at most \(y x^{.14+.301-\beta+o(1)}=o(y/\log x)\). For the actual counts, take arbitrary signs on \(k\) and collect \(b_d=\sum_{\ell k=d}\mathrm{sgn}_k\). Then \(d\le x^{.441}\) and \(|b_d|\le\tau(d)=x^{o(1)}\). Equation (3.4) applies because \(\beta<73/120\), with strict slack, and permits \(d\ll x^{1/2-2\epsilon}\). Its underlying estimate (3.1) has a fixed saving \(x^{-5\eta}\) for each fixed \(\epsilon\), absorbing divisor bounds and dyadic subdivisions. Thus the sum of **absolute** remainders for the pooled sequence is \(o_\epsilon(y/\log x)\). The same reference evaluation works directly for \(\mathcal B\). The dimension-one upper linear sieve has \(s=\log L/\log z=2\), \(F(2)=e^\gamma\); Mertens' product gives upper coefficient \(2/\log L\). Equivalently use a Selberg square of radius \(z\), its coefficients bounded by one, whose reciprocal main coefficient is at least \(\sum_{n\le z}1/n\) by grouping according to the radical; its expanded divisor weights are \(x^{o(1)}\) and their moduli are at most \(z^2\). This bounds **each** omitted sum by \((2/.14+o(1))(y\log c/\log x)\sum_{\ell\ {\rm bad}}1/\ell+o_\epsilon(y/\log x)\). [Baker–Harman, Lemma 1 and (3.1)–(3.4)](https://citeseerx.ist.psu.edu/document?doi=c28b2497ae41b7760a0d684cddb6ac7d2994b8ac&repid=rep1&type=pdf#page=5)

Multiplying by \(\beta\log x\) converts to log-weighted prime mass. Replacing this common logarithm by the actual \(\log r\) costs \(O(y/\log x)\), since the shell ratio is fixed and the prime counts are \(O(y/\log x)\). The upper and lower errors take the **larger** of the two omitted bounds. The resulting absolute relative limsup is bounded by \(\beta(2/.14)\cdot85\delta<729\delta\); 750 leaves strict slack for \(\delta>0\). At \(\delta=0\), take \(x\to\infty\) before \(\epsilon\downarrow0\). No implicit \(O(\epsilon)\) constant has been assigned a numerical value at a finite height.

The authors print the shell \((D,eD]\), whose logarithmic width is one. To use \((D,2D]\), impose that fixed product crop at the start of their comparison. Lemmas 1–2 remove the constraint on \(mn\) by a logarithmic-cost cutoff before applying the exponential sum estimate. The same removal works for each endpoint \(D\) and \(2D\). For example truncated Perron at \(\lfloor 2D\rfloor+1/2\) with height \(x^A\) separates the twists of \(m,n\); nearest integer distance gives pointwise truncation error \(O(Dx^{-A})\), and the integral of the Perron weight costs \(O(\log x)\). In the smooth variable of Type I retain the cropped interval by partial summation/completion as in the source proof of Lemma 1; one must not treat an arbitrary large Mellin twist as a smooth coefficient. All further comparisons are finite Buchstab identities on that same sequence. In (3.1) its reciprocal sum has \(\log 2\) in the numerator, and the upper cutoff in (5.1) becomes \(\sqrt{2D}\). Fixed product-factor crops in Lemma 5 are allowed by (3.5). In Lemmas 6–7 the iteration thresholds depend on powers, and a fixed factor at the upper end contributes \(O(1/\log x)\) to their exponents, absorbed before \(\epsilon\downarrow0\). Comparison sieve and all discarded masses therefore carry the **same** \(\log 2\). No summation over a growing list of shifted shells or shrinking logarithmic width is used. [Product crop in Lemma 1 and Lemma 2](https://citeseerx.ist.psu.edu/document?doi=c28b2497ae41b7760a0d684cddb6ac7d2994b8ac&repid=rep1&type=pdf#page=3)

## Returning to the actual cofactor rows and antipodal arcs

If \(j r\in(x,x+y]\), reversing \(D<r\le cD\) to \(x/(cD)<j\le x/D\) changes only two fringes. Prime labels counted only by the former lie in \((D,D(1+y/x)]\); those counted only by the latter lie in \((cD,cD(1+y/x)]\). Each such prime has at most one hit for large \(x\). Their combined log weight is \(O((1+cDy/x)\log x)=o(y)\). This proves (1) for the genuine rectangular choice of \(j\); rounding a cofactor endpoint and dropping all of its prime counts without this check would miss a finite discrepancy.

For a prime start \(p\) put \(H=1+\lfloor2\sqrt p\rfloor\) and freeze the labels and cofactor bounds at powers of \(p\). A contiguous integer block inside this window of length \(\sqrt p+O(1)\) starts at some \(x'=p+O(\sqrt p)\), with \(\sqrt{x'}=\sqrt p+O(1)\). An endpoint shift of \(O(1)\) integer sites costs \(O(\log p)\) in large-prime-divisor log weight. Replacing \(x'^\beta\) by \(p^\beta\) shifts each prime label endpoint by \(O(D/\sqrt p)\) and costs \(O((1+D/\sqrt p)\log p)=o(\sqrt p)\). Apply the fringe argument after this replacement; all errors and sufficiently-large-height estimates are uniform over the shifted starts. The full \(H\) is the union of two such contiguous blocks. Each **nonwrapping** antipodal semicircle of B1_40 is also one such block. Each **wrapping** semicircle has a contiguous complement of this length. Subtract that complement from the full window. The error bound relative to the wrapping semicircle length is consequently \(2250\delta\), using \(H\simeq2\sqrt p\). Integer endpoint strictness costs at most a bounded number of sites. No arbitrary short physical crop or exponent approaching \(3/5\) at a height-dependent rate is required. [Weighted pair definitions](b1_40_mixed_pairs.md)

## Scope of the arithmetic gain

A pointwise Brun–Titchmarsh estimate on each cofactor row permits a coefficient \(2\beta/(\beta-1/2)\) relative to its expected prime log mass. This approaches 12 near the boundary. Equation (1) gives a near-unit coefficient for the **sum**, exploiting actual divisibility. For signed weights on partner sites the uniform bound can be summed against their absolute weights, including a subset chosen by the partner's smaller prime. It does not allow signs or primality restrictions on the free cofactor \(j\).

A control for that distinction takes two subfamilies of equal reciprocal mass and gives their row totals zero and twice the reference, respectively. This model has the exact pooled total, while the first family has 100% relative deficit. It tests only inference from a pooled total and positivity. Congruence data and actual prime labels are unverified in the model. The verifier also measures genuine missing rows and prime-indexed subfamilies.

A single complete shell at the start of the remaining B1_41 cofactor range now costs \(O(\delta H)\) in a signed comparison and \(o(H)\) at the exact boundary. There are order \(\log p\) such shells in any fixed positive interval of exponents. Their separate constant-relative bounds do **not** give \(o(H)\) total error there. B1_40 also restricts certain rows to marked semiprimes and separates their factors. Those cofactor restrictions and the signed excess on the rest of the proper rows remain open. [Mixed comparison](b1_40_mixed_pairs.md)

## Finite incidence gate

Run \(\texttt{python3 -B research/scratch/b1_43_boundary_cofactors.py}\). The program factors each site and compares the full set of labelled incidences \((n,r,j)\) with an independent enumeration of the primes in each reciprocal row. It checks the direction of **every** fringe incidence separately. The real shell and cofactor endpoint floors are certified by 72-digit Decimal logarithms/exponentials with outward envelopes. Every prime log is enclosed on a \(10^{-18}\) grid. All normalized log sums have enclosure width below \(10^{-15}\); all decisions use zero numerical tolerance. The exact-rational exponent test includes the two ends of the \(\delta\) range and the sieve level and factor gaps. [Verifier](b1_43_boundary_cofactors.py)

The nine required records, all 55 primes in \([10000,10500]\), and the separate prime starts \(10{,}000{,}019,\ 1{,}300{,}000{,}003,\ 9{,}000{,}000{,}001\) were evaluated. Each start uses the original Baker–Harman integer width, full Andrica width, actual prime-free gap interior, and the antipodal arcs of the first, middle and last genuine marked sites when they exist, deduplicated. Integer lengths replace real lengths in the finite denominator. The prime-free interiors are deliberately shorter-width controls. Across the panels there are 399 different start/region evaluations per fixed choice of exponent, shell ratio and incidence convention (51 record, 330 dense and 18 large). The three positive tolerances give 4,788 comparisons across both shell ratios and both conventions, in addition to the 1,596 boundary measurements.

In the table, entries are **failures / tested** for the genuine cofactor-row predicate (1) with \(\delta=.00001\). Wrapping arcs use the derived \(2250\delta\) allowance. The large number of finite failures rules out using this limiting tolerance as an effective bound at these heights.

| Population | Shell ratio | Original \(\sqrt x\) | Full window | Prime-free interior | Contiguous arcs | Wrapping arcs |
|---|---|---:|---:|---:|---:|---:|
| Records | \(e\) | 9/9 | 8/9 | 9/9 | 15/16 | 7/8 |
| Records | 2 | 9/9 | 7/9 | 9/9 | 16/16 | 7/8 |
| Dense | \(e\) | 55/55 | 54/55 | 55/55 | 110/110 | 52/55 |
| Dense | 2 | 53/55 | 49/55 | 53/55 | 99/110 | 47/55 |
| Large | \(e\) | 1/3 | 2/3 | 3/3 | 4/6 | 0/3 |
| Large | 2 | 3/3 | 1/3 | 3/3 | 6/6 | 0/3 |

Across all 399 regions, the cofactor-row pass counts at \(\delta=.00001,.00005,.00010\) are respectively \(15,100,166\) for \(c=e\), and \(37,101,152\) for \(c=2\). The corresponding prime-shell pass counts are \(22,97,164\) and \(38,102,147\). Every other case fails the unpadded tolerance. At the closed boundary the maximum observed full-window relative errors for \(c=e\) were \(0.503716,0.153484,0.027528\) rounded upward on the three panels. The asymptotic statement there gives no numerical threshold at finite height.

At the nine full record starts the \(c=e,\ \beta=.60001\) cofactor shells contained \(3,2,6,18,57,150,166,258,314\) genuine incidences in record order. Relative to the prime-shell counts their labelled symmetric differences had \(2,1,1,0,1,0,0,2,0\) elements. At the large starts the normalized full-window cofactor masses were \(1.02752724,\ 0.98156096,\ 1.00049985\) (rounded), with \(639,\ 5408,\ 13326\) genuine incidences. In the largest window, 528 of the 6,059 candidate integer cofactors had no prime partner, with total missing reciprocal mass between \(0.07427393\) and \(0.07427395\). The 692 **prime** cofactors alone gave normalized mass \(0.98965101\) against their own harmonic reference. Thus the actual full row total passed at this start while the prime-indexed subfamily failed the same tolerance. This directly tests the unsupported transfer of (1) to the rows that count semiprimes.
