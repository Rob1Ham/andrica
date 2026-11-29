# B1_84 supplement. Which sites can supply positive short Type II mass?

In the full B1_84 label range \(p^{1/6}<q\le\sqrt p\), every squarefree sixth-root-rough site of rank at least three contributes **less than \(-1.54\)** to the unnormalized local sum \(R-S+V_2(H)\) for all sufficiently large \(p\). All 4,955 such sites in the 14-window test satisfy the bound. The least negative contribution was \(-1.547927070070814\) at the genuine prime start \(5{,}459{,}696{,}059\).

Let \(U=V=\lfloor p^{.049}\rfloor\), \(H=1+\lfloor2\sqrt p\rfloor\), \(k=n/q\), \(g(q)=w(q)/\log(p/q)\). The site must lie in \((p,p+H]\). Write
\[
 M_U(a)=\sum_{d\mid a,\,d\le U}\mu(d),\quad B_U(a)=1_{a=1}-M_U(a),\qquad
 II(k)=\sum_{ab=k,\ b>U}B_U(a)\Lambda(b).
\]
The raw Type II contribution of the label is \(g(q)II(k)\). There is no \(H/\log p\) normalization in the site bounds below. [Full weighted sum and cutoffs](b1_84_vaughan_partners.md)

## Pointwise debit

If \(n\) is squarefree of rank \(r\ge3\) and \(P^-(n)>p^{1/6}\), every partner \(k=n/q\) has at least two distinct prime factors, all greater than \(U\). Its only contributing \(b\)'s are the individual primes dividing \(k\). For each one \(a=k/b>1\) has \(M_U(a)=1\). Hence
\[
                   g(q)II(k)=-w(q)\frac{\log(n/q)}{\log(p/q)} .
\]
At least \(r-1\) of the primes in \(n\) are eligible labels: two factors above \(\sqrt p\) and a third factor at least 2 would give \(n>2p\), whereas \(p+H\le2p\) at the tested and all sufficiently large starts. The logarithmic ratio is at least one.

For \(t=\log q/\log p\), a marked factor \(q\le p^{.19}\) has \(w(q)=f_{42}(t)\), where \(f_{42}(t)=t-t(1-t)^{42}+(1-t)t^{42}\). This function is increasing, and \(f_{42}(1/6)>.16658\). An unmarked factor costs \(1+2t>1.38\). In the local score \(R\), mark penalties use \(s=\log q/\log n\ge1/6-o(1)\), and each penalty is \(1+s+s(1-s)^{42}-(1-s)s^{42}\ge1+s\) on the marked range. The upper error for the odd-rank missing-factor contribution is \(2(5/6+o(1))^{42}<.0011\) eventually. On even rank the missing-factor contribution vanishes and the quartet correction is nonpositive. Rank six and above are impossible eventually since six distinct integers greater than \(p^{1/6}\) have product at least \(\prod_{j=0}^5(p^{1/6}+j)>p+H\). On all higher-rank sites \(S=0\). [Exact local score and triple correction](b1_75_upper_scan.md) · [Missing-factor bound](b1_59_missing_factor.md)

* With no marks, \(R\le1.0011\) eventually, and two unmarked labels cost more than \(2.76\).
* With one mark, the actual \(R\le0\). It equals zero on a single-mark triple; at other ranks the mark penalty exceeds the preceding upper bound. Of two eligible labels at least one is unmarked. Together they cost more than \(1.38+f_{42}(1/6)>1.54658\).
* With at least two marks, the ordinary mark penalties give \(R\le1.0011-2(1+1/6-o(1))<-1.33\) eventually. The single-mark correction is absent. Two debits cost at least \(2f_{42}(1/6)>.33316\).

The three cases give the uniform \(-1.54\) bound on the short raw contribution of each such site. The long average enters the comparison as \((H/L)V_2(L)=o(N)\). [Long reference estimate](b1_84_vaughan_partners.md)

## Positive rows outside this contribution

For \(s_U(a)=\prod_{\ell\mid a,\ \ell\ {\rm prime},\,\ell\le U}\ell\), if \(s_U(a)\le U\) all its divisors appear in \(M_U(a)\). These account for every nonzero Möbius term in that sum. Thus \(B_U(a)=0\) for \(a=1\) or \(s_U(a)>1\) in this case, and \(-1\) otherwise. A positive term \(B_U(a)\Lambda(b)>0\), and hence any positive net \(II(k)\), requires \(s_U(a)>U\) for some \(a\mid k\), which forces \(s_U(k)>U\).

If \(k\) has no prime-power divisor \(\ell^j>U\) with \(\ell\le U\), a stronger identity holds. Put \(k_{>U}=\prod_{\ell\mid k,\ \ell>U}\ell^{v_\ell(k)}\). Each \(b=\ell^j>U\) in the sum then has \(\ell>U\), so \(M_U(k/b)=M_U(k)\). Consequently
\[
 II(k)=\Lambda(k)1_{\{k\text{ is a power of a prime }>U\}}
           -M_U(k)\log k_{>U}.
\]
The verifier compared the coefficients of every prime logarithm on the 117,276 eligible rows satisfying this formula's hypothesis. All matched. Another 53,050 rows contained an excluded small prime power. For example, at \(U=3,\ k=28=2^2\cdot7\), the term \(b=4,\ a=7\) contributes \(-\log2\), while the displayed expression would give zero.

When \(U=1,2\), \(s_U(k)\le U\) for all \(k\). At \(U=3\), \(B_U(a)>0\) is exactly \(6\mid a\). If \(6\mid k\), deleting a single prime power cannot remove both 2 and 3, so every summand is nonnegative. A positive one exists precisely when \(k/6\) has a prime-power divisor greater than 3. For \(k>36\) this gives \(II(k)>0\) exactly when \(6\mid k\). At smaller \(k\) the support condition alone can fail to be sufficient, for example at \(k=36\).

## Actual windows

The verifier factors every site in each full window. For each distinct eligible \(q\mid n\) it enumerates every prime power \(b\mid k,\ b>U\), including repeated bases, and checks the positive-support implication. The sign of the net row is obtained by comparing two integers, since \(\sum_\ell c_\ell\log\ell\) is the logarithm of the ratio of the positive and negative prime-power products. On the higher-rank sites it checks that each prime logarithm has coefficient \(-1\), encloses both formulas for the weighted row, and adds the genuine B1_80 local \(R\). The maximum enclosure width for the joint site value was \(7.88747\cdot10^{-20}\). It tests the \(-.33\) and \(-1.54\) bounds separately with zero decision tolerance.

| Start \(p\) | \(U\) | Squarefree rough rank \(\ge3\) sites | Their eligible labels | Largest local \(R-S+V_2\) |
|---:|---:|---:|---:|---:|
| 7 | 1 | 0 | 0 | — |
| 23 | 1 | 1 | 2 | −2.521606 |
| 113 | 1 | 0 | 0 | — |
| 1,327 | 1 | 0 | 0 | — |
| 31,397 | 1 | 7 | 18 | −1.651691 |
| 370,261 | 1 | 45 | 125 | −1.587175 |
| 492,113 | 1 | 55 | 150 | −1.574651 |
| 1,357,201 | 1 | 95 | 257 | −1.582921 |
| 2,010,733 | 2 | 98 | 270 | −1.567152 |
| 287,347 | 1 | 34 | 96 | −1.789868 |
| 637,883 | 1 | 54 | 149 | −1.563238 |
| 638,159 | 1 | 54 | 148 | −1.563157 |
| 359,761 | 1 | 36 | 100 | −1.588710 |
| 5,459,696,059 | 3 | 4,476 | 12,353 | −1.547927 |

There were 4,540 triples, 413 quartets and two quintuples. Counts with zero, one and at least two marks were 3,468, 1,392 and 95. The 13,668 label checks on those sites and both thresholds had zero failures. The largest local value occurred at \(5{,}459{,}719{,}589=43\cdot71\cdot1{,}788{,}313\) in the \(U=3\) window. Its single-mark correction makes \(R=0\).

All sites together supplied 170,326 label incidences. The first thirteen starts had no positive raw rows. The holdout is the first prime at or above \(3^{1000/49}\), found by exact integer powers and trial division, and has \(H=147780\). Of its 156,901 incidences, 26,169 had positive net \(II(k)\); these were exactly the rows with \(6\mid k\). Their 74,714 positive prime-power subterms occurred at 15,058 different sites. One witness is \(n=5{,}459{,}696{,}076,\ q=233,\ k=23{,}432{,}172=2^2\cdot3\cdot971\cdot2011\). Its net contribution before the positive weight is \(\log971+\log2011=\log1952681\).

The remaining worst-window estimate is an upper bound on the signed short population that includes all genuine rough debits. The pointwise bound supplies one debit for every sixth-root-rough squarefree higher-rank site present in that window. It leaves open how their combined magnitude compares with the surviving positive cofactor rows. [Reproducible verifier](b1_84_rough_debit.py)
