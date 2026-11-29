# B1_84. The signed sum left by the prime-partner test

At every sufficiently large start the full cofactor-primality excess \(F-I\) of B1_80 equals **one explicit Type II sum on the original window**, up to \(o(N)\). Both factor variables in that sum exceed \(p^{.049}\) up to integer rounding. For the sector \(p^{.40}<q\le p^{.47}\), which supplied the largest average difference in B1_80, both variables exceed the larger cutoff \(\lfloor p^{.064}\rfloor\). On squarefree sixth-root-rough sites of rank at least three, that sum offsets the entire higher-rank score. The combined estimate at one prime start remains open. The estimates below are unconditional paper deductions. [Exact site scores](b1_80_semiprime_sectors.md) · [Prime-label discrepancy and residual allowance](b1_81_prime_partner_sieve.md)

## The two ranges and weights

Let \(X=p\), \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), and \(L=\lfloor p/\log^{10}p\rfloor\). Choose either of the following fixed prescriptions.

| Smaller prime labels \(q\) | Vaughan cutoffs \(U=V\) |
| --- | --- |
| \(p^{1/6}<q\le\sqrt p\) | \(\lfloor p^{.049}\rfloor\) |
| \(p^{.40}<q\le p^{.47}\) | \(\lfloor p^{.064}\rfloor\) |

Write \(Q\) for the chosen prime labels, \(w(q)\) for the frozen B1_80 semiprime score, and \(g(q)=w(q)/\log(p/q)\). On each side of \(q=p^{.19}\) the weight \(g\) has supremum and total variation \(O(1/\log p)\). Put
\[
 A_U(a)=-\!\sum_{d\mid a,\ d\le U}\mu(d)\quad (a>U),\qquad
 V_2(h)=\sum_{q\in Q} g(q)\!
 \sum_{\substack{p<qab\le p+h\\ a>U,\ b>V}} A_U(a)\Lambda(b).
\]
For either choice of labels, the corresponding part of the cofactor-primality excess satisfies
\[
                     F_Q-I_Q=V_2(H)-\frac H L V_2(L)+o(N).
\]
The same \(p,Q,U,V\) are frozen for both widths. For the full choice the possible additional labels \(\sqrt p<q\le\sqrt{p+H}\) affect only \(O(1)\) sites and contribute \(O(1/\log p)\) to the reference \(I\). There are \(O(1)\) such integers, and each has \(O(1)\) potential partners. For \(q\le\sqrt p\) every actual partner in either interval exceeds \(q\).

## Why the integer term and Type I terms can be evaluated

In the short interval one may replace the primality indicator in \(F_Q\) by \(\Lambda(k)/\log(p/q)\) with error \(o(N)\) after applying the frozen whole score. At a prime partner \(k\) one has \(\log k=\log(p/q)+O(H/p)\). Nonprime powers \(k\) are at most \((p+H)p^{-1/6}\) and exceed \(\sqrt p\) for these ordered semiprimes and candidate integer cofactors. There are \(O(p^{5/12+o(1)})\) possible higher powers in that range, and at most \(1+H/k=O(1)\) candidate smaller labels per power. Thus
\[
 F_Q-I_Q=\sum_{q\in Q} g(q)\sum_{p<qk\le p+H}(\Lambda(k)-1)+o(N).
\]
The corresponding centered sum at length \(L\), multiplied by \(H/L\), is \(o(N)\) by the classical prime number theorem with a logarithmic saving of arbitrary fixed order. Indeed \((p+L)/q\) and \(p/q\) have size at least \(\sqrt p\) and their relative distance is \(\asymp\log^{-10}p\). Summing the endpoint errors uses \(\sum_{q\in Q}1/q=O(1)\). The integer-count short-minus-scaled-long difference is \(o(N)\) by one floor error per label and \(\#Q\ll\sqrt p/\log p\), with the additional \(O(1/\log p)\) outer weight.

For \(k>\max(U,V)\), Vaughan's identity gives three contributions. The two Type I terms are
\[
 \sum_{d\mid k,\,d\le U}\mu(d)\log(k/d),
 \qquad
 -\sum_{d\mid k,\,d\le UV}\sum_{ij=d,\,i\le U,\,j\le V}\mu(i)\Lambda(j).
\]
The remaining term is exactly \(\sum_{ab=k,\,a>U,\,b>V} A_U(a)\Lambda(b)\), including its minus sign in \(A_U\). This is the repository's existing finite von Mangoldt identity. [Kernel-checked asymmetric Vaughan identity](../../Andrica/AsymVaughanAndDispersedTypeII.lean)

For either Type I term, first freeze the logarithm where present at \(\log(p/(qd))\). At width \(h\in\{H,L\}\) the change per incidence before applying \(g(q)\) is \(O(h/p)\). For \(h=L\), counting multiples of \(qd\) with one endpoint error gives \(O(L\log p+p^{.6})\) incidences summed over the first term's \(q,d\). At \(h=H\) the cruder \(O(H\log p+p^{.6})\) suffices since the change is \(O(H/p)\). Thus freezing costs \(o(N)\) at the short width and after scaling the long width. The second term's coefficient at \(d\) has magnitude at most \(\sum_{j\mid d}\Lambda(j)=\log d\).

The frozen main count at each width is \(h/(qd)\); it cancels exactly on subtracting \(H/L\) times the long sum. In the long sum the total floor error after scaling is \(O((H/L)p^{.6+o(1)})=o(N)\). In the short sum the full prescription uses \(d\le p^{.098}\). Labels \(q\le p^{.4}\) cost \(O(p^{.498+o(1)})\) even with absolute values on each floor error. For the remaining labels we have \(.50+.098=.598<.6\), and B1_81 saves a fixed power of \(p\) after pooling the prime labels, with arbitrary signs on \(d\). For the sector prescription the corresponding endpoint is \(.47+.128=.598\). Partial summation permits the smooth \(q\)-weights, with a split at the fixed marking threshold. The frozen logarithm separates exactly as \(\log(p/q)-\log d\), with only logarithmic factors in the discrepancy. Hence the two Type I short-minus-long differences are \(o(N)\) at every start. This proves the displayed reduction.

## Evaluating the long mean

In fact \(F_Q-I_Q=V_2(H)+o(N)\). The two short Type I sums have already been approximated by replacing each \(qd\) count with \(H/(qd)\) and freezing its logarithm. At each label these main terms, divided by \(H/q\) before applying \(g(q)\), add up to
\[
 M_0(U)\left(\log(p/q)-\sum_{j\le V}\frac{\Lambda(j)}j\right)-M_1(U),
 \qquad
 M_i(U)=\sum_{d\le U}\frac{\mu(d)(\log d)^i}{d}.
\]
For every fixed \(A>0\), \(M_0(U)=O_A(\log^{-A} U)\) and \(M_1(U)=-1+O_A(\log^{-A} U)\). Indeed partial summation of the unconditional summatory Möbius bound gives these tail estimates. The limits are \(1/\zeta(1)=0\) by continuous extension and \(-(1/\zeta)'(1)=-1\), since the residue of \(\zeta\) at 1 is 1. The same tail bounds justify passage to \(s=1\) from \(s>1\). Here \(\log U\asymp\log p\), and the bracketed logarithms are \(O(\log^2 p)\) even with the elementary bound \(\Lambda(j)\le\log j\). Thus the per-label main term is \(1+o(1)\) uniformly. Since \(g(q)=O(1/\log p)\) and \(\sum_{q\in Q}1/q=O(1)\), the sum of Type I differs from the integer reference by \(o(N)\). The long Type II term scaled by \(H/L\) is consequently \(o(N)\) as well. The observed finite values with \(U=1,2,3,4\) are recorded separately. [Lee and Leong, unconditional Mertens bounds](https://arxiv.org/abs/2208.06141) · [Finite signed comparison](b1_84_vaughan_gate.md)

## Cancellation on rough sites in the original window

For the full choice of \(Q\), write \(II(k)=\sum_{ab=k,\,a>U,\,b>V} A_U(a)\Lambda(b)\). If every prime factor of \(k>1\) exceeds \(U=V\), then \(A_U(a)=-1\) for every divisor \(a>1\), and every divisor \(b>1\) with nonzero \(\Lambda(b)\) exceeds \(V\). Consequently \(II(k)=\Lambda(k)-\log k\) exactly. At a squarefree sixth-root-rough site \(n\) of rank \(j\ge3\) each eligible cofactor \(k=n/q\) has at least two prime factors. Each of those incidences therefore contributes exactly \(-w(q)\log(n/q)/\log(p/q)\), which is at most \(-w(q)\). At least \(j-1\) prime labels qualify, since two factors above \(\sqrt p\) and a third above \(p^{1/6}\) already exceed \(p+H\) eventually.

On singly marked triples \(R=J_{.19}+T=0\). Other marked sites of rank at least three have negative score, and quartets have nonpositive score. For the remaining unmarked odd ranks, \(R\le1+2(5/6+o(1))^{42}\) and each eligible label costs at least \(1.38\). Even on marked labels, the frozen semiprime weight is at least \((1/6)(1-(5/6)^{42})>.1665\). For exactly one mark and at least two eligible labels, at least one of those labels is unmarked. The total debit exceeds \(1.38+.1665>1.54\) and the higher-rank score is nonpositive. With two or more marks the rank score is at most \(1+2(5/6+o(1))^{42}-2(1+1/6-o(1))<-1.33\) by the marked weights in B1_63. At least two eligible labels contribute an additional debit exceeding .333. Thus the combined debit exceeds **1.54 on every squarefree rough site of rank at least three**, for every sufficiently large start. Primes and squarefree rough semiprimes contribute zero to \(R-S+V_2(H)\). [Rank scores](b1_63_marked_composites.md) · [Finite debit and sign test](b1_84_rough_debit.md)

At all other sites \(R-S=0\). A positive Type II summand there requires
\[
        \prod_{\ell\mid k,\ \ell\ {\rm prime},\ \ell\le U}\ell>U.
\]
If the product is at most \(U\), every squarefree divisor generated by those small primes divides a product at most \(U\). For each \(a\mid k,\ a>U\), summing \(\mu(d)\) over its divisors \(d\le U\) then gives either 1 or 0 by the full subset sum. Thus \(A_U(a)\le0\). Positive contributions need at least two distinct small prime factors on the *same cofactor*. The signed totals from this restricted population can still be large. In particular the finite calibrations with \(U\le2\) cannot exhibit a positive raw summand.

## The signed coefficient on the remaining cofactors

Write \(m_U(k)=\sum_{d\mid k,\ d\le U}\mu(d)\), \(D_U(k)=\prod_{\ell\mid k,\ \ell\le U}\ell\) over distinct primes, and \(k_{>U}=\prod_{\ell>U}\ell^{v_\ell(k)}\). Up to \(o(N)\) in the **whole short-window sum**, the remaining signed contribution from \(D_U(k)>U\) is exactly
\[
            -\sum_{q\in Q}g(q)\!
              \sum_{\substack{p<qk\le p+H\\D_U(k)>U}}
                   m_U(k)\log k_{>U}.
\]
This uses only the smaller prime label, the small-divisor sum on the actual cofactor and the logarithm of its large-prime part. To derive it, extend the coefficient to every \(a\) as \(1_{a=1}-m_U(a)\), which is zero at \(a\le U\). For a power \(b=\ell^j\) of a prime \(\ell>U\), one has \(m_U(k/b)=m_U(k)\) whenever \(b\mid k\). Summing the \(\Lambda(b)\) terms at these powers gives \(\Lambda(k)1_{\{k\text{ is a power of a prime }>U\}}-m_U(k)\log k_{>U}\) exactly. The first term vanishes on \(D_U(k)>U\). If \(1<D_U(k)\le U\), the full Möbius subset sum gives \(m_U(k)=0\).

The omitted prime powers \(b>U\) with base \(\ell\le U\) can only occur at \(n=qk\) divisible by \(\ell^{e(\ell)}\), the first power of \(\ell\) exceeding \(U\). Uniformly in the start their sites number \(O(H/\sqrt U+U)\). For \(\ell\le\sqrt U\) each reciprocal is below \(1/U\), and for \(\sqrt U<\ell\le U\) one sums \(1/\ell^2\). Add one possible endpoint error per base. There are boundedly many eligible prime labels per site. The sum of the absolute coefficient-weighted prime-power terms per incidence is \(p^{o(1)}\) by the divisor bound, the factor \(g(q)=O(1/\log p)\) and \(\sum_{b\mid k}\Lambda(b)=\log k\). Since \(U\) grows as a fixed positive power, the total omitted is \(o(N)\), including at an isolated start.

This also identifies the complementary signed term. Cofactors with \(D_U(k)=1\) that are prime give zero Type II mass. Composite cofactors with \(D_U(k)=1\) give \(-g(q)\log k\), up to the total \(o(N)\) from higher powers established above. Thus a test can evaluate the sum displayed here together with the genuine debits at *all* \(U\)-rough composite cofactors and the higher-rank site score \(R-S\). Each squarefree sixth-root-rough higher-rank site already has the net debit proved above. Dropping other negative terms or taking the absolute value of \(m_U(k)\) would require a fresh finite and typical-start test of the resulting allowance.

With \(R=J_{.19}+T\) and \(S\) its semiprime part, it now suffices to prove
\[
       \limsup_{p\to\infty}\frac{R-S+V_2(H)}{N}\le .6067 .
\]
The next test is to retain the negative rough-site debits and bound the net signed contribution on the cofactors carrying the indicated product of small primes. A proof would give an eventual prime lower bound. A finite bridge would still require a verified onset. A result on the .40–.47 sector alone also needs an allowance for the other sectors. The finite comparison at \(8H\) checks the signed identity at actual sites and uses a different reference from the asymptotic \(L\). [Finite Vaughan check](b1_84_vaughan_gate.md)
