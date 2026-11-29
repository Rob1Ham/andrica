# A1_08. Divisor weight at a Perron endpoint

For fixed \(\alpha>0,C\ge0\), \(x\ge2\), \(x/2\le a\le4x\), and \(0<\eta\le1\), the endpoint charge from A1_07 satisfies

\[
\sum_{x\le k\le 2x}\tau(k)^C E_\eta(\log(a/k))
 \ll_{\alpha,C}(x\eta+x^\alpha)(1+\log x)^{O_{\alpha,C}(1)}.
\]

Here \(E_\eta(0)=1/2\) and \(E_\eta(z)=\min(1/2,\eta/(\pi |z|))\) for \(z\ne0\). The sum includes both support endpoints and all positive integer \(k\) between them. The canonical theorem proves this estimate for every real $x\ge2$, $C\ge0$, $\alpha>0$ and every finite subset of the indicated support. [Kernel proof](../../Andrica/DivisorWeightedPerronEndpoint.lean) It requires no prime count, RH, or GRH. Järviniemi uses Proposition 2.1 and the stronger rough divisor moment in Lemma 2.3. This endpoint application needs only the unrestricted case \(z=2\) and can absorb a fixed power of the logarithm. [Järviniemi, pp. 7–10](https://arxiv.org/pdf/2212.10965#page=7)

## Small divisors

Let \(D\ge2,B\ge1\) be integers and \(1\le n\le D^B\). Some \(d\mid n\), \(d\le D\), satisfies

\[
\tau(n)\le 2^{B-1}\tau(d)^{2B-1}. \tag{1}
\]

List the prime factors with multiplicity. Fewer than \(B\) can exceed \(D\), since \(B\) such factors have product strictly greater than \(D^B\). Remove those factors. Greedily fill a block with the remaining primes until its next prime would raise its product above \(D\), and then start another block. Each block has product at most \(D\). Two consecutive blocks have product strictly greater than \(D\), because even the first prime of the second block overflows the first. With \(2B\) or more blocks, the first \(B\) disjoint pairs would have product greater than \(D^B\). Thus there are at most \(2B-1\) blocks. Choose a block \(d\) with largest divisor count, taking \(d=1\) if none exists. The inequality \(\tau(uv)\le\tau(u)\tau(v)\) follows prime by prime from \(1+e+f\le(1+e)(1+f)\). Each removed factor contributes at most two, proving (1).

For \(B=1\), one can take \(d=n\). At \(n=1\) both prime lists are empty. Strict overflow in the disjoint pairs handles equality \(n=D^B\). The prefactor matters even for squarefree numbers. With \(B=4,D=100,n=101\cdot103\cdot107\), the only small divisor is 1 and \(\tau(n)=8\). For any fixed \(B\ge2\), choose \(B-1\) distinct primes successively in \((2^{j-1}D,2^jD]\), \(1\le j\le B-1\), by Bertrand. For \(D\ge 2^{B(B-1)/2}\) their product is at most \(D^B\), forcing the prefactor \(2^{B-1}\). The example \(D=100,B=4,n=11^7\) requires all seven greedy blocks. This last example concerns the block count. Lay's Theorem 1.1 previously gives \(\tau(n)\le8\tau(d)^7\) with \(d\le n^{1/4}\). [Lay, Theorems 1.1–1.2](https://doi.org/10.1017/S0004972718000084)

## Transfer to an interval

Write \(\tau_m(d)\) for the number of **ordered** \(m\)-tuples of positive integers of product \(d\). For integer \(K\ge0\),

\[
\tau(d)^K\le\tau_{2^K}(d). \tag{2}
\]

Given \(K\) divisors of \(d\), fix \(p^e\Vert d\) and let \(a_i\) be their exponents at \(p\). For every level \(1\le j\le e\), form the set \(S_j=\{i:a_i\ge j\}\), including the empty set. Give the output component marked by \(S\subseteq\{1,\ldots,K\}\) exponent \(\#\{j:S_j=S\}\). The components account for all \(e\) levels. Recover \(a_i\) by summing the output exponents over sets containing \(i\). Doing this for every \(p\) gives an injection into the factorizations counted on the right. The empty-set component is essential when all \(a_i<e\).

A shorter route to (2) for Lean uses Dirichlet convolution. For positive $a,b$, multiplication sends a pair of divisors of $a,b$ onto a divisor of $ab$, and `Nat.dvd_mul` gives a preimage for each divisor of $ab$. Thus $\tau(ab)\le\tau(a)\tau(b)$. Write $Z_m=\zeta^m$ in Mathlib's semiring of arithmetic functions, so $Z_m(d)=\tau_m(d)$ for $m\ge1$. The base case $K=0$ is $Z_1(d)=1$ for $d>0$. With $m=2^K$, induction and the convolution formula give
\[
Z_{2m}(d)=\sum_{ab=d}Z_m(a)Z_m(b)\ge\sum_{ab=d}(\tau(a)\tau(b))^K
\ge\sum_{ab=d}\tau(d)^K=\tau(d)^{K+1}.
\]
The sums use ordered factor pairs and have exactly $\tau(d)$ terms. This preserves the finite coefficient in (3). The isolated A1_08a task verifies (2) unconditionally for all natural $K$ and positive $d$ using Dirichlet convolution. Its axiom check lists only the three standard axioms. The canonical small-divisor proof selects a divisor with maximal divisor count among those at most $D$. Removing the least divisor above $D$ costs at most two if it is prime, or the product of two small-divisor counts if it is composite. Induction proves (1) and gives the same exponents as the block proof. [Short-interval divisor moment](../../Andrica/ShortIntervalDivisorMoment.lean) [Isolated Lean proof](../../Andrica/Tasks/A1_08a_DivisorMoment.lean) · [Finite moment and endpoint verifier](a1_08_divisor_endpoint.py)

If a real interval \(I\) of length \(h\) has \(D=\lfloor h\rfloor\ge2\) and every counted \(n\) lies in \([1,\min(2x,D^B)]\), take \(C\) to be a nonnegative integer (replace a real \(C\) by its ceiling). Set \(K=C(2B-1)\), \(m=2^K\), and \(D'=\min(D,\lfloor 2x\rfloor)\). A length-\(h\) interval contains at most \(h/d+1\le2h/d\) multiples of \(d\le D\), including when both endpoints are present. Raising (1) to \(C\), summing over all eligible divisors, and applying (2) gives

\[
\sum_{n\in I,\ 1\le n\le\min(2x,D^B)} \tau(n)^C
 \le 2^{(B-1)C+1}h\sum_{d\le D'}\frac{\tau_m(d)}d
 \le 2^{(B-1)C+1}h H_{D'}^m. \tag{3}
\]

For the last inequality, each coordinate of a factorization with product at most \(D'\) lies in \([1,D']\). Summing the reciprocal over the entire Cartesian product yields \(H_{D'}^m\). If \(h\ge x^\alpha\) and \(x^\alpha\ge4\), then \(D\ge h/2\ge x^{\alpha/2}\). The fixed choice \(B=\max(1,\lceil4/\alpha\rceil)\) gives \(D^B\ge x^2\ge2x\). The harmonic sum is at most \(1+\log(2x)\). For bounded \(x\), finite support and \(h\ge1\) give a constant depending only on \(\alpha,C\).

## Shells about the endpoint

Let \(r=\max(x\eta,x^\alpha)\) and \(J=\max(0,\lceil\log_2(3x/r)\rceil)\). Write \(A_x=2^{(B-1)C+1}(1+\log(2x))^m\) in the large-\(x\) range of (3). The central interval \(|k-a|\le r\) contributes at most \(A_xr\). For \(0\le j<J\), the shell \(s<|a-k|\le2s\), \(s=2^jr\), consists of two intervals of length \(s\). The real mean-value theorem gives \(|\log(a/k)|\ge|a-k|/\max(a,k)\ge s/(4x)\). Equation (3) bounds the total charge of that shell by \(2 A_xs\,4x\eta/(\pi s)\). The shells reach every support point because \(|k-a|\le3x\). Hence the sum is at most

\[
A_x\bigl(r+(8/\pi)x\eta J\bigr). \tag{4}
\]

Since \(J=O(1+\log x)\), (4) proves the claimed estimate. Coefficients with \(|c_k|\ll(\log x)^C\tau(k)^C\) contribute the same bound with an extra fixed logarithmic power. For Järviniemi's \(0<c<1,\ T=x^{1-c}S^2,\ S=\exp((\log\log x)^{17})\), fix \(0<\alpha<c\) and take \(\eta=3\log(x)/T\) for sufficiently large \(x\). Then \(x\eta=3x^c\log(x)/S^2\). Both parts of (4), after any fixed logarithmic factors, are \(o(\delta_0 x/S^\epsilon)\) for \(0<\epsilon\le1\), where \(\delta_0=x^{c-1}/(\log\log x)^2\). Lean verifies the dyadic sum and extends the large-$x$ argument to all $x\ge2$ by bounding the finitely many integers below a fixed threshold. The complex finite-sum theorem also handles half-open endpoints and the truncation term with its explicit coefficient $\log(b/a)e^{-\eta T}/(\pi\eta)$. [Endpoint and finite inversion theorems](../../Andrica/DivisorWeightedPerronEndpoint.lean) The finite kernel's truncation remainder, the comparison of the paired intervals, and the high-frequency bound on arithmetic coefficients enter separately. [Järviniemi, Section 1.2 and Proposition 2.1](https://arxiv.org/pdf/2212.10965#page=6)

## Applying the finite inversion to Proposition 2.1

For a grid point $m$, take $a=mH_0$, and end each interval at $a(1+\delta_j)$ for $j=0,1$. All three endpoints lie in $[x/2,4x]$ for large $x$. Use the same $\eta=3\log x/T$ in the two inversions and multiply the long interval by $\delta_0/\delta_1$. Their two truncation remainders together are at most $2\delta_0 x^{-3}\sum_k |c_k|/(\pi\eta)$ since $\log(1+\delta_j)\le\delta_j$. Equation (3) gives $\sum_k|c_k|\ll x(1+\log x)^{O(1)}$. This remainder is $o(\delta_0x/S^\epsilon)$, as are the endpoint charges by (4).

Put $G(t)=H_0^{it}(K_{\delta_0}(t)-(\delta_0/\delta_1)K_{\delta_1}(t))$. Taking the cosine as the half sum of conjugate exponentials before multiplying by the complex $c_k$ gives a symmetric integral of $e^{-\eta|t|}F(it)G(t)m^{it}/(2\pi)$. On $|t|\le T_0$, A1_06 gives an integral of size $O(\delta_0\delta_1 T_0^2x(1+\log x)^{O(1)})$. With $T_0=\exp(\sqrt{\log x}/3)$ and $\delta_1=\exp(-\sqrt{\log x})$ this is $o(\delta_0x/S^\epsilon)$. At higher frequencies the integral representation gives $|G(t)|\le2\delta_0$.

Under the paper's uniform high-frequency hypothesis, choose any $R$ different grid labels and unit phases $\omega_j$ aligning their complex high-frequency integrals. Pointwise, $|\sum_j\omega_jm_j^{it}|=|\sum_j\overline{\omega_j}m_j^{-it}|$, so the stated hypothesis applies with the conjugated phases even for complex $c_k$. The sum of the $R$ magnitudes is at most $2\delta_0Rx/(2\pi S^\epsilon)$. Hence fewer than $R$ labels can have a high-frequency contribution greater than $\delta_0x/S^\epsilon$. This completes the damped derivation of the interval comparison on paper **assuming** the uniform high-frequency estimate. Its validity for the prime-detecting polynomials is the remaining arithmetic input to this proposition. The later sieve and exceptional-gap conversion require further results. [Järviniemi, Proposition 2.1 and proof](https://arxiv.org/pdf/2212.10965#page=7)

## Gate −1

* If the endpoint allowance is replaced by \(O(x\eta(1+\log x)^L)\) uniformly in \(\eta\), fix \(x=16,a=32\) and the single coefficient \(c_{32}=1\). Its charge is always \(1/2\). Sending \(\eta\) to zero defeats any fixed implied constant and \(L\). The example forces an allowance that stays positive as \(\eta\) tends to zero. The proof supplies \(x^\alpha\) through its interval moment estimate.
* Exact hits alone miss near hits. At \(x=24,a=32,k=33,\eta=2/32\), one has \(0<|\log(a/k)|\le1/32\). Since \(\pi<4\), \(E_\eta=1/2\) there too. Each example has zero prime coefficient mass.
* The support, divisor majorant, and smooth endpoint charge admit phase-aligned coefficients. The A1_06 example still violates the uniform high-frequency saving. Equations (1)–(4) bound endpoint errors regardless of those phases. [Phase-alignment test](a1_06_interval_transfer.md)

## Gate 0

Run the accompanying Python script with Python 3. All comparisons use integer or rational arithmetic, with zero tolerance. The decimal below displays an exact rational ratio. [Reproduction script](a1_08_divisor_endpoint.py)

| Predicate | Inputs and result |
| --- | --- |
| Constructed \(d\mid n,d\le D\), block and large-prime counts, and (1) | \(2\le D\le18,\ 1\le B\le6,\ 1\le n\le\min(12000,D^B)\). All 481,939 cases and five extra boundary witnesses passed. |
| Exponent-level injection and exact recovery | \(0\le K\le4,\ 0\le e\le7\), every exponent tuple in \([0,e]^K\). All 10,316 tuples passed. |
| Short-interval mass \(\le\) exact multiple count weighted via (1) \(\le\) reciprocal-sum bound from (3) | Seven integer/fractional left endpoints from 1 to 350, six lengths from 2 to \(129/4\), \(C=1,2,3\). All 126 passed. Maximum ratio of mass to weighted count was \(1/4\). |
| Endpoint sum enclosed above by the shell budget | Support scales \(x=7,23,113,1327,31397,370261,492113,1357201,2010733\), plus \(10^3,10^4,10^5,10^6,10^7\). Use \(C=1,\ r=\max(\lceil\sqrt x\rceil,x\eta)\), \(\eta\in\{1/(4x),1/\lfloor\sqrt x\rfloor,1\}\). Test \(a\in\{x/2,4x,x,2x,k,k\pm1/4,k\pm1/(10x)\}\) with \(k\) the first multiple of 4 at or above \(x\), deduplicating equal \(a\). All 363 sums, including 111 exact integer hits in the support, passed. |

For the shell test the exact divisor summatory function gives all 5,283 component masses, including the central cores. Intervals of length \(h\ge\sqrt{x}\) have a sharper \(C=1\) coefficient \(A=2(3+\lceil\log_2(2x)\rceil)\), by pairing divisors up to \(\sqrt{2x}\) and summing \(2\sum_{d\le\sqrt{2x}}(h/d+1)\). The script tests every component against \(Ah\), encloses its charge using \(\pi>3\), checks exact partition of total support mass, and compares the sum of the enclosures with \(A(r+(8/3)x\eta J)\). The largest ratio was 0.163612 rounded up. For all 132 configurations with \(x\le1327\) it also computes an independent termwise upper enclosure using \(\max(a,k)\) and each individual distance. No test counts primes in an Andrica window. The two removed-charge controls fail on composite-supported examples as predicted.
