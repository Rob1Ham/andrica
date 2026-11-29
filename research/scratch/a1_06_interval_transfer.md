# A1_06. From a sparse mean square to short-interval comparisons

Järviniemi’s Proposition 2.2 controls the mean square of a product with bounded coefficients. Proposition 2.1 concerns a different quantity. For coefficients $c_k$ supported in $[x,2x]$ with $|c_k|\ll(\log x)^C\tau(k)^C$, set $F(s)=\sum c_k k^{-s}$. Let $M(s)=\sum_{j=1}^R\zeta_j m_j^{-s}$ for distinct integer grid labels $m_j\in[x/H_0,3x/H_0]$ and unit phases. The premise is that uniformly over these choices,
$$
\int_{T_0\le|t|\le T}|F(it)M(it)|\,dt\le Rx/S^\epsilon.
$$
With the paper's scales and fixed $0<\epsilon\le1$, Proposition 2.1 then compares the short and long interval sums at the same grid point outside $O(R)$ exceptional grid points. [Järviniemi, Proposition 2.1](https://arxiv.org/pdf/2212.10965#page=7)

## Why a mean square alone leaves the high-frequency input open

Take large integer $x$ and choose $t_*$ at distance at least $1/4$ from either endpoint of $[T_0,T]$. Set $c_k=k^{it_*}$ on $[x,2x]$ and $\zeta_j=m_j^{it_*}$. These obey the coefficient bounds. For $|t-t_*|\le1/4$, rotating each sum by its lower endpoint puts all dense phases within $\log(2)/4$ of zero and all sparse phases within $\log(3)/4$. Since $\log2<1$, $\log3<2$ and $\cos v\ge1-v^2/2$, the integral just on this half-unit interval is at least $217Rx/512$. This violates the proposed high-frequency saving as $S^\epsilon\to\infty$. The mean-square estimate includes these polynomials.

There is also an obstruction with $c_k\in\{0,1\}$. Divide the arguments of $k^{-it_*}$ into four angular sectors and keep the largest sector. It contains at least one fourth of the terms. After rotation, the arguments throughout the same half-unit interval lie within $\pi/4+\log(2)/4<\pi/2$ of zero. The lower bound remains a positive constant times $Rx$. The construction uses only support and coefficient magnitude. The actual prime-detecting polynomials have prescribed factorizations and factor lengths that this construction does not verify. Järviniemi uses those restrictions in Claim 5.1, Proposition 6.1 and the subsequent sieve. [Structure of the arithmetic polynomials and Claim 5.1](https://arxiv.org/pdf/2212.10965#page=25)

## A testable input in the interval transfer

Define $K_d(t)=((1+d)^{it}-1)/(it)$ for $t\ne0$ and $K_d(0)=\log(1+d)$. For $0\le a\le b$ and $b>0$ the short-minus-scaled-long kernel satisfies
$$
|K_a(t)-(a/b)K_b(t)|\le \tfrac12 a(b-a)\sqrt{1+t^2}.
$$
Indeed $K_a(t)=a\int_0^1(1+av)^{it-1}\,dv$. The derivative of $(1+y)^{it-1}$ has modulus $\sqrt{1+t^2}/(1+y)^2$ for $y\ge0$. Integrating the difference over $v$ supplies the factor $1/2$. Omitting the multiplier $a/b$ fails already at $t=0$ with $b=1$ and $a\to0$. This test targets the cancellation at low frequency. The separate truncated Perron estimate must respect the half-open endpoints, and the endpoint error sum needs the short-interval divisor bound of Lemma 2.3. [Paired kernels in the proof of Proposition 2.1](https://arxiv.org/pdf/2212.10965#page=9)

The rational-enclosure kernel test passed 654 cases, including 294 zero right-hand sides, 66 at zero frequency, 294 at negative frequency, and 147 with $b/2<a<b$. The largest upper bound on the squared ratio for a positive right-hand side was below 0.999999006. The residual coordinates had enclosure widths below $1.143\times10^{-30}$. Four controls omitting $a/b$ failed at $b=1$, $t=0$. The nine record primes selected parameter scales. [Reproducible low-frequency gate](a1_06_paired_kernel_gate.py)

Lean verifies the value at zero, the exponential quotient at nonzero frequency, the continuity and difference bound for the density, and the paired estimate for all real frequencies. All five theorems are unconditional. The half-open inversion that connects an interval count to these kernels is tested separately in A1_07. [Kernel proofs](../../Andrica/PairedPerronKernel.lean) · [Half-open inversion and controls](a1_07_damped_perron.md)

The published exceptional-gap bound at square-root scale still permits an isolated failure. A direct route needs either a same-start bound on the excess of semiprime weight in a prime-deficient window, or a composite-run construction with a controlled least start. [Published gap conversion, Lemma 3.1](https://arxiv.org/pdf/2212.10965#page=10) · [Signed weights at fixed prime starts](b1_29_signed_model.md) · [CRT height constraint](b3_01_cover_height.md)
