# A1_07. A finite Perron integral with half-open endpoints

For real $u\le v$, $\eta>0$ and $T\ge0$ put
$$
P_{\eta,T}(u,v)=\frac1\pi\int_0^T\int_u^v e^{-\eta t}\cos(zt)\,dz\,dt.
$$
Take $E_\eta(0)=1/2$ and $E_\eta(z)=\min(1/2,\eta/(\pi|z|))$ elsewhere. The estimate under test is
$$
\left|1_{\{u<0\le v\}}-P_{\eta,T}(u,v)\right|
\le E_\eta(u)+E_\eta(v)+(v-u)e^{-\eta T}/(\pi\eta).
$$
For positive endpoints $a\le b$ and a positive integer $k$, substituting $u=\log(a/k)$ and $v=\log(b/k)$ selects exactly $a<k\le b$. At $t\ne0$ the inner integral is $e^{-\eta t}(\sin(vt)-\sin(ut))/t$. At $t=0$ it is $v-u$. The factor $e^{-\eta |t|}$ is at most one in the continuous integral premise of Järviniemi’s Proposition 2.1. [Proposition 2.1 and its scales](https://arxiv.org/pdf/2212.10965#page=7)

## Proof and endpoint obstruction

Exchange the two integrals over the compact rectangle. The time integral is the real part of $(e^{(-\eta+iz)T}-1)/(-\eta+iz)$. Its difference from $\eta/(\eta^2+z^2)$ has absolute value at most $e^{-\eta T}/\sqrt{\eta^2+z^2}\le e^{-\eta T}/\eta$. Integration in $z$ gives the last term in the bound and the arctangent difference divided by $\pi$. For $z>0$ the discrepancy between $1_{z\ge0}$ and $1/2+\arctan(z/\eta)/\pi$ equals $\arctan(\eta/z)/\pi$. Oddness gives the same absolute value at negative $z$. The discrepancy at zero equals $1/2$. Subtract the two endpoint values and use the triangle inequality.

The hypotheses permit an exact endpoint. With $T=1$, $\eta=4$ and $(u,v)=(0,32)$ or $(-32,0)$, dropping the charge at zero gives a strict failure in both orientations. The constant $1/2$ at a hit is necessary in the limit. Set $T=1$, $\eta=L\to\infty$, $u=0$, $v=L^2$. The angle approaches $\pi/2$, the nonzero endpoint charge tends to zero, and the truncation error is at most $Le^{-L}/\pi$. Reversing to $u=-L^2,v=0$ tests the included endpoint.

## Finite checks

The gate integrates the truncated kernel independently of the arctangent proof. Set $A=Tu$, $B=Tv$, $L=T\eta$. For $z=A,B$ it computes the imaginary part of $\sum_{n=1}^{220}(-L+iz)^n/(n\,n!)$. The difference of the two primitives gives $\pi P_{\eta,T}$. The separate primitive remainder is at most $(L+|z|)^{221}/(221\cdot221!)$, by Taylor's integral remainder and exponential decay along the segment. The verifier rounds complex multiplications in fixed-point arithmetic, propagates their Euclidean error, and encloses the logarithms, $\pi$ and $e^{-L}$. Equal endpoints cancel exactly.

All 180 signed-grid cases passed with $L\in\{1/2,1,2,4\}$ and $A,B\in\{0,\pm1,\pm2,\pm8,\pm32\}$. All 405 integer-endpoint cases passed with $T=k=p$ at the nine specified record starts, endpoints $p-2$ through $p+2$ and $L\in\{1,2,4\}$. There were 171 equal pairs, 70 left-only hits, 70 right-only hits and 172 strict interior cases across the two groups. Every enclosure for $\pi$ times the residual has width below $10^{-13}$. Both controls omitting the hit charge failed. The test compares the numerical kernel directly with the selected indicator. [Reproducible gate](a1_07_damped_perron_gate.py)

## Kernel verification

Lean proves the damped-cosine error, the step-function bound at every real endpoint, the oriented arctangent integral, the finite half-open inversion and the reduction of a translated cosine integral to the multiplicative width kernel. The time cutoff can be zero in the inversion. All five declarations use only the standard audited axioms. [Canonical theorems](../../Andrica/DampedPerronInterval.lean)

## Remaining arithmetic

With $\eta=L/T$ and $L$ proportional to $\log x$, the last term decays by a power of $x$ after allowing for $1/\eta$. The two endpoint errors must still be summed against the actual coefficient bounds. For $a,k\asymp x$, $|\log(a/k)|\gg |a-k|/x$, so the near-endpoint mass is on length $O(x\eta)$ and a dyadic shell at distance $h$ has weight $O(x\eta/h)$. A1_08 supplies the required uniform divisor moment and sums the charges on paper. [Divisor estimate and application](a1_08_divisor_endpoint.md) The high-frequency arithmetic saving and the conversion to an exceptional-gap count remain separate obligations. An isolated empty window is compatible with the published exceptional-set result. [Source, Lemma 2.3 and the interval comparison](https://arxiv.org/pdf/2212.10965#page=8)
