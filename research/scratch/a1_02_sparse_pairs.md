# A1_02. Counting near-equal products for the exceptional-gap estimate

Järviniemi's unconditional Theorem 1.1 bounds the total length of prime gaps at least $\sqrt X$ starting in $[X,2X]$ by $O_\epsilon(X^{0.57+\epsilon})$. Dividing by the minimum cost $2\sqrt X$ of an Andrica failure gives a paper bound of $O_\epsilon(X^{0.07+\epsilon})$ possible failures in that shell. The proof uses an estimate for the mean square of a product of two Dirichlet polynomials. We obtain a direct elementary proof of its discrete counting step. The local library proves both this count and the ordinary continuous mean-value theorem. [Järviniemi, Theorem 1.1 and Proposition 2.2](https://arxiv.org/pdf/2212.10965) · [Local mean-value theorem](../../Andrica/DirichletPolyMVT.lean)

## First discrete target

Take $T\ge1$, a set of $R$ distinct positive integers $\mathcal M\subset[1,T]$, and positive integers $N,N_0$. For each ordered pair $m_1,m_2\in\mathcal M$ let $S_N$ be the positive integer pairs $n_1,n_2\le N$ with $|\log(m_1n_1/(m_2n_2))|\le2\pi/T$. Put $J_N=\sum_{m_1,m_2}|S_N|$. Then

$$J_N\le 32N^2R^2/T+(N/N_0)(R^2+J_{N_0}).$$

This explicit version of Heath-Brown's Lemma 6 holds with $N_0$ on either side of $N$. It follows by counting slopes. [Heath-Brown, *The differences between consecutive smooth numbers*, Lemma 6](https://arxiv.org/pdf/1808.02947#page=12)

1. **One direction.** If all hits lie on one ray, let $(a,b)$ be its primitive positive integer point and $U=\max(a,b)$. The slope satisfies the strip condition, which is unchanged by scaling. Hence $|S_N|=\lfloor N/U\rfloor$ and $|S_{N_0}|\ge\lfloor N_0/U\rfloor$. Thus $|S_N|\le(N/N_0)(1+|S_{N_0}|)$. Empty sets obey this inequality too.
2. **Two or more directions.** Order the distinct reduced slopes $s_i=a_i/b_i=n_1/n_2$. Write $k_i=\lfloor N/\max(a_i,b_i)\rfloor$ for their positive multiplicities. Consecutive slopes satisfy $s_{i+1}-s_i\ge1/(b_i b_{i+1})\ge k_i k_{i+1}/N^2$, since their cross-difference is a nonzero integer. Each adjacent product is at least either of its endpoints. Therefore $\sum_i k_i\le2\sum_i k_i k_{i+1}\le2N^2(s_{\rm last}-s_{\rm first})$, with the product sum over adjacent pairs.
3. **Width.** Swap coordinates to ensure $m_2/m_1\le1$. The slope interval has width at most $e^\delta-e^{-\delta}$ for $\delta=2\pi/T$. If $T\ge20$, then $\delta<1/3$, $e^{1/3}<3/2$, and $e^\delta-e^{-\delta}\le(5/2)\delta$ by the mean value theorem applied separately on either side of zero. We obtain $|S_N|\le10\pi N^2/T<32N^2/T$. For $T<20$ use $|S_N|\le N^2$. Summing the two alternatives gives the stated result.

The one-ray term is essential. Choose $\mathcal M=\{1\}$ and $N=1$. There is one hit even at $T>32$, where the rank-two estimate alone falls below one.

The executable test checks the actual strip and both branches of the count in 206,704 configurations, with zero failures. Its dense grid uses multipliers 1 through 16, eight values of $T$ from 20 to 8,192, nine lengths $N$ and eight comparison lengths $N_0$. Among the 18,432 dense cases before varying $N_0$, 5,636 were empty, 5,382 lay on one ray and 7,414 had at least two slopes. Further tests use sparse supports, the nine required record primes as multiplier labels, an exact rational slope boundary, and $T<20$. The code encloses the exponential thresholds with rationals, checks that no classification is ambiguous and independently counts hits by rows. The record-prime cases concern the strip predicate. [Finite gate](a1_02_sparse_pair_gate.py)

## How this enters the mean square

For $M(t)=\sum_{m\in\mathcal M}\zeta_m m^{-it}$ with $|\zeta_m|=1$, and $Q(t)=\sum_{n\le N}q_n n^{-it}$, Järviniemi's Proposition 2.2 bounds $\int_0^T|M Q|^2$ by a constant depending on $\epsilon$ times

$$\|q\|_\infty^2\big[N^2R^2+(NT)^\epsilon(NRT+NR^{7/4}T^{3/4})\big].$$

For $R^3\le T$ the last term is absorbed by $NRT$. The canonical theorem applied to $M$ gives $\int_0^T|M|^2\le21TR$. Applying it to $Q$ and using $|M|\le R$ gives $NR^2(T+20N)\|q\|_\infty^2$, sufficient for $N\ge T$. Grouping by $mn$ also suffices when $N\max\mathcal M\le T$, by Cauchy–Schwarz on each coefficient and the divisor bound. The missing regime includes sparse support near $T$ with $1\ll N\ll T$.

The analytic bridge compares a polynomial's integral with its near-equal frequency pairs. For finite $A(t)=\sum_k c_k k^{-it}$ put $J_{\rm abs}=\sum_{|\log(k/l)|\le2\pi/T}|c_kc_l|$. The compact tent $(1-|t|/(2T))_+$ has integral transform $2T\,\operatorname{sinc}^2(Tu)$ at frequency $u$, with $\operatorname{sinc}(u)=\sin(u)/u$. It is at least $1/2$ on $[0,T]$. Bin the log frequencies in intervals of width $2\pi/T$ and write $b_i$ for the coefficient masses in absolute value. At bin distance $d\ge2$ the squared sinc is at most $1/(4\pi^2(d-1)^2)$. Shifted Cauchy–Schwarz gives $\sum_i b_i b_{i+d}\le\sum_i b_i^2\le J_{\rm abs}$. Including both adjacent bins and using $\sum_{n\ge1}n^{-2}\le2$ yields $\int_0^T |A|^2\le13T J_{\rm abs}$. The reverse comparison for real nonnegative coefficients uses $(1-2|t|/T)_+$ and $\sin u/u\ge2/\pi$ for $|u|\le\pi/2$, giving $TJ_{\rm abs}\le\pi^2\int_0^T|A|^2$. [Heath-Brown, Lemma 4 and the length recursion (15)](https://arxiv.org/pdf/1808.02947#page=10)

**Kernel verification.** `nearProductCount_length_reduction` proves the displayed recurrence for every real $T>0$, every finite set of positive multipliers, $N\ge0$ and $N_0\ge1$. Its hypotheses impose no upper bound on the multipliers. A1_03 now proves the integral comparison and the analytic length reduction. The two choices of $N_0$ in Heath-Brown's recursion remain. [Time-integral proof](a1_03_product_energy.md) The full product mean square would also leave Järviniemi's large-value and Harman-sieve arguments to formalize. [Canonical theorem](../../Andrica/NearProductCounting.lean)
