# Ford–Maynard and the Andrica window

Kevin Ford and James Maynard, *On the theory of prime-producing sieves*, July 16, 2024. Page numbers refer to the [project copy](../../prime-producing-sieves.pdf).

## Testing the window indicator

Let $p$ be a sufficiently large prime, $H=\lfloor 2\sqrt p\rfloor+1$, $I=(p,p+H]$, and $x=2p$. The paper works on $D=(x/2,x]=(p,2p]$. Take $a_n=(p/H)\mathbf 1_I(n)$, which has average one on the integers of $D$. For $w=a-b$, condition (I) on p. 2 takes a maximum over intervals at each divisor $m$. Its $m=1$ term requires

$$
\left|\sum_{n\in J}(a_n-b_n)\right|\le x/(\log x)^B
\quad\text{for every interval }J\subseteq D.
$$

- With $b_n=1$ on $D$, taking $J=I$ gives discrepancy $p-H\sim x/2$. This violates the bound for every fixed $B>0$ as $p\to\infty$.
- For any nonnegative comparison $b$, take $J=(p+H,2p]$. Then (I) bounds the entire mass of $b$ outside the window by $x/(\log x)^B$. Hypothesis (b.1) on p. 12 requires total prime mass at least $x/(\log x)^{\varpi}$. For $B>\varpi$ and sufficiently large $x$, subtraction gives positive prime mass inside $I$. Verifying these two assumptions for this choice of $a$ already yields the desired prime before invoking Type II.

Lemma 4.6 on p. 13 supplies a comparison supported on a terminal interval of length $y\ge x^{1-\nu/11}$. At the proposed factor-exponent band $[14/30,15/30]$, the width is $\nu=1/30$, so the lemma requires $y\ge x^{329/330}$. The Andrica window has length of order $x^{1/2}$.

## What to transfer

Sections 6 and 7 give a way to test which information about factorizations forces a positive prime count. Theorem 7.3 on p. 37 requires a sign condition on the sum of a weight over subsets of the factor exponents. For prime detection, the resulting lower bound must be positive. The repo's [finite countermodel](b1_03_harman_band_countermodel.py) provides a first test. A candidate estimate that also holds in this zero-prime model needs additional input to force positive prime mass in the model.

For a short-interval adaptation, write down the exact weighted sum delivered by the proposed decomposition in a single window. Compare its coefficient ranges, signs, and error to the [existing product-sieve bounds](../../Andrica/VaughanPrimeDiscrepancyAssembly.lean). Those bounds control specified sieve weights at level $X^{0.585}$. Ford–Maynard (II) quantifies over every pair of divisor-bounded coefficient sequences in its band.
