# A1_03. From nearby products to a Dirichlet mean square

Let $A(t)=\sum_{i\in S}c_i e^{it\nu_i}$ for a finite index set, arbitrary complex coefficients and real frequencies, including repeats. For $T>0$ put $I=\int_0^T|A(t)|^2\,dt$ and let $J$ sum $|c_i||c_j|$ over ordered pairs with $|\nu_i-\nu_j|\le 2\pi/T$. The targets are $I\le13TJ$ and, when all coefficients are real and nonnegative, $TJ\le\pi^2 I$. These are the comparisons in Heath-Brown's Theorem 4(i) with explicit constants. [Heath-Brown, Theorem 4 and Lemma 4](https://arxiv.org/pdf/1808.02947)

## Derivation and adversarial test

The tent $1-|t|/L$ on $[-L,L]$ has transform $L\,\operatorname{sinc}^2(Lu/2)$, including $u=0$. With $L=2T$ its weight is at least $1/2$ throughout $[0,T]$. Group frequencies in bins of width $2\pi/T$. At distance $d\ge2$ the squared sinc is at most $\tfrac18((d-1)^{-1}-d^{-1})$. Each row has total mass at most $13/4$ after counting the central bin and its two neighbors. Applying $2ab\le a^2+b^2$ to the bin masses gives $I\le13TJ$.

For the reverse direction use $L=T/2$. The squared sinc is at least $4/\pi^2$ on every near pair. Nonnegative coefficients make the other terms in the tent integral nonnegative as well. For real coefficients $|A(t)|^2$ is even, so this integral is at most $2I$.

Removing nonnegativity defeats every universal reverse constant. For $A(t)=K^{-it}-(K+1)^{-it}$ with positive integer $K$ and $T=1$, all four ordered pairs are near and $J=4$. The inequality $|1-e^{iu}|\le |u|$ gives $I\le\log^2(1+1/K)/3\le1/(3K^2)$. These are distinct frequencies in an actual nonzero Dirichlet polynomial. The upper comparison allows this example. The reverse comparison must be applied to the positive model when comparing lengths.

## Finite gate

The verifier directly integrates each exponential term and encloses the resulting expression using rational bounds. It tested 1,373 forward cases and the 74 cases eligible for the reverse bound. All passed. Of 1,299 signed or complex cases, 104 violated the proposed reverse inequality with constant $\pi^2$. The tests covered two coefficient alphabets on support $1,2,3,4$ at $T=1,7,32,128$, the nine record primes as frequency labels, five exact boundary pairs and frequencies just inside and outside a bin-width threshold. The independent tent formulas agreed in 378 nonzero-frequency and 134 zero-frequency checks. Maximum interval widths were below $3.819\times10^{-19}$ for the tent and $5.888\times10^{-25}$ for $I/T$. Record starts serve as multiplier labels here. [Reproducible test](a1_03_tent_gate.py)

## Applying the comparison to products

Write $R=|M|$ for a finite set of positive integers. Let $I_{a,b}(N)$ be the integral of the squared modulus of $(\sum_{m\in M}a_m m^{-it})(\sum_{n\le N}b_n n^{-it})$ over $[0,T]$, with positive inner indices and coefficient norms at most one. Write $I_+(N)$ for the case of all coefficients one. Using the frequencies $-\log(mn)$ keeps the multiplicity of equal products. With $J_N$ from A1_02, the upper comparison gives $I_{a,b}(N)\le13TJ_N$ and the positive reverse gives $TJ_N\le\pi^2 I_+(N)$. Hence for $N\ge0$ and $N_0\ge1$,

$$
I_{a,b}(N)\le416N^2R^2+
13\frac{N}{N_0}\bigl(TR^2+\pi^2 I_+(N_0)\bigr).
$$

The next arithmetic input groups the coefficients in the square of $\sum_{n\le N_0}n^{-it}$ by their product. For each integer $k\le N_0^2$ the multiplicity is at most its number of divisors. Time-domain Cauchy–Schwarz and the existing ordinary mean-value theorem then give the square-root recurrence in (15), with $M\subseteq[1,T]$. For nonsquare $N$, taking $N_0=\lfloor\sqrt N\rfloor$ requires comparing two distinct cutoff lengths. For $M=\{7,14\}$ and $T=19$ the A1_04 rational enclosures give $I_+(4)/T>13.5993$ and $I_+(5)/T<13.5552$. The ordered **counts** are monotone under extending a positive support, so the two integral comparisons give the needed bound with a fixed factor. Clearing this analytic step would still leave the large-value estimates and the translation to exceptional prime gaps. [Cutoff counterexample and divisor test](a1_04_length_bootstrap_gate.py) · [Heath-Brown, (15)–(16)](https://arxiv.org/pdf/1808.02947#page=16) · [Järviniemi, Theorem 1.1 and Proposition 2.2](https://arxiv.org/pdf/2212.10965)
