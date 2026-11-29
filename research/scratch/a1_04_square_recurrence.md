# A1_04. Squaring the shorter Dirichlet polynomial

Let $M\subseteq[1,T]$ consist of $R$ distinct positive integers. Write $P(t)=\sum_{m\in M}m^{-it}$, $Z_u(t)=\sum_{n=1}^u n^{-it}$ and $I_+(u)=\int_0^T|P Z_u|^2$. For $u\ge1$ put $D_u=\max_{1\le k\le u^2}\tau(k)$. Every estimate in this note is unconditional.

The canonical theorem controls the short-length term in the A1_03 bound at a longer cutoff. [Lean proofs](../../Andrica/SparseProductSquareRecurrence.lean)
$$
I_+(u)^2\le (21TR)\,13\pi^2D_u^2\,I_+(u^2).
$$

1. Time-domain Cauchy–Schwarz applied to $|P|$ and $|P||Z_u|^2$ gives $I_+(u)^2\le (\int|P|^2)(\int|P Z_u^2|^2)$. Zero-extending the coefficients of $P$ to $\lfloor T\rfloor$ bounds the first factor by $(T+20\lfloor T\rfloor)R\le21TR$.
2. The coefficient of $k^{-it}$ in $Z_u^2$ is the number of ordered pairs $v,w\in[1,u]$ with $vw=k$. Choosing $v$ specifies $w$, so this coefficient is at most $\tau(k)\le D_u$. The coefficients are supported on $[1,u^2]$.
3. Divide the grouped coefficients by $D_u$ and apply the upper integral comparison at length $u^2$. Multiply back by $D_u^2$ and apply the reverse comparison with all coefficients one. This bounds the second Cauchy–Schwarz factor by $13\pi^2D_u^2 I_+(u^2)$. Substitution in the A1_03 length reduction gives the square-root recurrence in (15). [Heath-Brown, proof of Theorem 4(iii)](https://arxiv.org/pdf/1808.02947#page=16)

## Rounding the length

An argument using $u=\lfloor\sqrt N\rfloor$ cannot assume $I_+(u^2)\le I_+(N)$. At $M=\{7,14\}$, $T=19$, the enclosed values give
$$
13.59939<I_+(4)/T<13.59940,\qquad 13.55518<I_+(5)/T<13.55519.
$$
The count increases from $J_4=18$ to $J_5=28$. Enlarging the cutoff preserves each admissible ordered pair, so $I_+(u^2)\le13TJ_{u^2}\le13TJ_N\le13\pi^2 I_+(N)$. This transfers the proof to nonsquare lengths at a fixed cost.

The finite gate tested $T=15,\ldots,23$ for this cutoff pair. It found the reversal at 19 and zero failures for the count and fixed-factor comparisons. The Cauchy–Schwarz and divisor test passed all 26 cases, including six equality cases, empty support, complex coefficients, repeated products and the nine record primes as multiplier labels. It checked 156 divisor indices. All normalized integral enclosures had width below $4.527\times10^{-28}$. [Gate and full inputs](a1_04_length_bootstrap_gate.py)

## Next estimate

At length $N\ge1$ choose $u=\lfloor\sqrt N\rfloor$. The cutoff comparison bounds the square-root term by a coefficient times $\sqrt{I_+(N)}$. The inequality $2b\sqrt y\le y+b^2$ then absorbs that term. For $N\ge T^{2/3}$ the paper calculation gives $I_+(N)\ll N^2 R^2+NRT D_u^2$ with absolute constants. For the global estimate, A1_05 instead starts at an exact square, avoiding a cutoff change in this first step. [Two-length calculation](a1_05_two_lengths.md) The local theorem `card_divisors_le_const_mul_rpow_of_pos` already supplies the needed subpower bound. [Canonical divisor theorem](../../Andrica/OptimalSeventeenThirtiethsWeylGateway.lean) The resulting mean square would be an input to Järviniemi's exceptional-gap proof. [Järviniemi, Proposition 2.2](https://arxiv.org/pdf/2212.10965)
