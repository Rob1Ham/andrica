# B1_62. How far can the small-divisor upper sieve go?

Use \(z=1/6,\ c=5/8,\ m=42\), and the definitions of \(W_m\), \(Z=S_2-N_4-K_4\), and \(F_t\) in the preceding notes. We test the divisor sum \(G=Z-\sum W_m\) against \(0.25N\), with \(N=H/\log p\). The endpoint convention is \(t_D=\log D/\log n\) for \(D\mid n\). [Exact smaller-prime rows](b1_57_cofactor_polynomials.md) · [Terminal approximation](b1_59_missing_factor.md)

On each squarefree rough site, expanding the exact rows gives the following contribution at divisor \(D\):
\[
 -\mu(D)\left[f_m(1-t_D)+
 \sum_{\substack{q\mid D,\ q\ {\rm prime}\\q^2<n}}2t_q\,
 F_{t_q}\left(\frac{1-t_D}{1-t_q}\right)\right].
\]
Indeed write \(D=qe\) in each marked row and use \(\mu(e)=-\mu(D)\). For \(z\le v\le1/3\), the divisors \(D\le p^v\) consist of 1 and single primes. The unit term contributes \(-1\) on every site. A prime label \(q\le p^v\) contributes \(w(t_q)=1+2t_q-f_m(t_q)\). Write the sum of these terms as \(L_v\) and the rest as \(J_v=G-L_v\). **Every terminal prime contributes exactly zero to \(J_v\)**. Deleting their site weights changes only \(L_v\).

Let \(R=(16/5)\log(11/4)\). The B1_55 lower rough sieve and upper marked sieve imply
\[
 \limsup L_v/N\le -R+\int_z^v\frac{2w(t)}{t(c-t)}\,dt,\qquad
 B(v)=0.25+R-\int_z^v\frac{2w(t)}{t(c-t)}\,dt .
\]
The marks have nonnegative weights. On small fixed exponent slabs we may freeze them in the pooled upper sieve, then let the mesh and the level slack tend to zero. A uniform \(\limsup J_v/N\le B(v)\) would suffice for the original comparison in the limiting sense, leaving strict slack against the lower coefficient \(>0.255\). For example at \(v=1/4\) the low terms alone cost less than \(-0.895N\) eventually. The hypothesis that higher divisors could then be bounded by \(1.145N\) fails even on genuine starts of relative density one. [Sieve estimates](b1_55_signed_balance.md)

## Where the arithmetic mean overtakes the budget

Let \(C_4\) be the continuum coefficient of \(N_4+K_4\). Convolving two labeled prime pairs with total exponent \(s\), then dividing by the number of orders, gives
\[
 C_4=\int_{1/3}^{1/2}(4/3-2s)
       \frac{\log(6s-1)\log(5-6s)}{s(1-s)}\,ds .
\]
For an ordered pair the density is \(2\log(6s-1)/s\). The count of unordered quartets uses a factor \(1/24\) and both halves of the product range. To count \(K_4\) choose the marked pair in six ways and integrate only on \(s<1/2\), multiplying by \(1-2s\). These give the two terms \(1/3\) and \(1-2s\) in the prefactor.

Write \(\omega\) for Buchstab's function. With factor cutoff \(z\) and cofactor exponent \(s\), the continuum density summed over all ranks is \(\omega(s/z)/z\). To see this directly, let \(b(s)\) be the sum of the unordered simplex densities over positive ranks. Multiplying by \(s=\sum t_i\) removes one prime denominator in each summand. Hence \(sb(s)=1+\int_z^{s-z}b(u)\,du\) for \(s\ge2z\), with \(sb(s)=1\) on \([z,2z]\). This is the defining differential-delay equation. The mean normalized terminal debit \(\epsilon\) exists by the same simplex argument and lies in \([0,8(5/6)^{42}]\). The limiting coefficient of \(J_v\) on a relative-density-one set of prime starts is therefore
\[
 h(v)=2\log(5/3)-C_4-1+\epsilon+6\omega(6)
       -\int_z^v \frac{6\omega(6(1-t))\,w(t)}t\,dt .
\]
For the prime count use the short-interval prime theorem on the same typical starts. For the rough sites and marked rows use the product estimates across ranks, including their weights, proved in B1_56. [Typical individual windows](b1_56_rank_rows.md)

| Cutoff \(v\) | Sufficient budget \(B(v)\) | Genuine coefficient \(h(v)\), enclosing the unknown terminal debit |
|---:|---:|---:|
| \(1/6\) | \([3.487122,3.487123]\) | \([3.286487,3.290650]\) |
| 0.19 | \([2.796075,2.796125]\) | \([2.766409,2.770679]\) |
| 0.20 | \([2.510987,2.511054]\) | \([2.559903,2.564215]\) |
| 0.25 | \([1.146041,1.146171]\) | \([1.639638,1.644123]\) |

The two curves cross exactly once between \(2899/15000\) and \(1163/6000\). Their difference \(B-h\) decreases strictly since \(2/(c-t)>6\omega(6(1-t))\) on this range. In fact \(\omega(u)\le0.57\) for \(u\ge2\). On \([2,3]\) this follows by maximizing \((1+\log(u-1))/u\), and the delay equation preserves the bound thereafter. The verifier encloses \(u\omega(u)\) on successive rational mesh intervals, uses its monotonicity to bound its derivative on the next interval, and integrates the two prime labels with directed rounding. This obstruction applies to budgeting \(L_v\) by the separate lower and upper sieves above. It leaves open a correlation estimate for \(L_v\) and \(J_v\) at the same start. [Rational integral certificate](b1_62_buchstab_budget.py)

## What the finite controls distinguish

The gate uses all 141 B1_56 starts. When testing \(v=.19,.20,.25\) it compares \(J_v/N\) to 2.796, 2.511, 1.145 respectively. The corresponding low trials use \(-2.5461,-2.261,-.895\). These finite decimal trials are stated independently of the exact limiting budgets.

| Test population | \(v=.19\) | \(v=.20\) | \(v=.25\) |
|---|---:|---:|---:|
| Full windows passing the high trial | 141 | 127 | 6 |
| Full windows passing the low trial | 60 | 103 | 140 |
| Shorter prime-free interiors passing the high trial | 94 | 85 | 72 |
| Parity-reweighted full windows passing the high trial | 5 | 2 | 1 |

Deleting primes leaves every individual \(J_v\) unchanged. In the full window at \(9{,}000{,}000{,}001\), the genuine \(J_{.19}/N\) is 2.708825; parity weighting gives 4.608524. At \(p=1357201,4375039,4656263\) the parity model satisfies both the finite rough-count lower trial \(3.237N\) and the low upper trial \(-2.5461N\), yet gives complementary scores \(4.69791,4.85360,4.58157\). The corresponding asymptotic parity coefficient is at least 4.0144. To see this, even ranks give \(2(2\log(5/3)-C_4)\) in \(G\) and at least \(2\log5\) in the rough count, while the marked debit is at most twice its genuine mean. The model keeps every factorization. It changes unit counting measure. These examples defeat inference from the two scalar tests alone. They do not establish preservation of a full distribution theorem for proper factors. [Literal divisor expansion and finite gates](b1_62_quarter_divisors.py)

The next comparison keeps \(v=.19\). An affirmative bound there has to control the residual composite mass at a single start. Separating sites according to whether their factorizations use smaller primes shows exactly which negative contributions the estimate needs. [Single and multiple small primes](b1_63_marked_composites.md)
