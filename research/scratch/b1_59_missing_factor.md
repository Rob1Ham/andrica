# B1_59–61. A prime minorant with a uniform error bound

For a fixed integer \(m\ge2\), form the polynomial
\[
 f_m(u)=u-u(1-u)^m+(1-u)u^m,\qquad
 W_m(n)=\sum_{d\mid n}\mu(d)f_m\bigl(\log(n/d)/\log n\bigr).
\]
This family uses the draw count as its subscript. The exponent-five weight of B1_58 has a different definition. The linear coefficient of \(f_m\) is zero, and \(f_m(u)+f_m(1-u)=1\). Use \(W_m\) on the squarefree sites of the Andrica window with least prime factor greater than \(p^{1/6}\). For \(N=H/\log p\) and \(P\) the actual number of primes, uniformly over prime starts,
\[
     0\le P-\sum W_m(n),\qquad
     \limsup_{p\to\infty}(P-\sum W_m(n))/N \le 8(5/6)^m .
\]
For \(m=42\) the polynomial has degree 43 and the right side is below \(0.0038\). This bounds the approximation error even in a hypothetical prime-free window. Proving that the sum is positive there would require new arithmetic.

## Where the sign comes from

Label the distinct primes of a squarefree \(n\) by \(i\), with \(t_i=\log q_i/\log n\) and \(\sum_i t_i=1\). Draw \(m\) independent labels with these probabilities. For a subset \(S\) write \(t_S=\sum_{i\in S}t_i\). The alternating sum
\[
  \sum_S(-1)^{|S|}t_S(1-t_S)^m
   =-\sum_i t_i\,\Pr(\text{the draws miss precisely }i).
\]
Indeed a draw sequence missing the set \(B\) contributes only through \(S\subseteq B\). For each marked \(i\in S\) cancellation over \(B\setminus\{i\}\) leaves a term only when \(B=\{i\}\), with negative sign. Lean proves the identity for arbitrary finite real weights, including zero draws and empty alphabets, and proves its two-sided error bound for nonnegative weights. [Finite identity](../../Andrica/MissingFactor.lean) · [Finite bound](../../Andrica/MissingFactorBound.lean)

Put \(h_m(t)=t(1-t)^m\). The linear part of \(W_m\) is 1 on primes and zero on squarefree composites by the ordinary von Mangoldt divisor identity. The remaining part is \((1-(-1)^{\Omega(n)})\sum_S(-1)^{|S|}h_m(t_S)\), by complementing the divisor in the reflected term. Thus \(W_m=1\) on primes, zero on all even-rank sites, and is nonpositive on odd-rank composites. Its debit there is bounded by
\[
  2\sum_i t_i(1-t_i)^m\le2(1-\min_i t_i)^m ,
\]
by allowing the draws to miss other labels too. The minimum exponent is at least \(1/6-o(1)\) uniformly on the retained sites. The ordinary upper linear sieve at level \(p^{1/2-\delta}\) and cutoff \(p^{1/6}\) gives a limiting rough count coefficient at most \(2/(1/2-\delta)\) for each small fixed \(\delta>0\), from \(F(s)=2e^\gamma/s\) for \(1<s\le3\). The summed floor errors are negligible and sending \(\delta\) to zero yields 4. Multiplication proves the displayed bound for fixed \(m\). These number-theoretic applications are on paper. [Sieve setup](b3_02_fermat_centers.md)

## The pointwise test

The comparison \((Z-\sum W_m)/N\le0.25\), where \(Z=S_2-N_4-K_4\), would imply the earlier open upper bound because \(\sum W_m\le P\). The exact rows in B1_57 express \(Z\) by divisor sums on actual smaller-prime cofactors. The resulting test needs a bound on signed divisors at one start. Increasing the degree only reduces the terminal approximation error. The \(1+\lambda\) control gives zero \(W_m\) at every site for every \(m\), and doubles \(Z\). It preserves factorization and the identities at each site while changing the measure assigned to that site. [Exact row identity and fixed-degree comparison](b1_57_cofactor_polynomials.md)

The verifier used 141 full windows and their 141 genuine prime-free interiors, covering all nine required records and starts up to \(9{,}000{,}000{,}001\). The three draw counts \(8,24,42\) gave respectively 137, 138 and 138 full-window passes at the stated threshold. All three failed at \(113,1327,8317\); only \(m=8\) also failed at 2411. In the interiors each had 55 passes. On full-window terminal deletion each had one pass; on \(1+\lambda\) each had zero. The largest observed normalized terminal debits were \(0.062063,0.001486,0.000044151\) rounded upward. All 846 full/interior debit comparisons were below the theoretical limiting coefficients. Exact identities used 84,728 site incidences per draw count, with independent logarithmic enclosures on 511, including all 386 interior incidences. All normalized enclosures had width below \(10^{-15}\). [Verifier](b1_59_missing_factor.py)

B1_62 takes \(m=42\) and sums the low divisors of the combined expression. The remaining statistic then receives exactly zero from prime sites. This gives a direct test of whether ordinary composite-site counts can satisfy the proposed uniform bound. [Calculation and failure threshold](b1_62_quarter_divisors.md)
