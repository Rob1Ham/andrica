# B1_57–58. Divisor estimates for the cofactor and the whole site

Retain the squarefree sites \(n\) of \(I_p=(p,p+H]\) with \(P^-(n)>p^{1/6}\) and write \(N=H/\log p\), \(t_q=\log q/\log n\). All primes of the interval survive. For a function \(f\) on \([0,1]\) set
\[
 V_f(n)=\sum_{d\mid n}\mu(d)f\left(\frac{\log(n/d)}{\log n}\right).
\]
Use \(f_3(x)=3x^2-2x^3\) and \(f_5(x)=f_3(x)+(9/2)x^2(1-x)^2(1-2x)\). Write \(U=V_{f_3}\) and \(V=V_{f_5}\). Both have \(f(0)=0,\ f(1)=1,\ f(x)+f(1-x)=1\) and no linear term. Pairing complementary divisors gives zero on squarefree sites with an even number of prime factors. Both weights equal 1 on primes. [Cubic divisor identities](b1_54_cubic_minorant.md)

**Uniform paper result.** At every sufficiently large prime start,
\[
       0\le P-\sum_{\rm rough,sf}V(n)<0.171\,N.
\]
The bound measures how much the explicit quintic divisor sum can underestimate the number of primes. It gives no positive lower bound for that sum by itself.

## The smaller-prime rows

The sum \(R(n)=\sum_{q\mid n,\ q\ {\rm prime},\ q^2<n}2t_q\,U(n/q)\) yields \(2t_{\min}\) at semiprimes and \(-C(n)\) at quartets, and vanishes on the remaining sites, including primes. For four prime exponents \(t_i\),
\[
 C(n)=24\left(\prod_i t_i\right)\sum_i(1-t_i)^{-3}\le 8/9.
\]
The three factors left after removing any one prime give a cubic debit \(12abc\le4/9\) in their own log proportions. All four primes are below \(\sqrt n\), and the four multipliers \(2t_i\) sum to two. This proves the bound, with equality in the limit at equal exponents. Consequently \(R-U\) and \(R-V\), summed on the sites, each majorize the desired \(S_2-N_4-K_4-P\) at a fixed start.

There is also an **exact** row weight for \(S_2-N_4-K_4\). Put \(F(u)=\max(0,\min(1,3u/2-1/4))\), \(J_t(u)=(1-2t-2(1-t)u)_+\), and use
\[
 F_t(u)=F(u)-\frac{J_t(u)-J_t(1-u)}{8t}\qquad (0<u<1),
 \qquad F_t(0)=0,\quad F_t(1)=1.
\]
It has the same complementary symmetry. Inside a quartet the three residual prime log proportions \(u_i=t_i/(1-t)\) lie between \(1/5-o(1)\) and \(3/5+o(1)\). Indeed the other two factors have exponents at least \(1/6-o(1)\) and \(1-t\le5/6+o(1)\). Here \(F\) is linear and \(J_t(1-u_i)=(2t_i-1)_+=0\). On this residual triple the value of \(V_{F_t}\) is
\[
 -2+2\sum_i F_t(u_i)
  =-1/2-\sum_{r\ne q}(1-2(t_q+t_r))_+/(4t_q).
\]
Multiplying by \(2t_q\) and summing \(q\) charges 1 and each positive unordered pair weight exactly once. On a semiprime the residual prime contributes 1. On triples and quintuples the residual even rank gives zero. Thus summing these exact rows gives \(Z=S_2-N_4-K_4\), with no separate count of terminal primes or quartets. A small check on the scope matters here. Trying instead to lower-sieve the complementary factor in a two-prime product row of exponent \(s\ge1/3\) has level at most \(5/8-s\) in the existing factorable argument, and at most \(5/18\) in the separated argument. Both fall below \(2(1/6)\) required for a positive ordinary lower linear sieve on the remaining rough factor. [Paired sieve levels](b1_55_signed_balance.md)

## A fixed-degree uniform bound on the error

If \(a,b,c\) are the prime log proportions on a triple and \(e_2=ab+bc+ca\), direct expansion gives
\[
  U(n)=-12abc,\qquad V(n)=-30abc(1-3e_2).
\]
On five factors the quintic has value \(-1080\prod t_i\) by its leading finite difference. Six distinct prime factors above the sixth-root cutoff cannot fit for large \(p\). Both debits are nonnegative. In the long-interval simplex measure their respective quintic coefficients are \(5/128\) and \(1/3456\). For triples the integral is \(5\int(1-3e_2)\) on a triangle of area \(1/8\), where the average of \(1-3e_2\) is \(1/16\). For five factors the product density cancels the five exponents, leaving \(9(1/6)^4/24\). The cubic row credit has continuum coefficient \(2\int_{1/6}^{1/2}(1/2-t)^2/(1-t)^3\,dt=2\log(5/3)-0.96\), by fixing the marked prime and integrating the complementary triple over its two-dimensional simplex. Thus \(R-U\) has coefficient \(0.21\), and \(R-V\) has coefficient \(0.96-1+5/128+1/3456<-0.00064\). The typical-start argument gives these limits away from an exceptional set. The uniform debit bound below requires no typical-start assumption. [Short-interval argument](b1_56_rank_rows.md)

Order a triple \(a\le b\le c\) and define \(g(t)=30t^2(1-2t)(1-3t)^2\) on \([1/6,1/3]\), zero elsewhere. Freezing the rough threshold at \(n\) changes endpoint estimates by \(o(N)\), as follows from the marked upper sieve on shrinking fixed exponent strips. The triple debit is at most \(0.58(g(a)+g(b))\). For verification write \(a=(1-X)/3,\ b=(1-vX)/3,\ c=(1+(1+v)X)/3\) with \(0\le X\le1/2\), \(-1/2\le v\le1\). When \(X=0\) both sides vanish. For \(v\ge0\) the ratio equals
\[
 \frac{(1-X)(1-vX)(1+(1+v)X)(1+v+v^2)}
      {3[d(X)+v^2d(vX)]},\qquad d(y)=(1-y)^2(1+2y).
\]
Bounding every factor in the appropriate direction on a rational \(64\times64\) grid gives an upper bound \(18304968877/31577440000<0.58\). For \(v<0\), use \(1+v+v^2\le1\), \(bc\le(1-a)^2/4\) and divide by \(g(a)\) to bound the ratio by \((1-a)^2/[12a(1-2a)]\le25/48\). Charge the resulting nonnegative \(g\) to every eligible small prime divisor. The pooled upper sieve of B1_55 with level \(5/8-t\) gives
\[
 \limsup D_3/N\le0.58\int_{1/6}^{1/3}\frac{2g(t)}{t(5/8-t)}\,dt<0.139713.
\]
For five factors the individual debit is at most \(1080/5^5\). At least three unordered pairs have exponent sum \(\le2/5\). Otherwise in increasing order both \(t_1+t_4\) and \(t_2+t_3\) exceed \(2/5\), while \(t_5\ge1/5\). Apply the B1_55 two-prime row bound at \(1/3\le s\le2/5\), with \(A(s)=\min(1-2s,1/2-2s/3)\). It bounds the quintuple debit divided by \(N\) in the limit by
\[
 \frac{1080}{3\cdot5^5}\int_{1/3}^{2/5}\frac{2\log(6s-1)}{sA(s)}\,ds<0.030601.
\]
The endpoint \(2/5\) can be approached from above before the limiting passage to cover the difference between \(\log n\) and \(\log p\). The directed calculation bounds the combined limsup by \(0.170313\), proving the claimed eventual inequality. [Rational certificate and exact row checks](b1_58_quintic_bounds.py)

## What remains at a single start

Across 141 genuine starts the gates \(\sum(R-U)\le0.25N\) and \(\sum(R-V)\le0.25N\) passed in 134 and 137 full windows, respectively. The quintic failures were \(113,1327,2411,8317\). Both comparisons passed in just one full window after deleting terminal prime weights and in zero after the \(1+\lambda\) reweighting. The latter assigns twice the actual weight to even ranks and zero to odd ranks. All divisor identities still hold on individual sites. The synthetic weights change unit counting measure. The true shorter prime-free interiors passed the two comparisons in 48 and 55 cases. At \(9{,}000{,}000{,}001\) the quintic score was \(-0.020047N\). Deleting primes only there and increasing terminal weights at the other starts to preserve the normalized sample means raises the holdout score to \(0.981034N\). The full signed tests covered 84,728 squarefree rough incidences. A second verifier checked the exact \(F_t\) row on 28,563 sites, including 505 quartets. It checked the \(0.171N\) debit in ten full windows and their ten true prime-free interiors, with no failures. The finite gate gives no effective onset for the paper bound. [Signed cofactor verifier](b1_57_cofactor_polynomials.py) · [A uniform approximation with tunable error](b1_59_missing_factor.md)
