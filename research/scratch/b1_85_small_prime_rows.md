# B1_85. The signed partner sum on cofactors with prescribed divisors

Fix \(0<\epsilon<.002\), \(C=p^{.002-\epsilon}\), \(N=H/\log p\) and either choice of labels, weights and cutoffs in B1_84. For each squarefree integer \(c>1\), let
\[
 B_c(p)=\sum_{q\in Q}g(q)
   \sum_{\substack{p<qk\le p+H\\c\mid k}}II(k).
\]
For every fixed \(A>0\) the following unconditional paper estimate holds at **every** sufficiently large prime start:
\[
       \sum_{1<c\le C,\ c\ {\rm squarefree}}\lvert B_c(p)\rvert
                 \ll_{\epsilon,A} N(\log p)^{-A}.
\]
The absolute value follows the signed sum over all prime labels and all multiples of \(c\). A truncated inclusion–exclusion argument below gives a stronger consequence. With \(K=\lceil32\log\log p\rceil\), one may restrict to cofactors with least prime factor above \(p^{.001/K}\) at cost \(O(N/\log^{20}p)\). In particular one may remove the **combined signed contribution** from cofactors with a prime factor at most \((.002-\epsilon)\log p\), at cost \(o(N)\). Both signs occur at genuine sites. In the finite full-range lab, every positive row at the first start with \(U=3\) had \(6\mid k\). The theorem concerns the sum over the complete forced-divisor rows as the cutoff grows. It leaves a possible isolated prime-free window open. [Partner identity](b1_84_vaughan_partners.md) · [Sign test](b1_84_rough_debit.md) · [Finite forced-divisor measurements](b1_85_forced_divisors.md)

## Passing the extra modulus through the short-window estimate

Insert arbitrary real coefficients \(|\eta_c|\le1\) on the squarefree \(c\)'s. Vaughan's identity gives \(II(k)=\Lambda(k)-I_1(k)-I_2(k)\) on the partner range, where the two signed Type I contributions are those in B1_84. The small singleton term vanishes because \(k>\sqrt p>V\). If \(c\mid k\) and \(\Lambda(k)\ne0\), \(c\) must itself be a prime and \(k\) a power of that prime. There are \(O(C\log p)\) such integers counted with their eligible \(c\), and at most \(1+H/k=O(1)\) possible labels at each \(k\). Their total after the weight is \(O(C\log p)\).

In the Type I terms the floor modulus following the prime label is \(t=[c,d]\) or \(t=[c,ij]\), where \(d,i\le U\), \(j\le V\). Its exponent is at most \(.100-\epsilon\) on the full range and \(.130-\epsilon\) on the .40–.47 sector. For each \(t\) all participating \(c,d,i,j\) divide \(t\); the total absolute coefficient is divisor-bounded, up to logarithms, even with the arbitrary signs on \(c\). Freeze \(\log(k/d)\) at \(\log(p/q)-\log d\) in the short interval. The change per incidence is \(O(H/p)\), and an absolute upper count \(p^{o(1)}(H+p^{.6})\) follows by grouping at \(qt\) and summing ordinary floors. The resulting error is power-saving. The separated \(q\)-weights have logarithmically bounded variation on each of B1_84's two marking ranges.

On the full prescription with \(q\le p^{.4}\), summing individual unit floor discrepancies costs \(O(p^{.5-\epsilon+o(1)})\). For the other labels the largest product exponent is \(.50+.100-\epsilon\) or \(.47+.130-\epsilon\), respectively. The prime-label discrepancy in B1_81 therefore replaces each grouped short count by \(H/(qt)\) at total cost \(O(p^{1/2-\sigma})\) for some fixed \(\sigma>0\). All these bounds are uniform in the chosen signs. [All-start discrepancy and label crops](b1_81_prime_partner_sieve.md)

## The harmonic contribution when a divisor is forced

Define \(M_{h,j}(U)=\sum_{i\le U}\mu(i)(h,i)(\log i)^j/i\), with \((h,i)=\gcd(h,i)\). Dividing by \(H/(qc)\) before the outer \(g(q)\), the two Type I main terms for a squarefree \(c\) add up to
\[
 \log(p/q)M_{c,0}(U)-M_{c,1}(U)
 -\sum_{j\le V}\frac{\Lambda(j)(c,j)}j\,M_{c/(c,j),0}(U).
\]
The cofactor \(c/(c,j)\) matters when the von Mangoldt index shares a prime with \(c\). The identity follows from \((c,ij)=(c,j)(c/(c,j),i)\) for squarefree \(c\).

For \({\rm Re}\,s>1\) the Dirichlet series with coefficients \(\mu(i)(h,i)\) equals
\[
 \frac1{\zeta(s)}\prod_{\ell\mid h}
                  \frac{1-\ell^{1-s}}{1-\ell^{-s}}
 =\frac1{\zeta(s)}\sum_v\frac{K_h(v)}{v^s}.
\]
For squarefree \(h\), \(K_h\) is supported on integers composed of the primes dividing \(h\). Its value is \(\prod_{\ell\mid v}(1-\ell)\) on that support. In particular the second factor vanishes at 1 for \(h>1\). The following two uniform estimates follow from the local geometric series:
\[
 \sum_v\frac{|K_h(v)|}{v}=2^{\omega(h)},\qquad
 \sum_v\frac{|K_h(v)|}{v^{3/4}}\le h^2.
\]
For the last inequality the local factor is \(1+(\ell-1)/(\ell^{3/4}-1)\le\ell^2\) at every prime. The symbol \(\omega(h)\) counts distinct prime divisors.

Split the convolution with \(\mu\) at \(v=\sqrt U\). At \(v\le\sqrt U\), the zeroth Möbius harmonic sum to \(U/v\) is \(O_B(\log^{-B}p)\) for any fixed \(B\), and the first logarithmic moment is \(-1+O_B(\log^{-B}p)\). Expand \(\log i=\log v+\log(i/v)\) in the first moment. For \(h>1\) the constant \(-\sum_vK_h(v)/v\) is zero. At \(v>\sqrt U\), the absolute harmonic tail of \(K_h\) is at most \(h^2U^{-1/8}\); the truncated inner sums and the extra logarithm cost \(O(\log^2 p)\). Hence
\[
 |M_{h,0}(U)|,\quad |M_{h,1}(U)|\ (h>1\text{ for the first moment})
 \ \ll_B 2^{\omega(h)}\log^{-B}p+h^2U^{-1/8}\log^2p .
\]
The zeroth estimate holds also for \(h=1\). These Möbius estimates use the unconditional Mertens bound and partial summation as in B1_84. [Lee and Leong](https://arxiv.org/abs/2208.06141)

Since the von Mangoldt index is a prime power,
\[
 \sum_{j\le V}\frac{\Lambda(j)(c,j)}j
 \le \sum_{j\le V}\frac{\Lambda(j)}j+
       \sum_{\ell\mid c}(\ell-1)\sum_{e\ge1}\frac{\log\ell}{\ell^e}
 \ll \log^2p+\log c .
\]
Summing with the harmonic prefactor \(1/c\) costs at most \((1+\log C)^2\) on the \(2^{\omega(c)}\) term, by \(2^{\omega(c)}\le \tau(c)\). The summed tails cost \(O(C^2 U^{-1/8}\log^{O(1)}p)\), a fixed power saving even at the smaller choice \(U=\lfloor p^{.049}\rfloor\). Finally \(\sum_{q\in Q}|g(q)|/q=O(1/\log p)\). Choosing \(B\) large enough bounds every signed combination of the forced rows by the asserted error. Choosing the sign of each \(B_c(p)\) proves the absolute sum.

## Removing a growing set of small primes

Take \(z=(.002-\epsilon)\log p\). By the prime number theorem the primorial \(D=\prod_{\ell\le z}\ell\) is at most \(p^{.002-\epsilon/2}\) eventually. Use the preceding result with slack \(\epsilon/2\). The exact indicator of at least one of these primes dividing \(k\) is \(-\sum_{1<c\mid D,\ c\mid k}\mu(c)\). All its coefficients have absolute value 1. Consequently one can require \(P^-(k)>z\) throughout the raw Type II sum at loss \(O_{\epsilon,A}(N/\log^A p)\). The sixth-root-rough debits are unchanged by this restriction since every prime factor of their cofactors exceeds \(z\).

A remaining positive term thus needs at least two distinct small primes between \(z\) and \(U\), with product of all the small primes on that cofactor exceeding \(U\). At the finite test heights \(z<1\); the fixed rows at 2, 3 and 6 probe the signed statement before its asymptotic scale becomes numerically accessible. Even absolute agreement of every tested whole row allows cancellations between different factor patterns within that row. The next question is how far the lower cutoff can grow while retaining signed control at the same start. Removing primes up to a fixed power using only the primorial identity would exceed the available floor level. [Finite gate and overlap](b1_85_forced_divisors.md)

## A larger cutoff from truncated inclusion–exclusion

Let \(K=\lceil32\log\log p\rceil\) and \(y=p^{.001/K}\). Truncate inclusion–exclusion for the event that some prime \(\ell\le y\) divides \(k\), retaining subsets of size below \(K\). All products in the truncation are squarefree and at most \(p^{.001}\). Its signed contribution is \(O_A(N/\log^A p)\) by the absolute-row estimate. The pointwise error of the truncated indicator has absolute value at most \(\binom{\omega_y(k)}{K}\), where \(\omega_y(k)\) counts distinct prime factors up to \(y\). This follows from the alternating partial sum of the binomial coefficients, including when fewer than \(K\) primes divide \(k\).

The Vaughan divisor formula gives \(\lvert g(q)II(k)\rvert\ll\tau(k)\) since \(\lvert A_U(a)\rvert\le\tau(k)\) for \(a\mid k\), \(\sum_{b\mid k}\Lambda(b)=\log k\) and \(g(q)=O(1/\log p)\). Each physical \(n=qk\) has boundedly many admissible prime labels. Replacing \(\tau(k)\) and \(\omega_y(k)\) by \(\tau(n)\) and \(\omega_y(n)\) therefore bounds the aggregate error by a constant times
\[
 \sum_{\substack{d=\ell_1\cdots\ell_K\\\ell_1<\cdots<\ell_K\le y}}
   2^K \sum_{p/d<m\le(p+H)/d}\tau(m).
\]
Here \(\tau(dm)\le 2^K\tau(m)\), even with common prime factors. Every displayed \(d\le p^{.001}\). The length \(H/d\) exceeds \(((p+H)/d)^{.49}\) uniformly for large \(p\). Shiu's theorem with modulus one and multiplicative function \(\tau\) bounds the inner sum by \(O((H/d)\log p)\), with an absolute constant for this fixed exponent. The function satisfies \(\tau(\ell^a)=a+1\le2^a\), \(\tau(n)\ll_\eta n^\eta\) and \(\tau(\ell)=2\). [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161) · [Theorem statement and parameter ranges](https://www.pollack-math.net/brunmultiplicative4.pdf#page=1)

Set \(S_y=\sum_{\ell\le y}1/\ell\le 2\log\log p\) eventually. Summing reciprocals of the distinct \(K\)-prime products and using \(K!\ge(K/e)^K\) gives an error
\[
 \ll H\log p\,\frac{(2S_y)^K}{K!}
 \le H\log p\left(\frac{4e}{32}\right)^K
 \ll N/\log^{20}p.
\]
Indeed even \(2^{-K}\) suffices since \(32\log 2>22\). The truncated part admits arbitrary logarithmic saving. Thus the **net** Type II contribution from cofactors hit by any prime up to \(y\) has the stated bound. Since \(y\) eventually exceeds every fixed power of \(\log p\), the remaining positive contribution requires two distinct primes above a growing subpower cutoff on the same cofactor. The rough debits from B1_84 remain available. At the finite heights in the gate \(y<2\).

For a fixed exponent \(y=p^\beta\), this truncation allows at most a fixed number of distinct primes in a product below the known level. The displayed factorial estimate then gives no \(o(N)\) remainder. A new estimate must retain more of the actual signed coefficient or exploit the prime labels on those discarded products. The remaining short-window inequality and its onset are open.

## An obstruction to removing every small factor

For the full prescription \(U=\lfloor p^{.049}\rfloor\), the net contribution on \(P^-(k)\le U\) is **greater than \(1.42N\) on a relative-density-one set of prime starts**. To see this, keep actual products \(n=rqb\) of three distinct primes with
\[
 .05<\log_p r\le .15,\qquad .20<\log_p q\le .40.
\]
The complementary exponent is \(1-\log_p q-\log_p r+o(1)\ge .45+o(1)\); hence \(b>q>r\) and there is a unique such ordering. The label \(q\) belongs to the full range, both prime factors of \(k=rb\) exceed \(U\), and \(-g(q)II(k)=w(q)\log(n/q)/\log(p/q)\ge1+2\log_p q\). These physical sites are outside the sixth-root-rough population because \(r\le p^{.15}\). Their negative debit has typical lower limiting coefficient at least
\[
 \int_{.20}^{.40}\int_{.05}^{.15}
     \frac{1+2t}{ts(1-t-s)}\,ds\,dt
 \ \ge\frac{1.4}{.75}\log2\log3>1.4214.
\]
The usual long prime-product coefficient applies on typical square-root windows by B1_56's fixed-box proof, using the shortest prime variable here of exponent at most .15. Every factor has exponent bounded away from zero; the three prime ranges are disjoint in each admissible box. For the full semiprime weight the same proof gives \(F/N\) with the phase integral \(\int_{1/6}^{1/2}w(t)\,dt/[t(1-t)]\) on typical starts. This equals the all-start limit of \(I/N\) in B1_81. Thus \(V_2(H)/N=(F-I)/N+o(1)\) tends to zero on typical starts. Every \(U\)-rough cofactor has \(II(k)=\Lambda(k)-\log k\le0\). Subtracting the contribution of that entire population from \(V_2(H)\) gives the stated lower bound on the complementary signed sum. [Typical prime-product estimates](b1_56_rank_rows.md) · [Integer reference](b1_81_prime_partner_sieve.md) · [Finite box measurement](b1_85_rough_partner_box.py)

Consequently an \(o(N)\) removal all the way up to \(U\) fails already on the genuine arithmetic measure. The next fixed-exponent test must retain the compensating debit at the rough cofactors of the *same* start, including those whose physical site has a prime factor below the sixth-root threshold.
