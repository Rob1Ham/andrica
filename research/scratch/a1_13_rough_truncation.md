# A1_13. Divisor multiplicity in rough short-interval products

At a genuine start \(u\asymp x\), put \(L=\log\log x\), \(z_1=\exp(\log x/L^5)\), and \(z_2=\exp(\log x/L^3)\). Set \(\xi(n)=1_{P^-(n)\ge z_1}\), including \(\xi(1)=1\). Let \(\xi_{\rm trunc}(n)=\sum_{d\mid n,\,d<z_2,\,P^+(d)<z_1}\mu(d)\), including \(d=1\). In Järviniemi's notation at the square-root scale, \(\xi_0(n)=\xi(n)\) for \(n<x^{1/4}\), and \(\xi_0(n)=\xi_{\rm trunc}(n)\) for \(n\ge x^{1/4}\). [Järviniemi, parameters and equation (4.2)](https://arxiv.org/pdf/2212.10965#page=12)

Two estimates on paper allow the physical comparison from A1_12 to include truncated weights and composite coordinates with fixed divisor multiplicity.

* For a fixed \(\delta>0\), \(x^\delta\le h\ll x\), sum over any subset of ordered pairs \(u<qr\le u+h\). Suppose that after grouping contributions at each pair, the absolute sums of the original and replacement weights are each bounded by \((\log x)^k\tau(q)^k\tau(r)^k\), with \(k\) fixed. Replacing each \(\xi_0\) by \(\xi\) costs \(O_{\delta,k,A}(h/\log^A x)\) for every fixed \(A\), provided each replaced factor is evaluated on a divisor of \(q\) or \(r\). There is no restriction on their relative sizes.
* Now suppose the remaining coefficients are supported on two genuinely rough coordinates and their absolute weight per pair is bounded by \(\tau(q)^k\tau(r)^k\). Fix \(0<\beta<1/2\), and let the smaller coordinate lie between \(c x^\beta\) and \(C\sqrt{x}\), for fixed positive \(c,C\). Allow any collection of \(O((\log x)^D)\) intervals of factor sizes, with **total logarithmic width** \(\sum_i\log(U_i/Q_i)\ll(\log\log x)^D\), for fixed \(D\). At the short comparison length \(h_0=u x^{-1/2}/L^2\), or any larger \(h\ll x\), the whole contribution is \(O_{\epsilon,\beta,D,k}(h/(\log x)^{2-\epsilon})\) for every \(\epsilon>0\), with the fixed scale constants understood. In particular the short-minus-rescaled-long count has this bound with \(h=h_0\). This covers polynomially unbalanced products, including the ordered triple in A1_12.

These statements apply to all allowed pairs together under the specified per-pair majorant. A fixed-length ordered divisor factorization has at most a fixed power of the divisor count as multiplicity. A further \(j\) explicit factors of \(\log x\) multiply the second estimate by \((\log x)^j\). They must be normalized or accounted for when comparing against \(h/\log x\). The first estimate absorbs any fixed log powers. [Bounded-weight case](a1_12_physical_square.md)

## Charge each pair to its actual product

Put \(n=qr\) and \(s(n)=\prod_{p\mid n,\,p<z_1}p\), using distinct primes. If \(s(n)<z_2\), the truncated sum on every divisor of \(n\) includes every divisor made from its small primes and equals the true rough indicator. A change therefore forces \(s(n)\ge z_2\). Each of these primes is \(<z_1\), so there are at least \(\log z_2/\log z_1=L^2\) distinct ones. Consequently \(1_{\rm change}\le 2^{-L^2}\tau(n)\). Both coordinates divide \(n\) and the number of ordered pairs with product \(n\) is \(\tau(n)\). Thus the absolute replacement error is bounded by
\[
 2^{1-L^2}(\log x)^k\sum_{u<n\le u+h}\tau(n)^{2k+2}.
\]
The kernel-checked short-interval divisor moment bounds this by \(h\exp(-(\log 2)L^2+O_{\delta,k}(L))\). To apply it, choose the small-divisor cutoff \(\lfloor h\rfloor\) and take a fixed power large enough that \(\lfloor h\rfloor^B\) covers the support. This proves the first statement. Järviniemi already bounds the analogous replacement at the paper's two comparison lengths in Lemma 4.5. The divisor-count argument here also works for arbitrary starts and the fixed-power lower width above. [Published replacement lemma](https://arxiv.org/pdf/2212.10965#page=16) · [Interval moment theorem](../../Andrica/ShortIntervalDivisorMoment.lean)

## The moments after sifting

For every fixed integer \(j\) and \(x^\delta\le h\ll x\),
\[
 \sum_{\substack{u<n\le u+h\\P^-(n)\ge z_1}}\tau(n)^j
 \ll_{\delta,j} h L^{O_{\delta,j}(1)} .
\]
Use the same small-divisor witness \(d\mid n,\ d\le\lfloor h\rfloor\) as in A1_08. This divisor is automatically \(z_1\)-rough. The witness bound is \(\tau(n)^j\le 2^{(B-1)j}\tau(d)^{(2B-1)j}\), with \(B\) fixed in terms of \(\delta\). Apply the verified interval transfer and the bound \(\tau(d)^K\le\tau_{2^K}(d)\) for the fixed exponent \(K=j(2B-1)\). In the resulting reciprocal sum over rough \(d\ll x\), each coordinate of every ordered factorization is rough. Dropping the product restriction bounds that reciprocal sum by
\[
 \left(\prod_{z_1\le p\ll x}(1-1/p)^{-1}\right)^{2^K}
 \ll_{\delta,j} L^{5\cdot 2^K}
\]
by Mertens' product theorem. This derivation only needs the weaker rough moment displayed above. Järviniemi's Lemma 2.3 gives a further factor \(1/\log x\) up to a different fixed power of \(L\), and is an alternative paper input. [Verified witness and transfer](../../Andrica/ShortIntervalDivisorMoment.lean) · [Järviniemi, Lemma 2.3](https://arxiv.org/pdf/2212.10965#page=8)

For \(h=h_0\), the crop-uniform two-coordinate Selberg square at radius \(R=z_1^{1/2}=x^{o(1)}\) gives
\[
  \#E \ll h L^{D+10}/\log^2x
\]
for the allowed rough pairs. To check its error, split at dyadic endpoints after merging overlaps. There are \(O((\log x)^D+\log x)\) pieces. On each the error is at most \(x^{o(1)}(x^{1/3}+1+h/x^\beta+h/\sqrt{x})\), a fixed power below \(x^{1/2}\). Closed lower endpoints can instead be included by moving each crop below its first integer by at most one, adding \(O((\log x)^{D+1}x^{-\beta})\) to total log-width. The main terms add in proportion to their total log-width. For a longer interval partition into blocks of size \(h_0\) and pad the last. [Cropped lattice count and square](b3_05_cubic_scales.md)

On the rough edge set \(E\), put \(w(q,r)=\tau(q)^k\tau(r)^k\). For each fixed integer \(m>1\),
\[
 \sum_E w^m \le \sum_{\substack{u<n\le u+h\\P^-(n)\ge z_1}}\tau(n)^{2km+1}
       \ll hL^{O_{\delta,k,m}(1)} .
\]
Hölder gives \(\sum_Ew\le(\#E)^{1-1/m}(\sum_Ew^m)^{1/m}\). This yields \(hL^{O(1)}/(\log x)^{2-2/m}\); choose \(2/m<\epsilon\). The product argument removes the potential high degree of one coordinate from the estimate. With total log-width of order \((\log x)^\lambda\), the factor \((\log x)^{\lambda(1-1/m)}\) must be kept.

## Gates

The naive identity \(\xi_0=\xi\) fails at \(n=30,z_1=7,z_2=8\), where the truncated sum is \(-1\) and the true indicator is zero. The radical is 30, as the exceptional-set mechanism requires. For the rough-edge estimate, the unrestricted integer-box control in A1_12 has mean raw incidence of order \(h\), so some hypothesis that suppresses those unrestricted coefficients is necessary.

The finite verifier uses fifteen prime starts, including the nine designated records, and five pairs of small cutoffs chosen to produce actual mismatches. Out of 25,230 coordinate evaluations, 1,956 met the radical cutoff and 1,300 actually changed. Among 225 edge configurations and 228,485 ordered incidences, 62 configurations had nonzero absolute replacement error. Exact fourth powers verified the Hölder bound with zero tolerance in every configuration, and complete independent pair enumeration verified 195 of them. The small cutoffs test the majorant directly; they do not estimate the onset of the asymptotic bound. [Exact verifier](a1_13_rough_truncation.py)

In a separate exact test at the cube-root scale for the smaller coordinate, all 210 configurations satisfied the product-site bounds for the replacement and the third moment. The tests covered 71,805 distinct sites counted per window, 1,840 of which had positive replacement error. There were 132 configurations with nonempty rough support. For the balanced tests, 114 of 2,095 two-factor convolutions actually changed and 78 configurations had nonempty weighted rough pairs. These counts include the five different cutoff choices. The script also checks the radical divisor expansion independently for 20 combinations of interval size and cutoff.

A genuine obstruction explains why total width matters. Take the actual marked semiprimes with \(p^{1/6}<q\le p^{0.399}\) and both factors prime. Each coordinate is rough, the marked weight is at most one, and a single interval of smaller factors suffices. Its logarithmic width is \( (0.399-1/6)\log p\). At ordinary prime starts B1_30 gives \(W/N>0.52633-o(1)\) on a relative-density-one set, \(N=H/\log p\), \(H=1+\lfloor2\sqrt p\rfloor\). This meets the remaining hypotheses and violates the raw bound with, for example, \(\epsilon=1/2\) if the width restriction is discarded. It does not test a signed comparison conditional on prime deficiency. [Arithmetic lower bound on ordinary starts](b1_30_factorable_richert.md)

**Decision.** Remove the narrow-range rough products, including bounded-multiplicity unbalanced ones, directly at prime-counting precision. Retain the full cost of explicit logarithms where they occur. The next question is whether the complementary coefficients across a *positive-width interval of prime exponents* cancel at the same prime-deficient start. That region has total log-width of order \(\log x\), enough to consume the second power of the sieve logarithm. The proof above does not cover that region at \(o(h/\log x)\).
