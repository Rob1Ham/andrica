# A1_12. Counting the balanced prime products before taking absolute values

A repeated prime polynomial can have a large absolute integral at one grid label. Its coefficients count ordered pairs of primes in one narrow interval. For this example the short-minus-long comparison *at the actual start* admits a pointwise bound at prime-counting precision. The same argument works for a fixed number of explicitly rough prime factors. This distinguishes the obstruction in frequency space from the arithmetic question about the coefficients. [Absolute-integral obstruction](a1_11_single_label_square.md) · [Two-coordinate lattice sieve](b3_02_fermat_centers.md)

Let \(x\) tend to infinity, \(v\in[x,3x]\), \(h_0=v x^{-1/2}/(\log\log x)^2\), and \(h_1=v\exp(-\sqrt{\log x})\). Fix \(0<c<C<\infty\). Let \(f(n)=\sum_{qr=n}a_q b_r\) with both coordinates supported in \([c\sqrt{x},C\sqrt{x}]\). Assume \(|a_q|,|b_r|\le K\) with \(K\) fixed and every prime factor of each supported coordinate is at least \(z\). Put \(R=\min(z^{1/2},x^{1/16})\) and suppose \(R\to\infty\). Write \(A_f(v,h)=\sum_{v<n\le v+h}f(n)\). Uniformly in the coefficients and the start,
\[
 |A_f(v,h_0)-(h_0/h_1)A_f(v,h_1)|
 \ll_{c,C} K^2 h_0/(\log R)^2 .
\]
For \(z=x^{1/(\log\log x)^5}\) this is \(O_{c,C,K}(h_0(\log\log x)^{10}/\log^2x)=o(h_0/\log x)\). This is a paper bound on a particular family of coefficients. Järviniemi's general comparison has the considerably finer error \(h_0/S^\epsilon\). [Parameters and Proposition 2.1](https://arxiv.org/pdf/2212.10965#page=6)

## Proof at each start

Expand the absolute raw count into **ordered** pairs. Apply the two-coordinate Selberg upper square at radius \(R<z\). Roughness of each coordinate implies that its sieve weight equals one on every counted pair. Its area coefficient is \(O(1/\log^2R)\), uniformly in \(R\). For \(u\asymp x\) and \(h=h_0\), the unsieved area in any fixed dyadic crop \(Q<q\le U\le2Q\) is \(h\log(U/Q)\); dropping the \(r\)-support restriction enlarges the count. There are \(O_{c,C}(1)\) crops. The lattice remainder after summing the squared sieve coefficients is
\[
 \ll_{c,C} x^{o(1)}
 \{ x^{1/3} R^{4/3} + R^2(1+h/\sqrt{x}) \}
 \ll x^{5/12+o(1)}.
\]
Indeed the proof of the cropped count applies with \(p,Y,H\) replaced by \(u,u+h,h\); its endpoints only need be positive reals of comparable size. Its last two errors are \(h/(fQ)\) and \(hQ/(eu)\) before summing over coordinate moduli \(e,f\). Both are controlled uniformly for the indicated widths. The dyadic cells have bounded total logarithmic width. Since \(h_0\gg \sqrt x/(\log\log x)^2\), the remainder is \(o(h_0/\log^2 R)\). This proves the short raw bound. Partition the longer interval into pieces of length \(h_0\), padding the last piece to a full one when taking the positive majorant. There are at most \(1+h_1/h_0\) pieces and all their starts stay comparable to \(x\). Since \(h_1\ge h_0\) eventually, scaling the long bound by \(h_0/h_1\) proves the assertion. [Uniform cropped lattice count](b3_05_cubic_scales.md) · [Selberg-square constant and error sum](b3_02_fermat_centers.md)

For \(P^2\), take the two coordinate weights to be the indicators of the same fixed-relative prime interval. If a coordinate is itself a product of \(k\) genuine prime factors from prescribed boxes, the multiplicity of its ordered factorizations of that length is at most \(k!\), by unique factorization. The same bound works with arbitrary unit phases on the prime factors. Thus all products with a fixed number of such factors and two balanced groups are covered. A truncated Möbius sieve coefficient can be signed on integers with small prime factors and can have a larger magnitude. Applying this result to that coefficient requires a separate comparison with the actual rough indicator. Summing over a growing number of overlapping factorizations likewise requires a bound for their total contribution.

## Gates and next question

Removing roughness from the raw upper bound fails even for unit coefficients. For integer \(Q\), take ordered pairs in \((Q,21Q/20]\) and sum their raw count over integer starts from \((Q+1)^2-h\) to \(\lfloor21Q/20\rfloor^2-1\), with integer \(1\le h\ll Q\). Each product belongs to exactly \(h\) intervals. Dividing by the number of starts gives average count \(\gg h\). Taking \(x=Q^2\) and \(h=\lfloor Q/(\log\log x)^2\rfloor\) also gives \(h_0(v)\ge h\) and \(h_0(v)\asymp h\) at every sampled start for large \(Q\). This refutes a uniform raw saving over unrestricted integer starts. It does not contradict a signed difference estimate or assert that these starts are prime.

The exact finite gate used the nine designated records and six additional primes from 1,009 through 9,000,000,001. At each start \(p\), take \(L=\lfloor40\sqrt p/41\rfloor\), use the integer box \((L,21L/20]\), and take \(h=\max(1,\lfloor\sqrt p/j\rfloor)\) for \(j=1,4,16\). Compare widths \(h\) and \(8h\). The cutoff for the rough control is the exact test \(P^-(q)^{12}>p\); this differs from the asymptotic paper cutoff. For the finite diagnostic use \(|A_f(p,h)-A_f(p,8h)/8|\lfloor\log_2 p\rfloor/h\le1\). With zero tolerance, all 45 prime-box and all 45 rough-box comparisons passed. The unrestricted integer control failed twice out of 45. The respective maxima were \(99/1216,\ 35/144,\ 189/76\). The prime box had 41 empty short counts. Full ordered-pair enumeration independently checked 27 rows for each support. These tests concern the paired counts. [Exact verifier](a1_12_physical_square.py)

**Decision.** Remove this balanced, bounded, genuinely rough contribution directly at prime-counting precision. The next estimate must account for coefficients without that rough support, or for products whose factors do not admit a balanced grouping. Both are present in the general method. An isolated gap remains possible.

## The genuine ordered triple at the cube-root scale

The repeated prime block in the second Buchstab sum of A1_11 has all three variables about \(x^{1/3}\). If \(P\) denotes their common prime polynomial, its exact ordered coefficient is \((P(s)^3-P(3s))/3\). To bound its physical count, use one prime as \(q\) and the product of the remaining two as \(r\). The ordered multiplicity in that second coordinate is at most two. This pair is unbalanced, but the bounded-coefficient argument still applies. More generally let \(x^\beta\ll Q\ll\sqrt{x}\) for fixed \(\beta>0\), crop \(q\) to a fixed number of dyadic intervals about \(Q\), and take \(R=\min(z^{1/2},x^{1/16},x^{\beta/4})\). For \(h=h_0\), the two-coordinate error becomes
\[
 x^{o(1)}\{x^{1/3}R^{4/3}+R^2(1+h/Q+hQ/x)\}.
\]
Every term is \(o(h_0/\log^2 R)\), using \(R^2/Q\ll x^{-\beta/2}\). The longer interval again follows by partition. For an actual prime triple take \(z\) a fixed power smaller than \(x^{1/3}\). Its physical discrepancy is \(O(h_0/\log^2x)\), uniformly in the start. This treats a single fixed-relative trio of boxes at prime-counting precision.

The verifier independently compared the six permutations, the pure cubes, and the prescribed prime ordering. At the fifteen standard starts all 45 short windows in this narrow box were empty of eligible triples. To test where those coefficients really occur, it also took the prime immediately before each of 50 distinct marked products \(qr^2\) or \(qrt\) built from nearby primes between 500 and 2,000. All 150 resulting short windows contained an ordered triple. The paired count diagnostic passed all 150 and the largest normalized value was \(189/3380\). Across their short and long windows there were 450 eligible ordered tuples with repetitions across samples. These finite windows use the same exact widths and threshold specified above.
