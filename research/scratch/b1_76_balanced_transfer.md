# B1_76. A prime-free weighted model supported by balanced semiprimes

On a relative-density-one set of genuine prime starts, a bounded change of the site weights in the Andrica window can transfer all the prime mass to semiprimes whose smaller factor has exponent in \((.480,.494]\). It preserves the marked observations of B1_64–73 and satisfies both the B1_55 upper bound for rough prime-factor incidences and the B3_02 upper bound for balanced rough factor pairs on every fixed exponent interval of their respective ranges. Its complementary upper trial \(J_{.19}+T\le2.826N\) fails. An elementary unmarked divisor count distinguishes this model from unit counting measure by \((1+o(1))N\). These statements concern weights chosen separately for each window. [Prime detection and upper trial](b1_63_marked_composites.md) · [Previous triple-transfer test](b1_74_unmarked_triples.md)

## Supply and scalar consequences

Put \(a=.480,\ b=.494,\ I=(p,p+H],\ H=1+\lfloor2\sqrt p\rfloor,\ N=H/\log p\). Let \(P\) count prime sites, and let \(E\) count \(q l\in I\) with \(p^a<q\le p^b\) and \(q,l\) prime. The larger factor has exponent between \(.506\) and \(.520+o(1)\); each site occurs once and is squarefree. The typical short-window estimates give
\[
 P/N\longrightarrow1,\qquad
 E/N\longrightarrow C=\int_a^b\frac{dt}{t(1-t)}
   =\log\frac{b(1-a)}{a(1-b)}=0.05604155557\ldots .
\]
The smallest prime scale is at most \(p^{.494}\), strictly below the window width. For fixed tolerance the exceptions have size \(O_{A,\epsilon}(X/\log^A X)\) among integer starts in \([X,2X]\). This gives relative density one among prime starts. Set each prime site's weight to zero, each recipient's weight to \(1+P/E\), and every other weight to one. The recipient weight tends to \(18.843902\ldots\) and is eventually below 20 on the typical starts used here. [Weighted short-window simplex proof](b1_56_rank_rows.md) · [Typical prime count](b1_45_exceptional_rows.md)

The total and the squarefree sixth-root-rough mass remain exactly unchanged. Both changed types have no proper divisor in \([2,p^{.480}]\). All marked statistics requiring a prime in \((p^{1/6},p^{.19}]\), all pairs with both factors in \((p^{.19},p^{.271}]\), and all B1_71 complementary or B1_73 switched measurements agree site by site even with individual label masks or moving crops. The full single-mark triple credit \(T\), marked sum, \(L_{.19}\), and positive marked semiprime sum agree exactly. The B1_74 rough-triple cap, its two unmarked factor counts near .29 and .31, and its raw prime-power marginal through \(p^{.46}\) all survive. Agreement of the unrestricted total applies to the whole window.

On a recipient \(D_{42}=0,\ Z=2\log q/\log(ql)\), and \(J_{.19}=1+Z\). On a prime \(Z=J_{.19}=0\). Thus \(Z/N\) rises by
\[
 \frac{2}{C}\int_a^b\frac{dt}{1-t}+o(1)
 =0.97399659979\ldots+o(1).
\]
Both \(J_{.19}/N\) and \((J_{.19}+T)/N\) rise by \(1.97399659979\ldots+o(1)\). The genuine lower coefficients \(2.766409\) for \(J_{.19}\) and \(0.0329277\) for \(T\) put the latter weighted sum above \(4.7733N\) eventually. With weighted \(P=0\), the lower trial \(P+Z>0.255N\) still holds since even the initial \(Z/N\) has lower coefficient \(2\log(5/3)-17/108>0.864\). The terminal approximation deficit \(P-\sum W_{42}\) is unchanged: a removed prime contributes one to both terms and an even-rank composite contributes zero to both. The B1_30 middle-semiprime weight is identically one throughout this band, so the earlier \(P+W_m\) statistic is also exactly unchanged. [Parity of the minorant](b1_59_missing_factor.md) · [Scalar coefficient bounds](b1_62_quarter_divisors.md) · [Earlier Richert lower bound](b1_30_factorable_richert.md)

## Two different uniform upper bounds

**Single prime on a squarefree rough site.** For \(t<1/2\) B1_55 gives the upper density \(2/[tL(t)]\), with \(L(t)=1-2t\) on the changed band. The genuine typical incidence density is \(6\omega(6(1-t))/t\le3.42/t\) there. The extra density is \(1/[C t(1-t)]\) on \((a,b]\), zero elsewhere. The larger partner does not enter this smaller-prime test. Throughout the band
\[
 3.42+\frac1{C(1-t)}
 \le3.42+\frac1{C(1-b)}<38.69<50\le\frac2{1-2t}.
\]
Integrate over a fixed exponent interval or against a fixed nonnegative continuous test. Away from the band the original incidence counts agree pointwise. Together with the unchanged total rough mass this preserves the B1_55 lower bounds derived by subtracting nonnegative single-prime debits. The finite-slab statement concerns the upper envelope; the genuine incidence density on the changed band is different. [Marked cofactor sieve](b1_55_signed_balance.md)

**Two arbitrary rough coordinates.** In B3_02 the smaller coordinate ranges through \(t\in[.475,.5]\) and both coordinates have least prime factor above \(p^\delta,\ \delta=117/800\). The Selberg upper coefficient is 128 per unit exponent width, including when a coordinate is composite. The same proof restricts to any fixed subinterval, replacing its integrated area by the corresponding width. For the true typical baseline define \(b_\delta(s)=\omega(s/\delta)/\delta\). Its incidence density on the balanced band, including all composite coordinates, is
\[
                     b_\delta(t)b_\delta(1-t).
\]
To see this, expand each coordinate as a product of \(k=1,2,3\) primes, since even the larger exponent is at most \(.525+o(1)<4\delta\). In the logarithmic simplex the ordered-coordinate densities for fixed ranks multiply after fixing the first coordinate exponent \(t\). Divide by each side's internal factorial, and sum ranks on that side to obtain \(b_\delta\) by the Buchstab recurrence. This counts each eligible factorization of a site with its actual multiplicity. Repeated prime factors, within or across coordinates, cost \(o(N)\): if a repeated prime \(r>p^\delta\) occurs with a third prime factor counting multiplicity, then \(r\le p^{(1-\delta)/2+o(1)}\). Summing \(H/r^2+1\) suffices, and the remaining prime squares number \(O(1)\) per window. Relaxing the order at \(\sqrt{p+H}\) only changes an endpoint strip of vanishing simplex measure.

The typical-window comparison here allows up to six factors. In the B1_56 proof take one shortest prime polynomial and put the remaining at most five factors into the complementary polynomial; its coefficients are bounded by a fixed divisor function. Each term meeting the window has a shortest scale at most \(p^{1/2+o(1)}\) (only at rank two can it be as large as \(\sqrt p\)). The squared-mean estimate tolerates lengths up to the physical width times a fixed logarithmic power. There are only \(O((\log p)^6)\) fixed-ratio boxes. The same choice of arbitrarily large logarithmic saving on the short prime polynomial, and the same long comparison and boundary-strip argument, prove the typical coefficient for each fixed interval and tolerance. [Square-root-window comparison](b1_56_rank_rows.md) · [Matomäki et al., Lemmas 3.2–3.3](https://doi.org/10.1007/s00222-026-01408-6)

Here \(t/\delta\) and \((1-t)/\delta\) exceed two, so \(\omega\le.57\) bounds the genuine density by \((.57/\delta)^2\). A recipient has exactly one proper factor pair in the ordered balanced range; a prime donor has none. Even after adding the entire prime mass, the density anywhere in this range is at most
\[
          (.57/\delta)^2+\frac1{C a(1-a)}<86.69<128 .
\]
Outside \((a,b]\) the added density vanishes. Thus both the B3_02 bound \(3.2N\) on the whole balanced range and the \(128|B|N\) upper bound on each fixed subinterval \(B\) hold on these typical starts. For example, over the whole range the coefficient is at most \(1+.025(.57/\delta)^2<1.38\). The model also retains the earlier B1_18 count on \(t>.499\) pointwise. For the B3_02 escaped-site lower bounds the rough count is unchanged, and subtracting the same upper allowance for balanced incidences gives the original lower bounds. Fixed tolerances and a fixed finite collection of slab tests can always use the same exceptional set. [Rough-coordinate Selberg calculation](b3_02_fermat_centers.md) · [Narrow balanced-semiprime bound](b1_18_balanced_semiprimes.md)

The \(86.69\) bound also lies below the B1_77 refined coefficient \(6050/49\). This compatibility depends on the band width. Transferring the same mass to \((.485,.494]\) would give an integrated pair coefficient greater than \(1+.009(.55/\delta)^2>1.127\), exceeding \(.009(6050/49)<1.112\). Here \(\omega(u)\ge.55\) throughout the needed range. On \([2.5,3]\) this follows from concavity of \(1+\log(u-1)-.55u\) and its two endpoint values. On \([3,3.5]\), \(u(\omega(u)-.55)\) starts above .043 and loses at most .025 since \(\omega\ge.5\) on \([2,2.5]\). The delay equation propagates the lower bound beyond 3.5. [B1_77 coefficient checks](b1_77_balanced_pair_bound.py)

## An available observation that excludes the model

Take **all** sites divisible by a prime \(q\in(p^{.480},p^{.494}]\), counting one incidence per divisor. For unit measure their count differs from \(H\sum_q1/q\) by \(O(p^{.494})=o(N)\) at every start, by the elementary floor error. The weighted count increases by exactly \(P=(1+o(1))N\). Even the raw Mangoldt marginal through \(p^{.494}\) increases by at least \((.480+o(1))H\), whereas its genuine error is \(O(p^{.494}\log p)=o(N)\). Through \(p^{.46}\) its change is zero. With the larger cutoff \(p^{.53}\), both prime factors are captured and the change is \((1+o(1))H\); the B1_41 separated prime-divisor theorem is available at this latter cutoff. [Pointwise Mangoldt-discrepancy theorem](b1_41_prime_divisor_cutoff.md)

The model therefore refutes deduction of the complementary upper trial from the specified marked data and macroscopic upper bounds, even on nonnegative measures with \(P=0\). It does not meet the available unmarked arithmetic floor tests. The true prime sites are present, and the typical-start supply argument gives no information about the semiprime supply at an isolated prime-deficient start.

## Finite gate with at most 19 extra units per recipient

At each of the 141 B1_64 starts the test transfers \(\min(P,19E)\) units in the full window, then repeats the calculation on the interior ending immediately before the next prime. It checks \(J\le2.796N,\ J+T\le2.826N,\ P+Z>.255N\) using the actual tested length over \(\log p\). Every normalized score interval has width below \(10^{-14}\). Factorization and direct floor enumeration independently give the same raw incidences. [Finite verifier with individual results via --details](b1_76_balanced_transfer.py)

| Outcome | 141 full windows | 141 shorter interiors |
|---|---:|---:|
| Recipient sites / transferred units | 1,489 / 25,512 | 16 / 0 |
| Active transfers / active transfers exhausting prime mass | 125 / 61 | 0 / 0 |
| Genuine / weighted failures of the \(J\) upper trial | 0 / 125 | 47 / 47 |
| Genuine / weighted failures of the \(J+T\) upper trial | 0 / 125 | 46 / 46 |
| Weighted passes of \(P+Z>.255N\) | 141 | 86 |
| Weighted violations of the exact raw floor bound \(\lvert R-H\sum_q1/q\rvert\le\#\{q\}\) | 125 | 0 |

In record order \(7,23,113,1327,31397,370261,492113,1357201,2010733\), the transferred units were \(0,0,0,0,30,87,98,114,133\). The first three positive entries exhausted the prime mass at \(31{,}397,\ 370{,}261,\ 492{,}113\). At \(p=9{,}000{,}000{,}001\) all 8,287 units moved onto 487 semiprimes. The normalized \(J\) went from \(2.7088245754\) to \(4.6844524357\), \(J+T\) from \(2.7381312677\) to \(4.7137591279\), and \(P+Z\) from \(1.9148588841\) to \(1.8883247616\). The 2,025 individual prime labels gave 5,452 raw incidences before the transfer and 13,739 afterwards.
