# B1_49 finite lag gate

For each prime start, the gate uses the B1_47 proper cofactor rows up to
$J=\lfloor p/\lfloor p^{.59}\rfloor\rfloor$ with no prime factor at most
$p^{.05}$. The selected ordered pairs have coprime indices $j,k$, at
least one composite index, and $jk>|I|$ for the left cell $I$. The
comparison class consists of all remaining coprime pairs on those same sites.

The two physical cells contribute all four terms of the signed product,
including both mixed terms and the reciprocal reference product. The uniform
reference at a site is $1/j$. When the cutoff excludes 2, the gate also
uses $2/j$ on odd sites and zero on even sites. It computes the zero mode
and the first real harmonic centered at the midpoint of the attainable lags.
Its period is the smallest power of two covering the number of consecutive
attainable lags. All scores are divided by the number of ordered physical
site pairs. The verifier encloses each normalized score to width below
$10^{-12}$. It compares the site-pair result to independent coprime
cofactor sums and splits the signed score below, at and above the central lag.
[Run the verifier](b1_49_lag_modes.py)

The 12 starts are the nine required records and $10{,}000{,}019$,
$1{,}300{,}000{,}003$, $9{,}000{,}000{,}001$. All 12 use the equal
halves of the actual intervening prime-free sites, discarding an odd middle
site. Ordinary samples use the first pair of consecutive nonempty eighths
when their area is at most 250,000. This includes every record. At the three
larger starts the control uses adjacent 32-site cells at the center of the
full window. A singleton lag support has no nonconstant sampled harmonic.

| Crop pairs | Genuine selected label pairs | Passed their own lag residue | Passed one frozen residue | At the exact frozen lag |
|---|---:|---:|---:|---:|
| 9 eighth pairs | 10,781 | 10,781 | 437 | 55 |
| 12 gap-half pairs | 1,235 | 1,235 | 80 | 28 |
| 3 central controls | 42 | 42 | 3 | 3 |

Writing the prime partners as $q,r$, the site difference is
$h=kr-jq$. Thus $q\equiv-hj^{-1}\pmod k$ holds for every selected
pair at its own lag. The frozen residue uses the difference of the two left
endpoints for all pairs. Its raw counts quantify the effect of replacing the
varying lag. A bound for one residue cannot simply be inserted after summing
all lags. A restriction on the observed primes alone also requires separate
comparisons for the other three terms of the signed product.

At $9{,}000{,}000{,}001$, the 20-site gap halves gave selected zero-mode
mass $2.50660021$. The first cosine score was $1.60171181$ under the
uniform reference and $1.57535469$ under the odd-site reference. The
corresponding complement had zero-mode mass $-0.78393947$. In the central
32-site cells, selected mass $1.21306825$ accompanied first cosine scores
$0.34693739$ and $0.37988251$. These actual cells contain six terminal primes and fail the proposed
inference from absolute first cosine score at most $0.8$ to zero-mode score
at most $0.8$.

An abstract control assigns total mass one to each of four successive attainable
lags of adjacent two- and three-site cells. Every nonconstant frequency of the
period-four Fourier transform vanishes and the total mass is four. This checks
an inference from Fourier data on that cycle. The model imposes no prime
identities. On a longer padded cycle with a known zero outside physical support,
Fourier inversion can recover the total from *all* the other coefficients
together. A saving for the signed mass at a hypothetical failed start remains
open.
