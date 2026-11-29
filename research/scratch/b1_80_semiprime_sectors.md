# B1_80. Where the high full-window scores occur

All 664,579 prime starts through ten million satisfy \(R/N<3.05\). The largest certified upper endpoint is 3.025919262133 at 287347. Here \(H=1+\lfloor2\sqrt p\rfloor\), \(N=H/\log p\), and \(R=J_{.19}+T\) is the B1_75 score. The older threshold 2.826 selects 2,415 genuine windows. Each is paired with the nearest start satisfying \(R/N\le2.796\), choosing the smaller prime on a tie. These controls comprise 245 distinct starts. The detailed gate evaluates 2,669 distinct windows including the nine prescribed records and four peak/comparison starts. All means below give equal weight to each of the 2,415 pairs. Overlapping windows and reused controls make them descriptive comparisons. [Definitions and source census](b1_75_upper_scan.md)

## Same-start arithmetic

For each squarefree semiprime \(n=qc\in(p,p+H]\) with primes \(p^{1/6}<q<c\), set \(t=\log q/\log n\). Its whole score is \(1+2t\) when \(q>p^{.19}\), and \(t-t(1-t)^{42}+(1-t)t^{42}\) otherwise. Denote this function by \(w_q(t)\). The two dimensions of the gate are \(\log q/\log p\) and \(\log c/\log p\). Each band includes its right endpoint. The rightmost smaller-factor band extends past \(\sqrt p\) through \(\sqrt{p+H}\). The verifier retains the whole two-dimensional count and score matrix at every selected start.

Under the actual integer measure on each row, let \(C_q=\{k\in\mathbb Z:k>q,\ p<qk\le p+H\}\) and \(w_q^*=w_q(\log q/\log p)\). Four quantities separate the sources of variation.

- \(S=\sum_q\sum_{c\in C_q\text{ prime}}w_q(\log q/\log(qc))\) uses genuine prime partners.
- \(F=\sum_q w_q^*\#\{c\in C_q:c\text{ prime}\}\) freezes only the weight on the same prime partners.
- \(I=\sum_q w_q^*|C_q|/\log(p/q)\) retains all the actual integer endpoints.
- \(L=\sum_q w_q^* (p+H-\max(p,q^2))_+/(q\log(p/q))\) also replaces each floor by its length.

Thus \(F-I\) tests actual cofactor primality at fixed labels and endpoints. The reference \(1/\log(p/q)\) is a diagnostic, with no pointwise PNT assumption. The sum \(S-I\) also includes the change from the frozen to the site weight. No cofactor-primality information enters \(I\) or \(L\) beyond primality of the specified smaller label.

| Smaller prime exponent | Mean high minus control, whole semiprime score / N | Main partner exponent cell | Mean difference from that cell |
|---|---:|---|---:|
| \((1/6,.19]\) | −.00004422 | \((.81,\infty)\) | −.00004422 |
| \((.19,.25]\) | .00979101 | \((.75,.81]\) | .00987722 |
| \((.25,1/3]\) | .01636605 | \((2/3,.75]\) | .01671003 |
| \((1/3,.40]\) | .01920130 | \((.60,2/3]\) | .01920378 |
| \((.40,.47]\) | .02516037 | \((.53,.60]\) | .02494269 |
| \((.47,.48]\) | .00466165 | \((.52,.53]\) | .00464745 |
| \((.48,.494]\) | .00665489 | \((.506,.52]\) | .00640534 |
| \((.494,\infty)\) | .00099601 | \((0,.506]\) | .00107073 |

Mean high/control values are 2.86490291/2.78361033 for \(R/N\), 2.51571412/2.43292706 for \(S/N\), 2.30252385/2.30043958 for \(I/N\), and 2.30089692/2.30089671 for \(L/N\). Higher ranks contribute −.00149448 to the mean difference in \(R/N\). The high-start semiprime excess spans several prime-partner exponent bands. Replacing the balanced strip's score by its matched-control value leaves 2,039 of 2,415 above 2.826. Replacing every semiprime whose larger partner is in \((p^{.506},p^{.53}]\) leaves 1,878. Replacing the single largest band \((.40,.47]\) leaves 1,408. Replacing **all** semiprimes by the matched-control total leaves 66 above 2.826 and 694 above 2.796. Absolute removal of the whole balanced strip or the whole larger-partner band leaves 141 or 19 above 2.826, respectively.

Keeping the score weights frozen completely, mean \( (F-I)/N \) is .21328924 at high starts and .13258170 at matched starts. The moving-weight corrections are −.00009897 and −.00009422. The pure cofactor-primality excess is larger at the high member in **2,398 of 2,415** pairs. Subtracting \((F-I)/N\) from the observed \(R/N\) leaves just one high start above 2.826 (267679, with 2.83010464) and four above 2.796. Thus conditioning on actual integer partners explains most of the separation once the prime indicator itself is measured. The remaining four cases are a finite check on any proposed implication using this reference alone.

## The two controls for 637883

At 637883 the eight smaller-prime bands contain **14, 51, 49, 43, 34, 5, 7, 4** semiprimes. At the adjacent passing control 638159 they contain **15, 48, 45, 40, 31, 3, 6, 4**. Both windows have width 1598. At 359761 the counts are **12, 32, 31, 33, 29, 4, 5, 6** at width 1200. Comparisons in the table use each window's own normalizer.

| 637883 minus control | Total \(R/N\) | All semiprimes | Site and primality difference \((S-I)/N\) | Floor difference \((I-L)/N\) | Length-reference difference | Higher ranks |
|---|---:|---:|---:|---:|---:|---:|
| 638159 | .21524923 | .22748486 | .21371917 | .01369521 | .00007047 | −.01223563 |
| 359761 | .20571901 | .15524759 | .07685047 | −.00141080 | .07980792 | .05047142 |

The absolute score at 637883 remains 2.87031265 after removing its seven balanced-strip semiprimes. Removing all twelve semiprimes with larger partner in the .506–.53 band brings it to 2.78867096. At 287347 the whole score is 3.02591926, and removing that larger-partner band brings it to 2.77304372. These are subtractions from the observed contributions. The matched-control replacements above quantify what remains when a comparison still contains genuine semiprimes from the same sector.

## Complementary moments and joint divisibility

For the unmarked moment sum over every prime power \(p^{.506}<d=\ell^a\le p^{.53}\), count every site divisible by \(d\) and charge \(\log\ell\). Its centered discrepancy subtracts \(H\sum_d\log\ell/d\) and divides by \(H\). The coefficient differs from the normalized semiprime score attached to the same strip. In particular it includes composite partners and higher prime powers. [Definition of the discriminating moment](b1_78_label_repair.md)

| Start | Prime d, composite / prime partner incidences | Higher power d, composite / prime partner incidences | Total charge / H | Prime-partner charge / H | Centered discrepancy |
|---:|---|---|---:|---:|---:|
| 287347 | 42 / 11 | 2 / 1 | .32588356 | .06834505 | .02155485 |
| 637883 | 60 / 12 | 4 / 0 | .31710513 | .05212300 | .00751745 |
| 638159 | 59 / 9 | 2 / 0 | .29710169 | .03908598 | −.01248599 |
| 359761 | 47 / 8 | 4 / 0 | .31128211 | .04417908 | .01746910 |

Mean centered discrepancies are .00252895 at high starts and −.00316431 at matched controls. At 359761 the signed discrepancy is larger than at 637883 despite its lower semiprime score. For the balanced smaller-prime labels the exact counts with additional divisor \(d=2,3,5,7\) are \((25,17,7,8)\) versus \((20,13,5,7)\) at 637883 and 638159. Their identical reciprocal reference vector is approximately \((22.78492,15.18994,9.11397,6.50998)\). Summing all \(2\le d\le p^{.105}\) gives 56 versus 44 with reference 49.36732. Using the larger prime labels in \((p^{.506},p^{.520}]\) and all \(2\le d\le p^{.078}\) gives **21 versus 21**, with the same reference 20.84722. The elementary smaller-side range \(2\le d\le p^{.006}\) is empty throughout this census. A comparison over a fixed or growing list counts each \((q,d)\) incidence, including multiple labels of one site.

## Joint higher-rank and cofactor-primality residual

Set \(M=R-S+F-I\). The finite predicate \(M/N\le .6067\) retains the actual higher-rank contribution \(R-S\) together with the frozen genuine-primality excess. A prospective estimate on the scale \(R/N\le3.05\) using the limiting length reference near 2.44325 must address this combined residual. It exceeds .6067 at 443 of the 2,669 selected starts. The largest selected crossing height is 2,825,503. The maximum residual is .88424053 at 3041.

| Group | Starts | Above .6000 | Above .6067 | Above .7000 | Above .8000 |
|---|---:|---:|---:|---:|---:|
| All selected, deduplicated | 2,669 | 498 | 443 | 83 | 2 |
| High starts | 2,415 | 486 | 432 | 81 | 2 |
| Distinct matched controls | 245 | 11 | 10 | 1 | 0 |
| Matched controls with repetition | 2,415 | 37 | 32 | 1 | 0 |
| Nine records | 9 | 1 | 1 | 1 | 0 |

The four named values are .70914740 at 287347, .71562275 at 637883, .51412402 at 638159 and .58833638 at 359761. The sole record crossing is 1327 at .74477114. The largest value among matched controls is .70491142 at 18803. All comparisons clear the directed tolerance below. The 3.05 gate covers the exhaustive census, while this sharper gate covers the selected 2,669 windows and tests an eventual estimate at finite heights.

## Verification and scope

Run `python3 -B research/scratch/b1_80_semiprime_sectors.py`. A C++17 compiler regenerates the B1_75 census in a temporary directory. The Python pass uses integer powers for all membership tests and exact prime sieving and divisibility for all counts. At all nine records and four named controls it independently factors every original site and reproduces the two-dimensional counts, every prime-power category and all nine grouped joint counts. At each such semiprime the original signed divisor formula also agrees with the site-score enclosure. The optional `--rows PATH` exports all selected starts' cell counts and scores and individual label observations for the 13 independently checked starts. [Verifier](b1_80_semiprime_sectors.py)

For signed numerical comparisons, B1_75 supplies outward score endpoints on the \(10^{-12}\) grid. The additional verifier uses B1_31's certified lower logs within \(10^{-20}\), integer arithmetic, and a \(10^{-12}\) weight grid. Both ratios defining the log proportions are within two weight-grid units of the real value. The marked polynomial's derivative has magnitude at most five, since \(42x(1-x)^{41}\le1\) on the unit interval. One site weight therefore costs at most eleven grid units. Here \(p\ge7,\ p+H<p^2\) and \(\log(p/q)>.8\), so each site has fewer than twelve eligible distinct labels and each integer-site density costs at most sixteen grid units per incidence. The total clipped continuum length is bounded by the integer incidence count plus one per eligible label, and that label count is at most \(H\). Thus each full normalized sum, including up to eight bin roundings, costs less than 4,000 grid units. Compound threshold comparisons use 50,000 grid units (\(5\cdot10^{-8}\)) and abort on ambiguity. All reported gate decisions clear this margin. The ordinary full-window census checks a finite range. A pointwise upper bound beyond it still requires control of prime-partner supply across the wider sectors, or an independent upper bound on their combined contribution.
