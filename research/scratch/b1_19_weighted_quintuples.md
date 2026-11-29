# B1_19. Price the whole five-factor class and retain the credit on triples and quartets

In the [sixth-root rough decomposition](b1_17_switching.md), the uniform cost of the five-factor range can be lowered from 0.172698453844 to **0.1201135645878**, in units of $H/\log p$. The same arithmetic also covers a positive fraction of actual three- and four-factor counts. These are unconditional paper deductions. The uniform bound for the remaining real-prime sequence is open. [Rational quadrature and segmented window verification](b1_19_weighted_quintuples.py)

## One weighted count for all three classes

Put $Y=p+H$, $z=Y^{1/6}$ and $T=43/100$. On each unordered pair of distinct prime factors $q,r>z$ of a squarefree $m\in(p,Y]$ put
$$W_m(qr)=\frac{(T-\log_m(qr))_+}{10T-4}.$$
For a five-factor integer the ten pair exponents sum to four. Their weights therefore sum to at least one. Dropping the positive-part restriction in their sum proves this directly. For three factors at most one pair can have sum below $T$: two such pairs would have combined exponent greater than one. For four factors at most three pairs qualify, since complementary pair sums add to one. Each weight is at most $29/90$ by roughness. The covered fraction of each triple or quartet consequently lies between zero and one.

Use $W_m\le W_Y$ inside the upper bound. Freeze exponents at $Y$ and sum over $u=\log_Yq\le v=\log_Yr$, $u,v>1/6$, $u+v<T$. After fixing the pair, upper-sieve its cofactor with the upper linear sieve as in B1_17. The level $Y^{1/2-\sup(u+v)-\epsilon}$ on small fixed boxes absorbs the summed floor errors. Its square root lies below $z$, and $1/2-T=0.07$ gives uniform slack to take first a large height and then fine boxes. Use the supremum of the positive Lipschitz weight on each box and prime partial summation. This bounds the **total** weighted incidences, including those on squarefree triples and quartets, by $(Q+o(1))H/\log p$, where
$$Q\le\frac{2}{10T-4}\iint_{1/6\le u\le v,\ u+v\le T}
\frac{T-u-v}{uv(1/2-u-v)}\,du\,dv\le 0.1201135645878.$$
The last number comes from outward-rounded upper rectangles on the $1/60000$ mesh. Omitting squarefree restrictions in the upper sieve only increases counts. Non-squarefree rough quintuples cost $O(p^{1/3})$ by the square-divisor split in B1_17. Count all non-squarefree triples and quartets at full weight in the residual.

Let $K$ be the unpriced composite count from B1_17. Define $K_*(p)$ by subtracting from $K$ the sum of $\lfloor100W_m(qr)\rfloor/100$ over the pairs just described in its squarefree triples and quartets. The cent-rounding is downward, so every credit is covered by the same upper estimate. The semiprime ranges do not change. The prime count has the unconditional paper lower bound
$$\#\{\text{primes in }(p,Y]\}\ \ge (B-o(1))H/\log p-K_*(p),$$
$$B=4\log2-0.1201135645878-4\log(34/33)-0.128=2.4050633050532566\ldots.$$
The two semiprime costs are for disjoint ranges, with the balanced range from [B1_18](b1_18_balanced_semiprimes.md). A uniform $K_*(p)\log p/H\le B-\delta$ for some fixed $\delta>0$ is now sufficient. This would prove a positive-density lower bound in each sufficiently large window. It is stronger than mere existence.

## Reference and two attempts at the remaining estimate

The gap between $B$ and the long-reference coefficient for $K_*$ exceeds **0.0849971**. Start with B1_17's conservative 0.0114186 and add the reduction in $Q$. The dropped reference mass of quintuples is at least $5^5/[6^4\,4!5!]$ because the five nonnegative offsets from $1/6$ sum to $1/6$, and AM–GM gives $1/\prod_i x_i\ge 5^5$. For triples add the marked-pair mass
$$J=\iint\frac{\lfloor100W(u+v)\rfloor}{100}\frac{du\,dv}{uv(1-u-v)}>0.01072152.$$
Here $W(s)=(T-s)_+/(10T-4)$ and the ordered small-pair domain is as in the preceding integral. Mesh $1/6000$ inner rectangles give the rational lower bound. For quartets the ordered remaining pair at total $L=1-u-v$ supplies the same density times $\log((L-1/6)/(1/6))>0.88$. These marked integrals count the actual sum of credits, even for quartets with multiple marked pairs. The long ordered-factor formulas apply on positive-width factor regions, with equality faces of zero mass. [Matomäki–Zuniga Alterman, §2.2](https://arxiv.org/html/2405.19063v3)

An explicit signed comparison suffices. Let $J=(Y/2,Y]$, take its real length $|J|=Y/2$, and form $K_{*,J}(p)$ with the same cutoff $Y^{1/6}$, semiprime thresholds $p^{.17},p^{.499}$, and factor-pair credit evaluated at each integer $m$. Its normalized long count tends to the reference coefficient just bounded. Hence it would suffice to prove
$$\limsup_{p\to\infty,\ p\ {\rm prime}}
\left(\frac{\log p}{H}K_*(p)-\frac{\log p}{|J|}K_{*,J}(p)\right)\le 0.08.$$
The reference enclosure would then leave a normalized prime-count margin greater than $0.0049971$ in the limit inferior. The first missing arithmetic estimate is an upper bound on this one-sided difference, or the direct uniform bound for $K_*$ above. Both require control of an individual prime-start window.

A direct upper sieve on the cofactor of the smaller semiprime costs $2\int dt/[t(1/2-t)]$. On the unpriced band $1/4\le t\le1/3$ alone this cost is $4\log2>B$. Here a positive majorant built only from the detected nontrivial prime divisor of exponent below $1/2$ needs weight at least one on the smaller factor; the larger factor exceeds the divisor range. Thus splitting this band more finely under the same upper estimate cannot close the bound. This is a limit on the cost of the specified argument. The actual semiprime count can be smaller.

For the four-factor component, a different direct attempt fixes the two least primes and upper-sieves their cofactor. Writing their exponents $u\le v$, one has $v\le(1-u)/3$. Dropping the remaining position and multiplicity restrictions costs $2\iint du\,dv/[uv(1/2-u-v)]$. Even the compact range $1/6\le u\le0.225$, $u\le v\le(1-u)/3$ costs more than $2.7775573220$ under that calculation (verified by the rational lower rectangles in the companion script). This diagnoses the loss in the unweighted cofactor majorant before using information about the two remaining prime factors. A joint estimate that detects their primality or estimates the signed excess on actual short-window coefficients remains necessary for this approach.

## Finite tests of the remaining inequality

Use every prime in $[10^3,10^7]$ and all nine prescribed record-gap starts, deduplicated. All 664,414 are eligible and have positive residual. The pair credit is nonzero at 660,842 starts. All **664,414 pass** $K_*(p)\log p/H<B-0.05$. The largest value is between 2.33264643278495 and 2.33264643278497 at $p=88{,}019$, $H=594$. There $K=122$, the credit is $0.30$ and $K_*=121.70$. The resulting finite buffer exceeds 0.07241687. Integer powers determine the factor cutoffs and the credit cents. Enclosing the logarithms by rational bounds decides every inequality and certifies the maximum. Independent direct factorization verifies the count and credit at each of the nine records. [Full-range verifier](b1_19_credit_gate.py)

A separate segmented factorization gives the following four windows. The displayed rates are rounded to six decimals. Each unrounded weighted rate passes the same fixed buffer of 0.05. These samples do not cover the intervening primes.

| Prime start $p$ | Width $H$ | Rough five-factor count | $K$ | Credit | $K_*\log p/H$ |
|---:|---:|---:|---:|---:|---:|
| 10,000,741 | 6,325 | 0 | 816 | 4.07 | 2.069063 |
| 100,000,007 | 20,001 | 0 | 2,339 | 11.27 | 2.143811 |
| 10,000,000,019 | 200,001 | 9 | 19,405 | 145.31 | 2.217343 |
| 1,000,000,000,039 | 2,000,001 | 76 | 164,549 | 1,472.97 | 2.252977 |

The separate finite test of the unpadded five-factor coefficient $0.1201135645878$ has 190,970 nonzero counts and one failure, at $p=23$. That term has an eventual bound. None of these computations supplies a uniform tail or a threshold for the [Lean prefix](../../Andrica/Verified10M.lean).

Run both verifiers from the repository root with NumPy and SymPy.

    python3 research/scratch/b1_19_weighted_quintuples.py
    python3 research/scratch/b1_19_credit_gate.py
