# B3_07. The cofactor transitions forced by neighboring composites

Every sufficiently large Andrica window contains a family of genuine adjacent composites whose **full cofactors realize a bipartite graph of growing minimum degree**. This is an unconditional paper deduction from B3_06 and B1_41. It holds even at ordinary integer starts. It rules out explaining all these products by an adaptive forest of transitions, or by a bounded list of possible successors for each cofactor. It also gives a finite positive example of compatible assignments at the prime \(2^{61}-1\).

Let \(H=1+\lfloor2\sqrt p\rfloor\), \(Y=p+H\), and fix \(t>0\). Select \(n=jq\in(p,Y]\) having a prime \(q\) with \(\max(H,p^{1/2+t})<q\le p^{1-t}\). Each \(q\) is unique at its site. Put an edge from \(j\) in the left vertex class to \(k\) in the right class whenever the selected sites \(jq\) and \(kr=jq+1\) are adjacent. The edge weight is its number of occurrences. Left and right copies of an integer label represent different roles. For
\[
 e(t)=2\big(m_*-\log(1+2t)+2\log(1-2t)\big)-1,
 \quad m_*=0.6029668997\ldots,
\]
and each fixed \(0<t<1/10\) with \(e(t)>0\), this graph has a subgraph retaining \((e(t)-o(1))H\) **or more** edge occurrences and having minimum distinct-neighbor degree exceeding \(p^t/\log^2p\). In particular \(e(1/60)>0.0047479\), and \(e(0.017057)>0\). The unique root in this range is approximately \(0.01705749\); the argument needs strict inequality. Constants are eventual, with no finite onset supplied.

## Why the same transition cannot be reused arbitrarily

B3_06 gives the raw marked fraction \(m_*-o(1)\). The prime factors in \((H,p^{1/2+t}]\) cost \((\log(1+2t)+o(1))H\) sites by B1_41, and those above \(p^{1-t}\) cost at most \((-2\log(1-2t)+o(1))H\) by the upper-tail bound. These ranges are disjoint. The binary path with \(C\) selected sites has at least \(2C-H-1\) adjacent selected pairs. Thus there are at least \((e(t)-o(1))H\) edge occurrences. The elementary graph argument below uses their actual positions and divisors. [Edge-density and tail estimates](b3_06_large_prime_neighbors.md) · [Uniform prime-divisor cutoff](b1_41_prime_divisor_cutoff.md)

The identity \(kr-jq=1\) gives \((j,k)=1\). Every occurrence of the same ordered pair imposes \(n\equiv0\bmod j,\ n\equiv-1\bmod k\), hence a single residue modulo \(jk\). In any run of \(L\ge2\) sites the multiplicity of that pair is at most \(1+\lfloor(L-2)/(jk)\rfloor\). This can be much smaller than bounding the two cofactor rows separately. Explicitly every used cofactor lies in \([A,B]\), where
\[
 A=1+\lfloor p^t\rfloor,\qquad
 B=\left\lfloor\frac{Y}{1+\max(H,\lfloor p^{1/2+t}\rfloor)}\right\rfloor
 \le(1+o(1))p^{1/2-t}.
\]
These bounds concern the full complementary factors \(n/q\), which need not be prime.

Remove vertices of current degree at most \(D\) until none remain. At a deleted vertex \(j\), its remaining occurrences cost at most \(D(1+H/(Aj))\): it has at most \(D\) distinct remaining neighbors, each at least \(A\). Charge this only to the deleted vertex and sum over both copies of \([A,B]\). All deleted occurrences combined are at most
\[
 2D\left(\max(0,B-A+1)+\frac HA\sum_{A\le j\le B}\frac1j\right)
 \ll D H p^{-t}\log p .
\]
With \(D=\lfloor p^t/\log^2p\rfloor\) the loss is \(o(H)\), proving the claim. More generally the argument applies to any subcatalogue whose vertices admit an order with at most \(D\) later neighbors. A catalogue picked after seeing the window obeys the same bound. A directed list of at most \(D\) successors per left cofactor obeys the one-sided version by charging all its pairs to the left. Forests can be peeled one leaf at a time, even when they have large hubs.

There is a stronger count for a list of signed differences \(s=k-j\). Each fixed difference is a partial matching. Its reciprocal sum obeys
\[
 \sum_{k-j=s}\frac1{jk}
 \le \tfrac12\sum_{k-j=s}(j^{-2}+k^{-2})\le\sum_{j\ge A}j^{-2}\le 1/(A-1).
\]
Thus one difference accounts for at most \(B-A+1+(H-2)/(A-1)\le(3/2+o(1))Hp^{-t}\) occurrences at large \(p\). At \(t=1/60\) the observed full cofactors must realize more than \(0.003165\,p^{1/60}\) **distinct signed differences** eventually. The same capacity applies to any individual matching, including a partial permutation chosen at the actual start. Many advertised proper divisors can still cover these sites through factors of \(j\) or \(k\) without describing the full cofactors.

### Cycles of bounded length

Take \(t=0.017057\). The surviving graph has \(O(p^{1/2-t})\) vertices and minimum degree \(d>p^t/\log^2p\). If there were no cycle of length at most 58, distinct nonbacktracking paths of length at most 29 from one vertex would form a tree: a collision would give a cycle of length at most 58. Its last level alone would have at least \(d(d-1)^{28}\) vertices. This exceeds the available count because \(29t>1/2-t\). The same argument continues after removing at most \(d/2\) vertices, since every remaining degree is at least \(d/2\). Greedily removing the at most 58 vertices in each cycle gives \(\gg p^t/\log^2p\) **vertex-disjoint** even cycles of length at most 58 (where vertices are labeled by cofactor and side). Each edge has actual companion primes realizing the determinant equation. This proves neither that some particular cycle has length four in every window nor that the neighboring pattern forces a prime hole.

## An explicit compatible cycle at nontrivial cutoffs

At \(p=2^{61}-1=2{,}305{,}843{,}009{,}213{,}693{,}951\), \(H=3{,}037{,}000{,}500\). For \(t=1/60\) the lower integer prime cutoff is \(3{,}072{,}288{,}745>H\) and the upper is \(1{,}139{,}679{,}071{,}670{,}224{,}366\). The following four pairs realize all transitions from left cofactors \(\{3,5\}\) to right cofactors \(\{4,8\}\).

| \(j\) | \(k\) | \(n-p\) | \(q=n/j\) | \(r=(n+1)/k\) |
|---:|---:|---:|---:|---:|
| 3 | 4 | 33,860 | 768614336404575937 | 576460752303431953 |
| 3 | 8 | 26,600 | 768614336404573517 | 288230376151715069 |
| 5 | 4 | 16,284 | 461168601842742047 | 576460752303427559 |
| 5 | 8 | 32,664 | 461168601842745323 | 288230376151715827 |

The verifier checks products, bounds and primality. Recursive factorizations of \(m-1\) and modular powers certify a unit of exact order \(m-1\) for every large prime used; leaves up to \(10^{12}\) use trial division. The same certificates verify that \(p+16\) is prime. This exhibits actual neighboring assignments and also a prime hole. It samples four edges at this height, without enumerating its full window. [Standard-library certificates and verifier](b3_07_cofactor_graph.py)

## Finite tests and controls

The computational test takes \(t=1/60\), factors each site and builds the weighted graph in the full window and, separately, the true gap interior. The latter keeps the full-window prime cutoffs and uses its own length \(L\) for multiplicities and fractions. The two cohorts comprise all 2,094 prime starts in \([1000,20000]\) and the nine required record starts plus \(9{,}000{,}000{,}001\), with overlap at 1327. At these ten latter starts \(p^{1/60}<2\), so the lower cofactor cutoff is two and \(H\) supplies the prime lower cutoff. The separate 61-bit example tests the nontrivial cutoffs.

For every pair the script checks its determinant, agreement of all its starting positions modulo \(jk\), and its exact spacing capacity. For every signed difference it checks the matching capacity. For each \(D=1,2,3\) it also compares the total occurrences removed against \(D\) times the sum of \(1+\lfloor(L-2)/(Aj)\rfloor\) over the actual vertices on both sides (zero edge cases are handled separately). All of these exact comparisons passed. The table gives failures of the **unpadded eventual** comparisons \(E>0.00474L\) before deletion and after peeling through degree \(D\), without a tolerance. The number of forests counts only nonempty graphs.

| Sample | Starts | Positive | Reused ordered pair | Nonempty forests | Failures before deletion, then \(D=1,2,3\) |
|---|---:|---:|---:|---:|---|
| Dense, full | 2,094 | 2,094 | 1,689 | 709 | 0, 709, 2,094, 2,094 |
| Dense, interior | 2,094 | 1,369 | 1 | 1,369 | 725, 2,094, 2,094, 2,094 |
| Records + large, full | 10 | 8 | 7 | 2 | 2, 4, 5, 9 |
| Records + large, interior | 10 | 8 | 1 | 8 | 2, 10, 10, 10 |

| Start | Full occurrences | Distinct ordered pairs | Distinct differences | Degeneracy | Full occurrences surviving \(D=1,2,3\) | Interior occurrences |
|---:|---:|---:|---:|---:|---|---:|
| 7 | 0 | 0 | 0 | 0 | 0, 0, 0 | 0 |
| 23 | 0 | 0 | 0 | 0 | 0, 0, 0 | 0 |
| 113 | 3 | 3 | 2 | 1 | 0, 0, 0 | 3 |
| 1327 | 20 | 19 | 9 | 1 | 0, 0, 0 | 11 |
| 31397 | 96 | 94 | 54 | 2 | 4, 0, 0 | 26 |
| 370261 | 364 | 337 | 158 | 3 | 141, 21, 0 | 40 |
| 492113 | 437 | 413 | 188 | 3 | 173, 28, 0 | 48 |
| 1357201 | 764 | 717 | 329 | 3 | 355, 158, 0 | 65 |
| 2010733 | 926 | 864 | 387 | 3 | 468, 160, 0 | 47 |
| 9000000001 | 71726 | 63197 | 24116 | 15 | 45153, 32197, 26254 | 18 |

At \(p=1327\), \((2,3)\) occurs at \(n=1346,1382\); their separation is \(6(2\cdot3)\). All 20 observed adjacent occurrences there fit in a forest. At \(9{,}000{,}000{,}001\) the full graph has degeneracy 15 while all 18 edges of the 41-site interior form a forest. The intervals must have their stated lengths.

As a Gate −1 control for an argument from density and cofactor size alone, alternate formal labels \(u,u+1\) with \(u\asymp p^{1/4}\) and assign distinct primes near \(p^{3/4}\) to every position. The prime number theorem supplies more than enough large labels in a fixed multiplicative interval; every formal product has height comparable to \(p\). This model has full binary adjacency density, coprime neighboring cofactors within the required powers and a graph of degree one. It does not enforce the products at their prescribed successive integers or the exact determinant or spacing relations. The finite star and four-cycle controls distinguish many occurrences at one hub from a true subgraph of minimum degree two.
