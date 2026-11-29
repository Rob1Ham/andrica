# B1_67. Transferring prime-partner mass within each observed row

At a relative-density-one set of genuine prime starts, bounded nonnegative weights on the actual integers in the window can lower the credit \(T\) from **all** single-mark triples below \(0.028N\). The weights preserve every complete-window B1_64 divisor count with \(e\le p^{.03}\), even for each ordered pair of prime labels separately. They also preserve the upper trial \((J_v+T)/N\le2.826\) at these starts. The genuine single-mark credit exceeds \(0.0329277N\) there. This is a countermodel to inferring the \(0.030N\) lower trial from these data. Genuine terminal primes keep their weight one throughout. [Triple credit and thresholds](b1_63_marked_composites.md) · [Integer-partner distribution](b1_64_triple_rows.md)

## Which data the weights preserve

Work on \(X\le p\le2X\), put \(H=1+\lfloor2\sqrt p\rfloor\), \(I=(p,p+H]\), \(N=H/\log p\), \(z=1/6\), \(v=.19\). In the full observed rectangle, \(q,b\) are genuine primes with \(p^z<q\le p^v<b\le p^{.39}\). For a common physical interval \(V\subset I\), put
\[
 C_{q,b,e}(\nu,V)=\sum_{\substack{n=qbc\in V\\e\mid c}}\nu(n).
\]
For \(V=I\), every \(C_{q,b,e}\) agrees exactly with unit counting measure. For every \(V\), agreement is pointwise at every changed site for every \(2\le e\le p^{.03}\), and
\[
 \sum_{q,b}\sum_{e\le p^{.03}}
 |C_{q,b,e}(\nu,V)-C_{q,b,e}(1,V)|\ll X^{.497}.
\]
This absolute error permits arbitrary bounded label masks, even a joint mask depending on \(q,b,e\). Thus the weights inherit the genuine separated-mask distribution against continuous lengths at its proved levels \(e\le p^{.03-\epsilon}\). The comparison at the endpoint \(p^{.03}\) is against the actual integer rows. The bound for a common movable crop is absolute at the full-window scale. It gives no relative approximation on arbitrarily tiny crops.

## Prime donors and composite recipients

Partition \(I\) from the left into full blocks of \(D=\lfloor X^{.497}\rfloor\) integers. Leave the final incomplete block at unit weight. Transfer only in the smaller label box \(p^z<q\le p^v<b\le p^{.23}\). In a full block \(j\) and row \((q,b)\), donors are the \(U_{qbj}\) triples \(qbc\) with \(c\) prime. Recipients are the \(V_{qbj}\) actual products \(qbrs\) with \(r,s\) prime and \(X^{.033}<r\le X^{.037}\). For all large \(X\) this fixed tag box lies inside \(p^{.031}<r\le p^{.039}\). We have \(s>p^{.541}\) and \(c>p^{.58}\). Thus the four prime bands are disjoint, each changed site belongs to precisely one observed pair, and the two cofactors \(c,rs\) both have no divisor \(2\le e\le p^{.03}\).

On each supply-good row-block defined below, give donors weight zero and recipients weight \(1+U_{qbj}/V_{qbj}\). On all other sites use weight one. The supply and upper bounds below put a fixed upper bound on every weight. The \(e=1\) change sums to zero on **each** full row-block. At most two incomplete ends of a crop matter, whose total absolute change is \(O(D)\) by bounded site weights and uniqueness of the pair. This proves the stated row estimates. Both changed site types have exactly one prime in \((p^{.19},p^{.271}]\), namely \(b\). Thus every two-distinct-label row with both labels in this middle band also agrees pointwise. Observations involving the smaller tag \(r\) can distinguish the construction.

## Supply and exceptions

Enlarge the \(q,b\) ranges over the shell to fixed prime bands with their smallest and largest endpoints. Their reciprocal sums are \(O(1)\). For every \(q,b,r\) and integer block index \(0\le j<J_X=\lceil(1+2\sqrt{2X})/D\rceil\), set \(d=qbr\), \(Y=X/d\), \(\ell=\lfloor D/d\rfloor-1\), \(x=\lfloor(p+jD)/d\rfloor\). Primes in \((x,x+\ell]\) give actual recipients in the translated physical block. Uniformly \(d\le X^{.459+o(1)}\), \(x\asymp Y\), and \(\ell\gg Y^{.060}\). In particular at the largest allowed exponent the available margin is \(.497-.459-.060(1-.459)=.00554\), and it increases as \(d\) decreases.

For any fixed \(A>0\), Jia's main theorem gives \(\gg Y^{.055}/\log Y\) primes in \((n,n+n^{.055}]\) for all but \(O_A(Y/\log^A Y)\) integer starts \(n\asymp Y\). For all but \(O_A(Y/\log^A Y)\) outer starts \(x\), at least \(\ell/4\) of the first \(\lfloor\ell/2\rfloor\) integer starts inside the outer interval are good. Indeed, each exceptional inner start contributes to at most \(\ell\) such outer intervals and each bad outer start needs \(\gg\ell\) exceptional incidences. Their microintervals fit inside \((x,x+\ell]\). A prime occurs in at most \(O(Y^{.055})\) of them, so the outer interval has \(\gg\ell/\log Y\) distinct primes. All constants here are uniform for the indicated \(Y,d,j\), since boundedly many dyadic shells cover the inner starts. [Jia, *Almost all short intervals containing prime numbers*, main theorem, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1) · [Earlier longer-interval argument](b1_38_singleton_circuits.md)

Each \(x\) has at most \(d\) preimages \(p\), even with the translated \(jD\). Consequently each fixed \((q,b,r,j)\) costs at most \(O_A(X/\log^A X)\) bad integer starts. The tag reciprocal mass \(W_X=\sum_r1/r\) tends to \(\log(.037/.033)>0\). Declare \((q,b,j)\) bad at \(p\) if more than \(W_X/2\) is exceptional. For each fixed \(j\), summing the last start bound with weights \(1/(qbr)\) and using the bounded reciprocal sums gives
\[
 \sum_{X\le p\le2X}\sum_{(q,b,j)\ {\rm bad\ at}\ p}\frac1{qb}
 \ll_A X/\log^A X .
\]
Average this bound over the \(J_X\) block indices. By Markov, outside \(O_A(X/\log^A X)\) integer starts, increasing the exponent in the preceding estimate first, the average bad reciprocal mass is at most \(1/\log X\). This does not require every individual row or block at a typical start to be good. Taking \(A>1\) gives relative density one among prime starts.

On a good row-block, summing the prime supply over the good \(r\) yields \(V_{qbj}\gg D/(qb\log X)\). Every recipient is counted once. On **every** row-block, Brun–Titchmarsh with modulus one gives \(U_{qbj}\ll D/(qb\log X)\), since the partner interval has length \(D/(qb)\gg X^{.077-o(1)}\). These two bounds justify bounded weight ratios. At the above typical starts, donors left in bad complete row-blocks total \(O(J_XD/\log^2 X)=o(N)\). At most \(D=o(N)\) additional donors are in the final incomplete block. [Montgomery–Vaughan, Theorem 2, inequality (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

## Triple credit and the scalar tests

A single-mark triple \(qbc\) has ordered exponents \(t,u,1-t-u\) and positive credit \(g=w(t)-1-D_{42}(qbc)\). Since \(D_{42}\ge0\) and \(w(t)=1+t+t(1-t)^{42}-(1-t)t^{42}\), we have \(g\le t(1+(1-z)^{42})+o(1)\). Replacing product-normalized exponents by height-normalized cutoffs incurs \(o(1)\) on this compact range. Every new recipient has a factor below \(p^z\) and contributes zero rough credit. Among the low-box donors only \(o(N)\) remain. On the intersection with the typical-start weighted simplex theorem, the full remaining credit therefore satisfies
\[
 \frac{T(\nu)}N\le (1+(1-z)^{42})
 \int_z^v\int_{.23}^{(1-t)/2}\frac{du\,dt}{u(1-t-u)}+o(1)
 \le (1+(1-z)^{42})\frac{v-z}{1-v}
       \log\frac{1-z-.23}{.23}+o(1).
\]
The upper coefficient is \(0.0277939231\ldots\). For a rational check of the strict \(0.028\) bound, use \((5/6)^{42}<1/2000\) and \(\sum_{k=0}^6(.966)^k/k!>181/69=(1-z-.23)/.23\). The same estimate bounds the restricted \(b\le p^{.39}\) credit. The weighted simplex limits hold outside \(O_{A,\epsilon}(X/\log^A X)\) integer starts for each fixed tolerance \(\epsilon>0\). Choosing a tolerance below the displayed slack yields the strict thresholds on a relative-density-one set of prime starts. [Short-window simplex theorem](b1_56_rank_rows.md)

The scalar upper trial also survives. Each removed triple has \(J_v=-g\), \(T=g\). Each added site has \(J_v=T=0\). Consequently \(J_v+T\), terminal prime count \(P\), the signed semiprime and quartet statistic \(Z\), and the positive marked-semiprime sum are all exactly unchanged. Replacing \(.23\) by \(v\) in the last bound gives \(T(1)/N<.035151+o(1)\). The genuine typical coefficient of \(J_v/N\) is at most \(2.770679\), whence \((J_v+T)(\nu)/N<2.806+o(1)\). The marked sum decreases by \(w(t)>1\) per removed rough site and the rough count by one, so \(L_v\) decreases. The donor count itself has coefficient at most \((v-z)\log(.23/v)/(z(1-v-.23))<.046117\) by integrating the unweighted simplex over the low box. The genuine typical rough coefficient is at least \(3.368645\). Thus the transferred rough count still exceeds \(3.32N\) eventually at these starts. [Buchstab bounds](b1_62_quarter_divisors.md) · [Directed certificate for the rough count](b1_62_buchstab_budget.py)

## Finite check and scope

The independent lab reconstructs the changed factors and their row incidences. For 141 full windows, the literal tag band moved 32 of 823 eligible donors at one start. Widening the upper endpoint to \(\min(p^z,4p^{.039})\) allowed 354 transfers over 72 starts. With the wider band, eight of the 34 genuine passes of the restricted \(0.030N\) trial became failures, leaving 26 passes. In 141 shorter gap interiors only three donors appeared and neither tag choice transferred any. Every tested change preserved its required rows. The finite cap was 64 extra units per recipient. The asymptotic argument uses its own fixed bound from Jia and Brun–Titchmarsh. [Finite verifier](b1_67_same_row_transfer.py)

The transfer box admits a stronger local divisor test. In the B1_64 estimate put \(b\) on the distinguished side and \(qk\) on the other. For \(t\le.19,\ u\le.23,\ k\le p^{\gamma}\), the two critical inequalities are \(u+2(t+\gamma)<1\) and \(3u+2(t+\gamma)<1.5\). They hold with fixed margins for \(\gamma<.195\), and the total exponent also stays below \(3/4\). Taking \(k\) to run over the tags is therefore an available test at this location. Its sum increases by exactly one per unit moved: no donor cofactor is divisible by a tag, and each recipient cofactor has exactly one. The positive simplex volume of the low donor box and the \(o(N)\) exceptional count give \(\gg N\) units moved at typical starts. This exceeds a power-saving error. The construction distinguishes a common level on the whole observed rectangle from the additional divider tests obtainable on smaller boxes. [Separated divisor criteria](b1_64_triple_rows.md)

The windows carry separately chosen physical weights. The construction establishes a failure of the lower-credit implication under the specified common-level observations. It leaves the unit-count, worst-start estimate open, gives no prime-free window, and does not remove all prime partners.
