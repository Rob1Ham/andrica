# A1_05. Two choices of length for the sparse mean square

Take $T\ge1$, $M\subseteq[1,T]$ with $R=|M|\ge1$, and $n\ge1$. The target is Heath-Brown's unconditional Theorem 4(iii), in the form used in Järviniemi's Proposition 2.2. The proof below starts with the A1_04 square-root recurrence. It keeps the diagonal term $n^2R^2$ free of an epsilon loss. [Heath-Brown, (15)–(16)](https://arxiv.org/pdf/1808.02947#page=16) · [Järviniemi, Proposition 2.2](https://arxiv.org/pdf/2212.10965)

Let $A=416$, $B=13$, $C=13\pi^3\sqrt{273}$, $G=13\pi^2$, and $D_u=\max_{k\le u^2}\tau(k)$ with positive $k$. The recurrence gives
$$
I_{a,b}(n)\le A n^2R^2+B(n/u)R^2T+C(n/u)D_u\sqrt{RT I_+(u^2)}.
$$
The cutoff comparison gives $I_+(a)\le G I_+(b)$ for $a\le b$. Both require the positive model in the term on the right. [Square-root recurrence and the cutoff test](a1_04_square_recurrence.md)

**Positive polynomial at a square.** In the recurrence take $n=u^2$ and comparison length $u$, with $u^3\ge T$. Write $y=I_+(u^2)$. The last term is exactly $b\sqrt y$ with $b=CuD_u\sqrt{RT}$, and $13uR^2T\le13u^4R^2$. Applying $2b\sqrt y\le y+b^2$ yields
$$
y\le858u^4R^2+C^2u^2RTD_u^2.
$$
The same energy occurs on both sides because the long length was chosen to be a square. This removes the cutoff-comparison cost from the argument for the general bound.

**General length.** Choose $X=\max(T^{1/3},(RT)^{1/4})$ and $u=\lceil X\rceil$. Since $1\le R\le T$, we have $X\le u\le2X\le2\sqrt T$. Thus $T^{2/3}\le u^2\le4T$. The square estimate applies at this $u$. Substituting in the recurrence yields
$$
I_{a,b}(n)\le416n^2R^2+13nR^2T/u+
 C\sqrt{858}\,nuR^{3/2}T^{1/2}D_u+
 C^2\,nRT D_u^2.
$$
Here the chosen $u$ can exceed $n$ because A1_02 holds in either order. The second term is at most $13V$, where $V=nR^{7/4}T^{3/4}$. Write $U=nRT$. If $R^3\le T$, then $X=T^{1/3}$ and $nX R^{3/2}T^{1/2}\le U$. If $R^3>T$, then $X=(RT)^{1/4}$ and this quantity equals $V$. Thus the third term is at most $2C\sqrt{858}\max(U,V)D_u$.

Given $\epsilon>0$, apply the existing divisor theorem at exponent $\epsilon/2$. For its constant $C_{\epsilon/2}\ge1$ one has $D_u^2\le C_{\epsilon/2}^2(4T)^\epsilon$. Since $n\ge1$ and $D_u\ge1$, the final bound is $416n^2R^2+O_\epsilon((nT)^\epsilon(U+V))$. When $R^3\le T$, $V\le U$. Empty support and an empty coefficient interval have integral zero. [Canonical subpower divisor estimate](../../Andrica/OptimalSeventeenThirtiethsWeylGateway.lean)

Lean now verifies the exact-square estimate, the cutoff inequalities, divisor loss, the combined inequality and its coefficient-scaled and small-support forms. The normalized bound also allows $N=0$. The published application to exceptional prime gaps still requires its interval comparison, high-frequency estimates and sieve. [Canonical theorems](../../Andrica/SparseDirichletMeanSquare.lean) · [Next input](a1_06_interval_transfer.md)

## Tests of the two cutoffs

Using only the cube root can lose the required bound $u^4\ge RT$. Taking only the fourth root can lose $u^3\ge T$, which the square estimate requires. At $T=L^{12}$ these failures occur with $R=T$ and $R=1$, respectively, for integers $L\ge2$.

The rounded maximum passed 10,376 dense parameter configurations with $1\le T\le64$, $1\le R\le T$, and lengths near $T^{2/3}$, plus 378 configurations built from the nine record-prime labels. The individual cube and fourth-root choices failed the indicated inequalities in 8,988 and 446 cases. The separate floor-square-root estimate passed 4,443 eligible cases. Young’s absorption inequality passed 6,207 samples satisfying its premise, including 251 exact equalities. The integral test used eight small supports with $T\le27$ and $n,u^2\le9$. Eight actual square-seed integrals and 38 general integrals (19 positive and 19 weighted) passed, with rational enclosures for $I/T$ narrower than $2.267\times10^{-28}$. The larger labels tested the parameter inequalities only. [Inputs, filters and exact-enclosure verifier](a1_05_two_lengths_gate.py)
