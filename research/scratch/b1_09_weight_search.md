# B1_09. Optimizing compensating coefficients on three factor lattices

**Follow-up.** The positive 0.0590963 comparator has now been tested with its own signed small-cofactor terms and between lattice points. [B1_11](b1_11_joint_truncation.md) gives an explicit positive-composite witness and a negative all-degree finite upper bound. [B1_12](b1_12_continuous_cells.md) bounds the continuous margin of the rounded table support.

At the project parameters \((\gamma,\theta,\nu)=(13/23,7/15,1/30)\), the denominator-30 model admits a positive all-degree lower weight. Refining the lattice to denominators 60 and 90 gives strictly negative optima, even after optimizing every pair and every order of compensating coefficient. At denominator 90 the best margin using every coefficient that passes the lattice support test lies in **[−0.117096, −0.117095]**. Allowing coefficients with explicit forbidden tiny-factor completions changes this to **[0.062281, 0.062282]**. The weight coefficients are arbitrary real numbers with no magnitude cap. These are finite model results. None bounds the continuous optimum in Ford–Maynard’s Theorem 7.3. [Verifier](b1_09_weight_search.py) · [Earlier continuous weight tests](b1_08_complete_weight.md) · [Ford–Maynard, §7](https://www.ford126.web.illinois.edu/wwwpapers/prime-producing-sieves.pdf)

## All-degree optima

Each entry encloses the optimum with exact rational primal and dual certificates, rounded outwards for display. All pairs below the relevant cutoff are allowed, including pairs with \(2u+v>8/15\).

| Denominator | Residual patterns | All totals below \(7/15\) | All lattice-admissible totals up to \(13/23\) | All totals up to \(13/23\), allowing forbidden completions |
| --- | ---: | ---: | ---: | ---: |
| 30 | 139 | [0.277576, 0.277577] | [0.277576, 0.277577] | [0.277576, 0.277577] |
| 60 | 1,025 | [−0.058802, −0.058801] | [−0.005883, −0.005882] | [0.109923, 0.109924] |
| 90 | 3,711 | [−0.213752, −0.213751] | [−0.117096, −0.117095] | [0.062281, 0.062282] |

At denominator 30 the minimum positive exponent equals \(\nu\), and the gap between \(8/15\) and \(\gamma\) contains no lattice point. At denominator 90 there are 1,395 adjustable nonempty subvectors below \(7/15\). Lattice-admissible totals above the forbidden band add 62 more. Dropping the tiny-factor test adds another 159 coefficients on which genuine lattice completions violate the cutoff. The last column measures the value of disregarding that restriction. Using those coefficients would require additional bounds of the kind discussed for \(\mathcal G_2\) on pp. 35–36 of the paper.

## Which forbidden coefficients account for the positive comparator

Keep every lattice-admissible coefficient of every order. Now grant only the indicated extra coefficients with a witnessed forbidden tiny-factor completion. This deliberately optimistic experiment evaluates which additional arithmetic control could matter. A general truncation on the tiny-cofactor sieve would also incur losses that this model does not charge.

| Newly granted coefficients | Denominator 60 | Denominator 90 |
| --- | ---: | ---: |
| Singletons only | [−0.005883, −0.005882] | [−0.117096, −0.117095] |
| Pairs only | [−0.005883, −0.005882] | [−0.117096, −0.117095] |
| Singletons and pairs together | [0.053830, 0.053831] | [−0.009742, −0.009741] |
| All sizes up to three | [0.108462, 0.108463] | [0.059096, 0.059097] |
| All sizes up to four | [0.109923, 0.109924] | [0.062281, 0.062282] |

At denominator 90 even granting all the excluded singletons and pairs jointly leaves the optimum negative. Granting the excluded triples as well produces a candidate with positive finite margin. Thus a follow-up based on these lattices can examine **coupled singleton, pair and triple weights with small-cofactor truncation**, charging their arithmetic errors against the finite illustrative margin of about 0.0591 before attempting a continuous candidate. The actual expression for a truncated sieve must be derived separately. A prime-producing weight has not been constructed.

## What unrestricted pair and cubic compensation buy

In the following tests weights are supported at total below \(7/15\) and can have either sign. A guarded pair has \(2u+v\le 8/15\) for \(u\le v\). The two cubic columns optimize all singleton and triple coefficients with just the indicated pair restriction.

| Denominator | At most pairs, all pairs | At most triples, guarded pairs | At most triples, all pairs |
| --- | ---: | ---: | ---: |
| 30 | [−2.164283, −2.164282] | [−0.320770, −0.320769] | [−0.083541, −0.083540] |
| 60 | [−2.724231, −2.724230] | [−0.515637, −0.515636] | [−0.296957, −0.296956] |
| 90 | [−2.970276, −2.970275] | [−0.599937, −0.599936] | [−0.410223, −0.410222] |

Crossing the guard improves the cubic optimum by more than 0.18 on each lattice. Higher orders improve it further. These gains do not restore a positive margin on either finer lattice. Every sign constraint and objective here concerns the abstract factor model. No counts in prime windows or assumption of RH or GRH enter the search.

## Construction and certification

1. For a denominator \(N\), enumerate sorted integer partitions of \(N\) into positive parts strictly below \((1-\gamma)N\), excluding subset sums in \([7N/15,8N/15]\). Taking complements gives this symmetric interval from the paper's forbidden band. Close the resulting set under all pair mergers. The sign constraints use the members with at least two coordinates, all at least \(N/30\). The maximum dimensions on the three lattices are 7, 8 and 9.
2. For the lattice-admissible column, a subvector \(y\) must have total at most \(\gamma N\). Inspect every coagulation containing it, including those with coordinates below \(N/30\). Exclude \(y\) if the sum of its coordinates plus all available tiny coordinates exceeds \(\gamma N\) in any such coagulation. This computes the exact restricted analogue of (7.1). A violating completion also exists in the continuous definition. Passing the lattice test alone gives no certificate against off-lattice completions.
3. Let \(A_{p,y}\) count the position subsets of pattern \(p\) yielding \(y\), including tied coordinates. The composite sign is \(h_p=1+(Ag)_p\le0\). Assign pattern \(p=(j_1,\ldots,j_k)\) the discrete mass \(\mu_p=N/(\prod_i j_i\prod_v m_v!)\), where \(m_v\) is the multiplicity of \(v\). This is the integer-partition cycle mass normalized by the one-part class. The objective is \(1+\sum_p\mu_p h_p\).
4. SciPy identifies candidate primal and dual supports. The verifier rounds the primal to rationals and, if needed, mixes it with weight \(-2\) on each allowed singleton and zero on larger subvectors. This latter choice gives \(h_p\le-1\) everywhere because each residual contains a small singleton. It then rechecks every sign over the rationals. On the suggested dual support the verifier reconstructs \(z\) by exact sparse elimination and independently checks \(z\ge0\) and \(A^Tz=A^T\mu\). Consequently every admissible real weight has objective at most \(1+\sum_p\mu_p-\sum_p z_p\). Every run compares the rational primal and dual bounds before rounding.

Run `python3 research/scratch/b1_09_weight_search.py` in an environment with NumPy and SciPy. It reproduces all 28 configurations. The lattices sample different measures and sign constraints. A continuous impossibility result would need a continuum dual or a uniform comparison controlling the discretization, including off-lattice refinements and freedom of the weight between lattice points. The old positive denominator-30 value alone is insufficient evidence for pursuing a weight at these parameters. On the two finer lattices the remaining positive comparator spends weight where additional information on tiny cofactors would be necessary.
