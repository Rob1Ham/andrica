# Goal — Test and integrate the remaining Andrica proof strategies

Work toward a kernel-checked proof of `AndricaConjecture`. The missing result is a prime in **every** Andrica window, including an isolated worst gap. The project already proves that every sufficiently large window contains a prime or semiprime. Read [CURRENT.md](CURRENT.md), then [STRATEGY.md](STRATEGY.md), and consult the relevant entries in [WHITEBOARD.md](WHITEBOARD.md). Use later verified results if the workspace has advanced.

## 1. Give the complete weight first priority

Start from [B1_08](scratch/b1_08_complete_weight.md) and the [B1_09 certificates](scratch/b1_09_weight_search.md). Four continuous candidates fail even with perfect arithmetic. At the recorded Ford–Maynard parameters, the denominator-90 admissible model has negative optimum. Relaxing the excluded singleton, pair and triple coefficients gives an optimistic margin of about 0.0591 on that lattice. The continuous optimum remains open.

Derive the joint truncation identity for these coefficients when the remaining cofactor is small, retaining signs and bounding the total loss. Look for a continuously admissible weight with the required sign on every residual composite and a strictly positive full integral. Check small cofactors, overlapping sectors, boundaries and points between lattice nodes. If the family fails, try to certify a continuous upper bound and specify exactly which weights it rules out.

## 2. Price the arithmetic for that same weight

Alongside the weight search, use [B1_10](scratch/b1_10_baker_harman_coverage.md) to map Baker–Harman Lemma 2 and the direct Robert–Sargos estimates onto its actual terms. Expand the full signed Buchstab identity, restore omitted least-prime cases, reconcile cutoffs and multiplicities, and cancel identical terms before charging any loss. Account for deeper crossings and unsupported regions. Record the hypotheses beside each estimate so the calculation can also identify which weights are viable.

The integration test is one explicit candidate with continuous margin $m>0$ and a **uniform total adverse error strictly below that same margin**, in common units $H/\log X$. Record the slack and the range. If the resulting theorem is eventual, derive a starting threshold and cover every earlier prime with a kernel-checked finite result, or record the precise coverage gap.

## 3. Give every remaining web lead a verdict

Use the [open-web inventory](scratch/andrica_web_strategy_hunt_2026-11-28.md) as the checklist. Include Li’s trilinear endpoint, Moreno Borrallo’s convergence and squared-Gram steps, Ross’s coupled phases, exceptional-character estimates, Hasse partners, large-prime-factor results, almost-all and random models, and Vega’s premise. Consult the cited primary sources and check for revisions or independent repairs where they could change a verdict. Reuse documented counterexamples. Reopen a spectral or local-divisibility route when a specific new input addresses its recorded obstruction. For each live proposal, identify and attempt the first missing estimate that would control one exceptional window.

## Verification and finish line

- For each new implication, state its exact hypotheses and conclusion. At Gate −1, check every hypothesis of the relevant countermodel and state the scope of any refutation.
- At Gate 0, test the unresolved predicate at prime starts in $[10^3,10^7]$ and at 7, 23, 113, 1327, 31397, 370261, 492113, 1357201 and 2010733. Record filters, eligible cases, failures, tolerances and reproduction commands. Distinguish finite evidence from uniform bounds.
- Work in `research/scratch/` under fresh track IDs. Promote only results meeting the repository gates. Verify Lean statements with `lake env lean` and `#print axioms`, lock promoted signatures, run `scripts/check.sh`, and commit each promoted wave. State RH and Dirichlet GRH assumptions wherever used.
- Continue after a route stalls. Finish with either an audited proof covering every prime or a ledger giving every inventoried route one of three verdicts. Identify the result proved and its assumptions, the precise scope of a refutation, or the exact lemma that remains open. Link evidence and record what was tried for each blocker. Update CURRENT, STRATEGY, WHITEBOARD and PROGRESS_LOG with the resulting priorities and the strongest surviving target.
