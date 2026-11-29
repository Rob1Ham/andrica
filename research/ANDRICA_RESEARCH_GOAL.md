# Standing goal for Andrica research

Resolve Andrica’s conjecture in either direction. Pursue an unconditional, kernel-checked proof of AndricaConjecture covering every prime index, or a kernel-checked refutation from an actual violating pair of consecutive primes. An eventual proof must cover the finite range below its onset. Keep the goal active across intermediate theorems, failed approaches and completed research waves.

## Run each research wave

1. Read research/CURRENT.md, then research/STRATEGY.md and the relevant entries in research/WHITEBOARD.md and research/PROGRESS_LOG.md. Resume from the latest verified result. Check earlier failed attempts before spending another wave on the same premise.
2. Compare the best proof attempt with the best counterexample attempt. Choose the one whose next feasible test would most change what we know about an isolated worst gap. Write down the exact claim, its assumptions, what evidence would defeat it, and what success would enable. Let the evidence determine the time spent on each side.
3. Execute the test. For a proof, identify the new arithmetic input and test the unresolved estimate itself under Gate −1 and Gate 0. For a disproof, target genuine prime starts or a construction with a provable bound on the start’s height. For a candidate pair \(p<q\), certify primality, exclude every intervening prime and check \((q-p-1)^2\ge4p\) in exact integer arithmetic. An abstract countermodel can retire a proof method. A finite search can certify the range it actually covered.
4. Record the outcome, assumptions, numerical scope, reproducible evidence and remaining gap in the existing research ledger. State what changed and whether to continue, switch or reopen a track. Update the live state for the next wave. Apply the repository’s rules for Lean verification, axiom checks and promotion. Label RH/GRH dependencies explicitly.
5. Start the next wave autonomously. If the current shortlist is exhausted, examine a different mechanism, revisit a primary source for a missing input, or pursue an independently valuable milestone that narrows the possible exceptions. A routine track change needs no user decision.

## Decide when to switch

Switch immediately when a valid countermodel satisfies every proposed hypothesis and violates the conclusion, or when a certified bound makes the required margin unattainable for that method. Park the precise claim and give the condition that would reopen it.

At every other checkpoint, compare the last result with the size and kind of improvement still required. As a default, switch after two consecutive waves that leave the same bottleneck unless a specific new input makes the next attempt materially different. Examples of diminishing returns include tuning a constant while the same bad window survives, scanning more cases already covered, or rewriting a sufficient condition without gaining control of its hard term. Continue when a wave removes an obstruction, proves a bound relevant to the worst case, or yields a discriminating experiment. Reopen a parked track when a new theorem, construction or observation changes the recorded reason it stalled.

## Starting position

At B1_26, the first proof test is to distinguish prime cofactor indices from products of two primes at the same starting prime, with the other rough indices charged in the same estimate. The existing reweighting on actual prime locations is its adversarial test. On the counterexample side, assess whether a proposed long composite run can occur at a genuine prime start small enough for that run to violate Andrica. Quantify the length required at its actual height before scaling a search. Reassess both leads against the live ledger on resume. [B1_26 proof and model](scratch/b1_26_divisor_balance.md)
