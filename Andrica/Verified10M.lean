import Andrica.Verified4M
import Andrica.Verified525M
import Andrica.Verified666M
import Andrica.Verified824M

/-!
# Task `T70` — Ten-Million (`10^7`) Parallel Pratt Sparse Prime Ladder Window (`8,244,707 → 10,000,733`)

Isolated Neon proof task (`Andrica/Tasks/T70_Verified10M.lean`).
Proves the contiguous Pratt sparse prime ladder window `8244707 ≤ nthPrime n < 10000733`
(`292` rungs) with `≤ 10`-rung `private theorem` segments, `(by pratt_prime)`,
and `(by norm_num1)` (zero `native_decide`, default `maxHeartbeats`).

Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_ge_8244707_lt_8302061 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8302061) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8296339, 8290591, 8284849, 8279113, 8273389, 8267647, 8261909, 8256173, 8250443, 8244707] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  intro hlt
  omega

private theorem andricaAt_of_ge_8244707_lt_8359633 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8359633) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8353861, 8348117, 8342357, 8336599, 8330837, 8325073, 8319319, 8313563, 8307809, 8302061] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8302061 hlo

private theorem andricaAt_of_ge_8244707_lt_8417377 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8417377) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8411597, 8405807, 8400031, 8394251, 8388473, 8382713, 8376931, 8371159, 8365403, 8359633] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8359633 hlo

theorem andricaAt_of_ge_8244707_lt_8457901 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8457901) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8452097, 8446303, 8440529, 8434733, 8428949, 8423167, 8417377] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8417377 hlo

private theorem andricaAt_of_ge_8244707_lt_8515993 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8515993) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8510167, 8504347, 8498527, 8492717, 8486917, 8481101, 8475289, 8469481, 8463673, 8457901] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8457901 hlo

private theorem andricaAt_of_ge_8244707_lt_8574277 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8574277) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8568433, 8562599, 8556761, 8550943, 8545109, 8539277, 8533457, 8527643, 8521819, 8515993] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8515993 hlo

private theorem andricaAt_of_ge_8244707_lt_8632777 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8632777) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8626927, 8621089, 8615231, 8609371, 8603521, 8597669, 8591813, 8585963, 8580113, 8574277] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8574277 hlo

theorem andricaAt_of_ge_8244707_lt_8673839 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8673839) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8667979, 8662109, 8656231, 8650361, 8644501, 8638633, 8632777] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8632777 hlo

private theorem andricaAt_of_ge_8244707_lt_8732639 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8732639) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8726737, 8720839, 8714963, 8709067, 8703181, 8697343, 8691469, 8685583, 8679709, 8673839] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8673839 hlo

private theorem andricaAt_of_ge_8244707_lt_8791697 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8791697) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8785783, 8779867, 8773951, 8768041, 8762129, 8756221, 8750321, 8744423, 8738539, 8732639] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8732639 hlo

private theorem andricaAt_of_ge_8244707_lt_8850869 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8850869) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8844929, 8838989, 8833063, 8827151, 8821291, 8815363, 8809439, 8803511, 8797597, 8791697] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8791697 hlo

theorem andricaAt_of_ge_8244707_lt_8892431 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8892431) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8886481, 8880533, 8874581, 8868631, 8862697, 8856787, 8850869] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8850869 hlo

private theorem andricaAt_of_ge_8244707_lt_8951959 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 8951959) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8946001, 8940053, 8934083, 8928151, 8922187, 8916239, 8910277, 8904317, 8898367, 8892431] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8892431 hlo

private theorem andricaAt_of_ge_8244707_lt_9011687 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9011687) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9005693, 8999707, 8993737, 8987753, 8981767, 8975783, 8969813, 8963891, 8957917, 8951959] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_8951959 hlo

private theorem andricaAt_of_ge_8244707_lt_9071603 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9071603) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9065591, 9059587, 9053599, 9047639, 9041633, 9035641, 9029651, 9023657, 9017681, 9011687] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9011687 hlo

theorem andricaAt_of_ge_8244707_lt_9113557 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9113557) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9107531, 9101539, 9095591, 9089573, 9083587, 9077599, 9071603] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9071603 hlo

private theorem andricaAt_of_ge_8244707_lt_9173867 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9173867) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9167827, 9161791, 9155759, 9149729, 9143689, 9137669, 9131641, 9125609, 9119587, 9113557] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9113557 hlo

private theorem andricaAt_of_ge_8244707_lt_9234367 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9234367) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9228311, 9222251, 9216191, 9210133, 9204077, 9198019, 9192013, 9185959, 9179909, 9173867] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9173867 hlo

private theorem andricaAt_of_ge_8244707_lt_9295021 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9295021) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9288949, 9282881, 9276821, 9270743, 9264683, 9258617, 9252547, 9246491, 9240433, 9234367] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9234367 hlo

theorem andricaAt_of_ge_8244707_lt_9337621 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9337621) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9331519, 9325427, 9319333, 9313253, 9307163, 9301081, 9295021] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9295021 hlo

private theorem andricaAt_of_ge_8244707_lt_9398579 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9398579) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9392459, 9386359, 9380249, 9374173, 9368081, 9361997, 9355903, 9349801, 9343723, 9337621] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9337621 hlo

private theorem andricaAt_of_ge_8244707_lt_9459809 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9459809) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9453677, 9447569, 9441433, 9435301, 9429193, 9423061, 9416941, 9410813, 9404699, 9398579] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9398579 hlo

private theorem andricaAt_of_ge_8244707_lt_9521231 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9521231) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9515069, 9508927, 9502769, 9496621, 9490477, 9484361, 9478211, 9472063, 9465931, 9459809] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9459809 hlo

theorem andricaAt_of_ge_8244707_lt_9564349 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9564349) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9558193, 9552029, 9545869, 9539701, 9533539, 9527393, 9521231] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9521231 hlo

private theorem andricaAt_of_ge_8244707_lt_9626087 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9626087) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9619903, 9613739, 9607547, 9601367, 9595219, 9589049, 9582871, 9576691, 9570523, 9564349] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9564349 hlo

private theorem andricaAt_of_ge_8244707_lt_9688031 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9688031) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9681829, 9675629, 9669433, 9663233, 9657047, 9650843, 9644669, 9638479, 9632279, 9626087] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9626087 hlo

private theorem andricaAt_of_ge_8244707_lt_9750193 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9750193) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9743963, 9737731, 9731509, 9725327, 9719113, 9712897, 9706681, 9700463, 9694249, 9688031] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9688031 hlo

theorem andricaAt_of_ge_8244707_lt_9793787 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9793787) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9787577, 9781379, 9775133, 9768901, 9762667, 9756431, 9750193] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9750193 hlo

private theorem andricaAt_of_ge_8244707_lt_9856283 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9856283) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9850013, 9843787, 9837521, 9831277, 9825037, 9818789, 9812533, 9806281, 9800027, 9793787] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9793787 hlo

private theorem andricaAt_of_ge_8244707_lt_9918959 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9918959) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9912689, 9906401, 9900139, 9893869, 9887599, 9881321, 9875071, 9868799, 9862537, 9856283] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9856283 hlo

private theorem andricaAt_of_ge_8244707_lt_9981809 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 9981809) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9975529, 9969233, 9962929, 9956641, 9950383, 9944093, 9937801, 9931517, 9925243, 9918959] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9918959 hlo

/-- **`T70.1` (`8,244,707 → 10,000,733` Pratt Sparse Prime Ladder Window)**: Kernel-verified (`proved`, zero `native_decide`) contiguous window covering `[8244707, 10000733)` in `292` rungs. -/
theorem andricaAt_of_ge_8244707_lt_10000733 {n : ℕ}
    (hlo : 8244707 ≤ nthPrime n) (hn : nthPrime n < 10000733) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [9994421, 9988109, 9981809] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_8244707_lt_9981809 hlo

theorem andricaAt_of_nthPrime_lt_10000733 {n : ℕ} (hn : nthPrime n < 10000733) : AndricaAt n := by
  rcases lt_or_ge (nthPrime n) 4003793 with h1 | h1
  · exact andricaAt_of_nthPrime_lt_4003793 h1
  · rcases lt_or_ge (nthPrime n) 5246789 with h2 | h2
    · exact andricaAt_of_ge_4003793_lt_5246789 h1 h2
    · rcases lt_or_ge (nthPrime n) 6663653 with h3 | h3
      · exact andricaAt_of_ge_5246789_lt_6663653 h2 h3
      · rcases lt_or_ge (nthPrime n) 8244707 with h4 | h4
        · exact andricaAt_of_ge_6663653_lt_8244707 h3 h4
        · exact andricaAt_of_ge_8244707_lt_10000733 h4 hn

/-- **T70.2 (Ten-Million `10,000,000` Contiguous Ladder Milestone)**: Kernel-verified (`proved`,
zero `native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime
`nthPrime n < 10000000` (covering all `664,579` primes below `10^7` in `3,187` total rungs). -/
theorem andricaAt_of_nthPrime_lt_10000000 {n : ℕ} (hn : nthPrime n < 10000000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_10000733 (by omega)

/-- **T70.3 (Exact Critical-Line Oscillation Equivalence Above `10,000,000`)**: Ten-million upgrade
combining `andricaAt_iff_shortIntervalThetaOscillation_lt` with `andricaAt_of_nthPrime_lt_10000000`. -/
theorem andricaConjecture_iff_theta_oscillation_ge_10000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 10000000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 10000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_10000000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

/-- **T70.4 (Binomial Smoothness Reformulation of Full `AndricaConjecture` Above `10,000,000`)**:
Ten-million upgrade combining `andricaAt_iff_exists_prime_dvd_andricaBinom` with
`andricaAt_of_nthPrime_lt_10000000`. -/
theorem andricaConjecture_iff_binomial_roughness_ge_10000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 10000000 ≤ nthPrime n →
        ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ q ∣ andricaBinom n := by
  constructor
  · intro h n _
    exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 10000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_10000000 hlt
    · exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mpr (h n hge)

end Andrica
