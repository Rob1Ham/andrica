import Andrica.Verified4M

/-!
# Task `T67` — 5.25-Million Parallel Pratt Sparse Prime Ladder Window (`4,003,793 → 5,246,789`)

Isolated Neon proof task (`Andrica/Tasks/T67_Verified525M.lean`).
Proves the contiguous Pratt sparse prime ladder window `4003793 ≤ nthPrime n < 5246789`
(`291` rungs) with `≤ 10`-rung `private theorem` segments, `(by pratt_prime)`,
and `(by norm_num1)` (zero `native_decide`, default `maxHeartbeats`).

Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_ge_4003793_lt_4043687 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4043687) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4039681, 4035697, 4031719, 4027733, 4023731, 4019731, 4015741, 4011769, 4007777, 4003793] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  intro hlt
  omega

private theorem andricaAt_of_ge_4003793_lt_4083787 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4083787) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4079783, 4075759, 4071733, 4067717, 4063699, 4059683, 4055687, 4051709, 4047697, 4043687] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4043687 hlo

private theorem andricaAt_of_ge_4003793_lt_4124123 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4124123) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4120079, 4116041, 4111993, 4107953, 4103923, 4099897, 4095857, 4091833, 4087807, 4083787] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4083787 hlo

theorem andricaAt_of_ge_4003793_lt_4152377 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4152377) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4148321, 4144271, 4140217, 4136191, 4132159, 4128139, 4124123] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4124123 hlo

private theorem andricaAt_of_ge_4003793_lt_4193051 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4193051) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4188991, 4184909, 4180849, 4176773, 4172699, 4168627, 4164569, 4160509, 4156441, 4152377] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4152377 hlo

private theorem andricaAt_of_ge_4003793_lt_4233937 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4233937) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4229833, 4225729, 4221653, 4217561, 4213483, 4209389, 4205303, 4201217, 4197139, 4193051] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4193051 hlo

private theorem andricaAt_of_ge_4003793_lt_4275043 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4275043) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4270921, 4266797, 4262683, 4258567, 4254451, 4250353, 4246241, 4242137, 4238033, 4233937] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4233937 hlo

theorem andricaAt_of_ge_4003793_lt_4303891 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4303891) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4299761, 4295623, 4291499, 4287379, 4283261, 4279159, 4275043] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4275043 hlo

private theorem andricaAt_of_ge_4003793_lt_4345249 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4345249) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4341107, 4336987, 4332857, 4328711, 4324561, 4320419, 4316293, 4312157, 4308023, 4303891] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4303891 hlo

private theorem andricaAt_of_ge_4003793_lt_4386821 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4386821) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4382657, 4378481, 4374323, 4370159, 4366007, 4361837, 4357693, 4353539, 4349377, 4345249] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4345249 hlo

private theorem andricaAt_of_ge_4003793_lt_4428643 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4428643) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4424447, 4420249, 4416067, 4411877, 4407731, 4403543, 4399363, 4395179, 4391003, 4386821] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4386821 hlo

theorem andricaAt_of_ge_4003793_lt_4457987 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4457987) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4453781, 4449593, 4445393, 4441211, 4437011, 4432843, 4428643] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4428643 hlo

private theorem andricaAt_of_ge_4003793_lt_4500103 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4500103) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4495891, 4491679, 4487449, 4483249, 4479031, 4474807, 4470589, 4466401, 4462187, 4457987] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4457987 hlo

private theorem andricaAt_of_ge_4003793_lt_4542449 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4542449) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4538197, 4533961, 4529711, 4525463, 4521217, 4516991, 4512751, 4508549, 4504333, 4500103] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4500103 hlo

private theorem andricaAt_of_ge_4003793_lt_4585001 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4585001) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4580743, 4576487, 4572229, 4567967, 4563703, 4559441, 4555183, 4550933, 4546699, 4542449] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4542449 hlo

theorem andricaAt_of_ge_4003793_lt_4614839 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4614839) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4610581, 4606319, 4602041, 4597771, 4593499, 4589243, 4585001] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4585001 hlo

private theorem andricaAt_of_ge_4003793_lt_4657739 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4657739) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4653443, 4649137, 4644839, 4640543, 4636249, 4631987, 4627699, 4623413, 4619123, 4614839] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4614839 hlo

private theorem andricaAt_of_ge_4003793_lt_4700807 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4700807) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4696487, 4692173, 4687849, 4683527, 4679221, 4674947, 4670641, 4666327, 4662023, 4657739] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4657739 hlo

private theorem andricaAt_of_ge_4003793_lt_4744063 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4744063) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4739729, 4735387, 4731061, 4726747, 4722409, 4718071, 4713739, 4709429, 4705117, 4700807] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4700807 hlo

theorem andricaAt_of_ge_4003793_lt_4774489 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4774489) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4770127, 4765771, 4761413, 4757057, 4752739, 4748413, 4744063] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4744063 hlo

private theorem andricaAt_of_ge_4003793_lt_4818137 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4818137) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4813759, 4809383, 4805011, 4800641, 4796279, 4791911, 4787551, 4783187, 4778843, 4774489] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4774489 hlo

private theorem andricaAt_of_ge_4003793_lt_4861957 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4861957) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4857569, 4853183, 4848787, 4844419, 4840027, 4835647, 4831283, 4826897, 4822513, 4818137] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4818137 hlo

private theorem andricaAt_of_ge_4003793_lt_4905991 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4905991) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4901581, 4897199, 4892791, 4888379, 4883971, 4879571, 4875163, 4870763, 4866359, 4861957] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4861957 hlo

theorem andricaAt_of_ge_4003793_lt_4936909 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4936909) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4932497, 4928081, 4923671, 4919249, 4914829, 4910413, 4905991] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4905991 hlo

private theorem andricaAt_of_ge_4003793_lt_4981261 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 4981261) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [4976813, 4972379, 4967933, 4963487, 4959041, 4954597, 4950157, 4945741, 4941337, 4936909] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4936909 hlo

private theorem andricaAt_of_ge_4003793_lt_5025791 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5025791) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5021329, 5016863, 5012417, 5007949, 5003483, 4999031, 4994603, 4990157, 4985711, 4981261] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_4981261 hlo

private theorem andricaAt_of_ge_4003793_lt_5070551 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5070551) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5066081, 5061599, 5057111, 5052623, 5048149, 5043673, 5039197, 5034721, 5030257, 5025791] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_5025791 hlo

theorem andricaAt_of_ge_4003793_lt_5101969 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5101969) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5097461, 5092961, 5088467, 5083993, 5079511, 5075023, 5070551] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_5070551 hlo

private theorem andricaAt_of_ge_4003793_lt_5147059 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5147059) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5142539, 5138053, 5133529, 5129011, 5124499, 5119997, 5115493, 5110979, 5106473, 5101969] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_5101969 hlo

private theorem andricaAt_of_ge_4003793_lt_5192287 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5192287) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5187761, 5183221, 5178731, 5174189, 5169667, 5165137, 5160643, 5156111, 5151583, 5147059] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_5147059 hlo

private theorem andricaAt_of_ge_4003793_lt_5237651 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5237651) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5233091, 5228543, 5224001, 5219503, 5214961, 5210423, 5205913, 5201359, 5196817, 5192287] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_5192287 hlo

/-- **`T67.1` (`4,003,793 → 5,246,789` Pratt Sparse Prime Ladder Window)**: Kernel-verified (`proved`, zero `native_decide`) contiguous window covering `[4003793, 5246789)` in `291` rungs. -/
theorem andricaAt_of_ge_4003793_lt_5246789 {n : ℕ}
    (hlo : 4003793 ≤ nthPrime n) (hn : nthPrime n < 5246789) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5242217, 5237651] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_4003793_lt_5237651 hlo

end Andrica
