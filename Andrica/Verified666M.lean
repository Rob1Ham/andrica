import Andrica.Verified4M

/-!
# Task `T68` — 6.66-Million Parallel Pratt Sparse Prime Ladder Window (`5,246,789 → 6,663,653`)

Isolated Neon proof task (`Andrica/Tasks/T68_Verified666M.lean`).
Proves the contiguous Pratt sparse prime ladder window `5246789 ≤ nthPrime n < 6663653`
(`292` rungs) with `≤ 10`-rung `private theorem` segments, `(by pratt_prime)`,
and `(by norm_num1)` (zero `native_decide`, default `maxHeartbeats`).

Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_ge_5246789_lt_5292523 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5292523) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5287943, 5283359, 5278787, 5274221, 5269639, 5265067, 5260487, 5255911, 5251361, 5246789] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  intro hlt
  omega

private theorem andricaAt_of_ge_5246789_lt_5338447 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5338447) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5333837, 5329237, 5324639, 5320039, 5315449, 5310863, 5306293, 5301697, 5297113, 5292523] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5292523 hlo

private theorem andricaAt_of_ge_5246789_lt_5384557 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5384557) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5379929, 5375299, 5370689, 5366063, 5361463, 5356849, 5352239, 5347637, 5343029, 5338447] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5338447 hlo

theorem andricaAt_of_ge_5246789_lt_5416949 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5416949) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5412331, 5407693, 5403061, 5398447, 5393819, 5389183, 5384557] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5384557 hlo

private theorem andricaAt_of_ge_5246789_lt_5463439 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5463439) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5458793, 5454131, 5449489, 5444843, 5440189, 5435543, 5430889, 5426237, 5421587, 5416949] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5416949 hlo

private theorem andricaAt_of_ge_5246789_lt_5510101 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5510101) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5505427, 5500757, 5496089, 5491439, 5486773, 5482097, 5477429, 5472769, 5468107, 5463439] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5463439 hlo

private theorem andricaAt_of_ge_5246789_lt_5556931 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5556931) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5552233, 5547547, 5542853, 5538167, 5533471, 5528779, 5524093, 5519453, 5514781, 5510101] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5510101 hlo

theorem andricaAt_of_ge_5246789_lt_5589833 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5589833) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5585123, 5580409, 5575723, 5571031, 5566343, 5561639, 5556931] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5556931 hlo

private theorem andricaAt_of_ge_5246789_lt_5637041 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5637041) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5632301, 5627579, 5622857, 5618131, 5613407, 5608699, 5603971, 5599249, 5594527, 5589833] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5589833 hlo

private theorem andricaAt_of_ge_5246789_lt_5684479 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5684479) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5679721, 5674969, 5670229, 5665483, 5660749, 5656003, 5651263, 5646521, 5641781, 5637041] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5637041 hlo

private theorem andricaAt_of_ge_5246789_lt_5732113 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5732113) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5727349, 5722573, 5717809, 5713049, 5708279, 5703521, 5698753, 5693999, 5689241, 5684479] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5684479 hlo

theorem andricaAt_of_ge_5246789_lt_5765503 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5765503) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5760719, 5755933, 5751157, 5746397, 5741621, 5736881, 5732113] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5732113 hlo

private theorem andricaAt_of_ge_5246789_lt_5813443 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5813443) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5808631, 5803823, 5799019, 5794231, 5789437, 5784637, 5779867, 5775067, 5770291, 5765503] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5765503 hlo

private theorem andricaAt_of_ge_5246789_lt_5861623 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5861623) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5856797, 5851969, 5847143, 5842327, 5837501, 5832679, 5827873, 5823073, 5818259, 5813443] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5813443 hlo

private theorem andricaAt_of_ge_5246789_lt_5909927 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5909927) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5905099, 5900263, 5895427, 5890583, 5885743, 5880923, 5876089, 5871259, 5866457, 5861623] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5861623 hlo

theorem andricaAt_of_ge_5246789_lt_5943887 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5943887) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5939023, 5934163, 5929327, 5924467, 5919611, 5914763, 5909927] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5909927 hlo

private theorem andricaAt_of_ge_5246789_lt_5992603 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 5992603) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [5987719, 5982841, 5977963, 5973083, 5968217, 5963341, 5958473, 5953603, 5948753, 5943887] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5943887 hlo

private theorem andricaAt_of_ge_5246789_lt_6041401 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6041401) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6036497, 6031637, 6026753, 6021907, 6017009, 6012121, 6007247, 6002371, 5997487, 5992603] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_5992603 hlo

private theorem andricaAt_of_ge_5246789_lt_6090349 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6090349) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6085441, 6080609, 6075697, 6070777, 6065869, 6060961, 6056059, 6051187, 6046283, 6041401] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6041401 hlo

theorem andricaAt_of_ge_5246789_lt_6124753 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6124753) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6119851, 6114929, 6110011, 6105101, 6100189, 6095263, 6090349] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6090349 hlo

private theorem andricaAt_of_ge_5246789_lt_6174151 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6174151) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6169201, 6164267, 6159323, 6154381, 6149443, 6144499, 6139559, 6134617, 6129677, 6124753] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6124753 hlo

private theorem andricaAt_of_ge_5246789_lt_6223739 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6223739) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6218759, 6213827, 6208861, 6203887, 6198919, 6193991, 6189031, 6184067, 6179113, 6174151] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6174151 hlo

private theorem andricaAt_of_ge_5246789_lt_6273523 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6273523) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6268523, 6263573, 6258583, 6253633, 6248653, 6243667, 6238679, 6233699, 6228721, 6223739] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6223739 hlo

theorem andricaAt_of_ge_5246789_lt_6308501 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6308501) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6303487, 6298477, 6293479, 6288511, 6283507, 6278521, 6273523] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6273523 hlo

private theorem andricaAt_of_ge_5246789_lt_6358621 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6358621) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6353591, 6348569, 6343553, 6338551, 6333559, 6328541, 6323519, 6318511, 6313513, 6308501] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6308501 hlo

private theorem andricaAt_of_ge_5246789_lt_6408953 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6408953) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6403907, 6398867, 6393817, 6388783, 6383749, 6378721, 6373687, 6368647, 6363653, 6358621] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6358621 hlo

private theorem andricaAt_of_ge_5246789_lt_6459457 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6459457) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6454411, 6449363, 6444337, 6439273, 6434209, 6429151, 6424091, 6419033, 6413983, 6408953] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6408953 hlo

theorem andricaAt_of_ge_5246789_lt_6494959 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6494959) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6489883, 6484801, 6479729, 6474659, 6469579, 6464533, 6459457] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6459457 hlo

private theorem andricaAt_of_ge_5246789_lt_6545827 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6545827) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6540719, 6535619, 6530519, 6525457, 6520387, 6515303, 6510211, 6505117, 6500029, 6494959] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6494959 hlo

private theorem andricaAt_of_ge_5246789_lt_6596903 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6596903) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6591779, 6586661, 6581557, 6576439, 6571337, 6566251, 6561151, 6556037, 6550927, 6545827] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6545827 hlo

private theorem andricaAt_of_ge_5246789_lt_6648203 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6648203) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6643097, 6637957, 6632819, 6627679, 6622541, 6617407, 6612271, 6607151, 6602027, 6596903] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6596903 hlo

/-- **`T68.1` (`5,246,789 → 6,663,653` Pratt Sparse Prime Ladder Window)**: Kernel-verified (`proved`, zero `native_decide`) contiguous window covering `[5246789, 6663653)` in `292` rungs. -/
theorem andricaAt_of_ge_5246789_lt_6663653 {n : ℕ}
    (hlo : 5246789 ≤ nthPrime n) (hn : nthPrime n < 6663653) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6658501, 6653351, 6648203] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_5246789_lt_6648203 hlo

end Andrica
