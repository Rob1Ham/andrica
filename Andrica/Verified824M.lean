import Andrica.Verified4M

/-!
# Task `T69` — 8.24-Million Parallel Pratt Sparse Prime Ladder Window (`6,663,653 → 8,244,707`)

Isolated Neon proof task (`Andrica/Tasks/T69_Verified824M.lean`).
Proves the contiguous Pratt sparse prime ladder window `6663653 ≤ nthPrime n < 8244707`
(`291` rungs) with `≤ 10`-rung `private theorem` segments, `(by pratt_prime)`,
and `(by norm_num1)` (zero `native_decide`, default `maxHeartbeats`).

Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_ge_6663653_lt_6715201 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 6715201) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6710029, 6704869, 6699727, 6694561, 6689429, 6684277, 6679121, 6673963, 6668807, 6663653] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  intro hlt
  omega

private theorem andricaAt_of_ge_6663653_lt_6766951 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 6766951) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6761759, 6756577, 6751399, 6746219, 6741037, 6735901, 6730727, 6725549, 6720377, 6715201] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_6715201 hlo

private theorem andricaAt_of_ge_6663653_lt_6818893 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 6818893) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6813683, 6808471, 6803287, 6798107, 6792901, 6787699, 6782509, 6777317, 6772133, 6766951] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_6766951 hlo

theorem andricaAt_of_ge_6663653_lt_6855353 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 6855353) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6850139, 6844913, 6839719, 6834511, 6829301, 6824101, 6818893] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_6818893 hlo

private theorem andricaAt_of_ge_6663653_lt_6907631 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 6907631) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6902393, 6897151, 6891917, 6886679, 6881461, 6876227, 6871003, 6865769, 6860573, 6855353] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_6855353 hlo

private theorem andricaAt_of_ge_6663653_lt_6960049 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 6960049) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [6954791, 6949529, 6944269, 6939029, 6933799, 6928541, 6923347, 6918103, 6912869, 6907631] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_6907631 hlo

private theorem andricaAt_of_ge_6663653_lt_7012697 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7012697) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7007411, 7002131, 6996851, 6991619, 6986341, 6981103, 6975841, 6970571, 6965317, 6960049] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_6960049 hlo

theorem andricaAt_of_ge_6663653_lt_7049701 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7049701) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7044413, 7039133, 7033853, 7028563, 7023271, 7017979, 7012697] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7012697 hlo

private theorem andricaAt_of_ge_6663653_lt_7102741 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7102741) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7097429, 7092109, 7086811, 7081499, 7076191, 7070879, 7065581, 7060279, 7055003, 7049701] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7049701 hlo

private theorem andricaAt_of_ge_6663653_lt_7155943 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7155943) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7150613, 7145291, 7139971, 7134661, 7129337, 7124023, 7118701, 7113383, 7108061, 7102741] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7102741 hlo

private theorem andricaAt_of_ge_6663653_lt_7209311 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7209311) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7203961, 7198613, 7193257, 7187933, 7182583, 7177273, 7171951, 7166609, 7161277, 7155943] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7155943 hlo

theorem andricaAt_of_ge_6663653_lt_7246763 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7246763) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7241393, 7236043, 7230731, 7225373, 7220033, 7214671, 7209311] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7209311 hlo

private theorem andricaAt_of_ge_6663653_lt_7300487 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7300487) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7295111, 7289731, 7284341, 7278961, 7273597, 7268213, 7262837, 7257463, 7252087, 7246763] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7246763 hlo

private theorem andricaAt_of_ge_6663653_lt_7354433 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7354433) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7349021, 7343617, 7338217, 7332821, 7327427, 7322033, 7316657, 7311259, 7305871, 7300487] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7300487 hlo

private theorem andricaAt_of_ge_6663653_lt_7408589 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7408589) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7403167, 7397749, 7392323, 7386901, 7381483, 7376069, 7370647, 7365247, 7359829, 7354433] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7354433 hlo

theorem andricaAt_of_ge_6663653_lt_7446631 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7446631) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7441183, 7435763, 7430333, 7424897, 7419457, 7414021, 7408589] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7408589 hlo

private theorem andricaAt_of_ge_6663653_lt_7501103 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7501103) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7495639, 7490209, 7484747, 7479299, 7473841, 7468403, 7462957, 7457503, 7452079, 7446631] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7446631 hlo

private theorem andricaAt_of_ge_6663653_lt_7555789 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7555789) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7550303, 7544819, 7539341, 7533859, 7528403, 7522927, 7517491, 7512019, 7506547, 7501103] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7501103 hlo

private theorem andricaAt_of_ge_6663653_lt_7610693 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7610693) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7605209, 7599707, 7594207, 7588709, 7583209, 7577723, 7572233, 7566749, 7561271, 7555789] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7555789 hlo

theorem andricaAt_of_ge_6663653_lt_7649209 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7649209) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7643687, 7638173, 7632701, 7627199, 7621687, 7616179, 7610693] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7610693 hlo

private theorem andricaAt_of_ge_6663653_lt_7704467 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7704467) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7698937, 7693403, 7687873, 7682341, 7676821, 7671289, 7665769, 7660243, 7654729, 7649209] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7649209 hlo

private theorem andricaAt_of_ge_6663653_lt_7759883 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7759883) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7754323, 7748779, 7743223, 7737671, 7732121, 7726571, 7721071, 7715551, 7710007, 7704467] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7704467 hlo

private theorem andricaAt_of_ge_6663653_lt_7815443 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7815443) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7809869, 7804297, 7798741, 7793171, 7787609, 7782037, 7776473, 7770953, 7765411, 7759883] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7759883 hlo

theorem andricaAt_of_ge_6663653_lt_7854533 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7854533) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7848943, 7843351, 7837763, 7832177, 7826603, 7821019, 7815443] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7815443 hlo

private theorem andricaAt_of_ge_6663653_lt_7910473 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7910473) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7904867, 7899253, 7893649, 7888039, 7882453, 7876859, 7871299, 7865707, 7860109, 7854533] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7854533 hlo

private theorem andricaAt_of_ge_6663653_lt_7966633 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 7966633) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [7961003, 7955377, 7949759, 7944149, 7938529, 7932923, 7927307, 7921691, 7916081, 7910473] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7910473 hlo

private theorem andricaAt_of_ge_6663653_lt_8023013 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 8023013) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8017357, 8011727, 8006083, 8000441, 7994803, 7989173, 7983541, 7977899, 7972271, 7966633] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_7966633 hlo

theorem andricaAt_of_ge_6663653_lt_8062603 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 8062603) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8056943, 8051279, 8045629, 8039971, 8034311, 8028653, 8023013] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_8023013 hlo

private theorem andricaAt_of_ge_6663653_lt_8119313 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 8119313) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8113643, 8107973, 8102291, 8096609, 8090933, 8085257, 8079581, 8073911, 8068241, 8062603] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_8062603 hlo

private theorem andricaAt_of_ge_6663653_lt_8176177 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 8176177) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8170511, 8164817, 8159117, 8153417, 8147717, 8142049, 8136367, 8130673, 8124983, 8119313] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_8119313 hlo

private theorem andricaAt_of_ge_6663653_lt_8233279 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 8233279) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8227573, 8221859, 8216161, 8210441, 8204719, 8199007, 8193307, 8187593, 8181889, 8176177] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_8176177 hlo

/-- **`T69.1` (`6,663,653 → 8,244,707` Pratt Sparse Prime Ladder Window)**: Kernel-verified (`proved`, zero `native_decide`) contiguous window covering `[6663653, 8244707)` in `291` rungs. -/
theorem andricaAt_of_ge_6663653_lt_8244707 {n : ℕ}
    (hlo : 6663653 ≤ nthPrime n) (hn : nthPrime n < 8244707) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [8239003, 8233279] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_6663653_lt_8233279 hlo

end Andrica
