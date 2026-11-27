import Andrica.Verified3M

/-!
# Task `T64` — Four-Million (`3,003,131 → 4,003,793`) Parallel Pratt Sparse Prime Ladder Window

Isolated Neon proof task (`Andrica/Tasks/T64_Verified4M.lean`).
Read `Andrica/Verified2M.lean` first! Notice this module proves the contiguous window
`3003131 ≤ nthPrime n < 4003793` WITHOUT importing `T63` (base case `hn : nthPrime n < 3003131` is
immediately closed by `omega` against `hlo : 3003131 ≤ nthPrime n`!), so `T63` and `T64` compile 100%
in parallel! Split each chunk into `≤ 10`-rung `private theorem` helpers using `(by pratt_prime)` and
`(by norm_num1)` so every declaration stays far below `200,000` heartbeats!

Pre-verified descending chunk lists (`3003131 → 4003793`, `269` rungs):
- Chunk 1 (`3003131 → 3139231`, 39): `[3135709, 3132187, 3128693, 3125159, 3121627, 3118099, 3114607, 3111083, 3107581, 3104063, 3100549, 3097033, 3093527, 3090019, 3086549, 3083039, 3079543, 3076039, 3072541, 3069047, 3065549, 3062063, 3058579, 3055097, 3051623, 3048139, 3044663, 3041191, 3037711, 3034261, 3030803, 3027337, 3023861, 3020399, 3016927, 3013463, 3010013, 3006551, 3003131]`
- Chunk 2 (`3139231 → 3278389`, 39): `[3274771, 3271159, 3267569, 3263957, 3260347, 3256739, 3253177, 3249593, 3246007, 3242431, 3238867, 3235283, 3231689, 3228109, 3224537, 3220967, 3217421, 3213839, 3210257, 3206677, 3203099, 3199523, 3195961, 3192391, 3188833, 3185279, 3181733, 3178169, 3174607, 3171071, 3167519, 3163969, 3160427, 3156887, 3153361, 3149821, 3146279, 3142757, 3139231]`
- Chunk 3 (`3278389 → 3420581`, 39): `[3416891, 3413197, 3409529, 3405841, 3402173, 3398497, 3394813, 3391133, 3387473, 3383801, 3380137, 3376463, 3372799, 3369143, 3365491, 3361847, 3358213, 3354553, 3350911, 3347263, 3343607, 3339967, 3336323, 3332687, 3329041, 3325403, 3321781, 3318167, 3314527, 3310891, 3307267, 3303637, 3300029, 3296399, 3292787, 3289171, 3285593, 3281987, 3278389]`
- Chunk 4 (`3420581 → 3565819`, 39): `[3562051, 3558283, 3554527, 3550787, 3547039, 3543289, 3539533, 3535781, 3532033, 3528289, 3524537, 3520787, 3517037, 3513329, 3509591, 3505889, 3502159, 3498419, 3494693, 3490961, 3487229, 3483497, 3479789, 3476063, 3472349, 3468637, 3464917, 3461197, 3457481, 3453787, 3450091, 3446383, 3442717, 3439013, 3435331, 3431641, 3427967, 3424271, 3420581]`
- Chunk 5 (`3565819 → 3714133`, 39): `[3710281, 3706433, 3702593, 3698753, 3694913, 3691087, 3687251, 3683431, 3679601, 3675767, 3671939, 3668129, 3664343, 3660523, 3656707, 3652903, 3649097, 3645307, 3641509, 3637709, 3633907, 3630101, 3626309, 3622511, 3618709, 3614917, 3611119, 3607327, 3603563, 3599779, 3596003, 3592213, 3588427, 3584641, 3580861, 3577109, 3573341, 3569591, 3565819]`
- Chunk 6 (`3714133 → 3865529`, 39): `[3861607, 3857683, 3853763, 3849847, 3845939, 3842029, 3838139, 3834227, 3830317, 3826409, 3822509, 3818603, 3814721, 3810823, 3806927, 3803047, 3799171, 3795289, 3791419, 3787529, 3783649, 3779779, 3775897, 3772019, 3768139, 3764273, 3760411, 3756551, 3752681, 3748819, 3744953, 3741097, 3737233, 3733381, 3729521, 3725663, 3721813, 3717979, 3714133]`
- Chunk 7 (`3865529 → 4003793`, 35): `[3999803, 3995851, 3991891, 3987943, 3983989, 3980003, 3976019, 3972037, 3968077, 3964117, 3960137, 3956171, 3952199, 3948229, 3944257, 3940319, 3936353, 3932447, 3928493, 3924581, 3920629, 3916673, 3912721, 3908771, 3904829, 3900907, 3896969, 3893023, 3889079, 3885149, 3881221, 3877283, 3873391, 3869461, 3865529]`

Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_ge_3003131_lt_3037711 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3037711) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3034261, 3030803, 3027337, 3023861, 3020399, 3016927, 3013463, 3010013, 3006551, 3003131] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  intro hlt
  omega

private theorem andricaAt_of_ge_3003131_lt_3072541 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3072541) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3069047, 3065549, 3062063, 3058579, 3055097, 3051623, 3048139, 3044663, 3041191, 3037711] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3037711 hlo

private theorem andricaAt_of_ge_3003131_lt_3107581 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3107581) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3104063, 3100549, 3097033, 3093527, 3090019, 3086549, 3083039, 3079543, 3076039, 3072541] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3072541 hlo

theorem andricaAt_of_ge_3003131_lt_3139231 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3139231) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3135709, 3132187, 3128693, 3125159, 3121627, 3118099, 3114607, 3111083, 3107581] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3107581 hlo

private theorem andricaAt_of_ge_3003131_lt_3174607 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3174607) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3171071, 3167519, 3163969, 3160427, 3156887, 3153361, 3149821, 3146279, 3142757, 3139231] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3139231 hlo

private theorem andricaAt_of_ge_3003131_lt_3210257 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3210257) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3206677, 3203099, 3199523, 3195961, 3192391, 3188833, 3185279, 3181733, 3178169, 3174607] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3174607 hlo

private theorem andricaAt_of_ge_3003131_lt_3246007 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3246007) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3242431, 3238867, 3235283, 3231689, 3228109, 3224537, 3220967, 3217421, 3213839, 3210257] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3210257 hlo

theorem andricaAt_of_ge_3003131_lt_3278389 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3278389) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3274771, 3271159, 3267569, 3263957, 3260347, 3256739, 3253177, 3249593, 3246007] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3246007 hlo

private theorem andricaAt_of_ge_3003131_lt_3314527 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3314527) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3310891, 3307267, 3303637, 3300029, 3296399, 3292787, 3289171, 3285593, 3281987, 3278389] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3278389 hlo

private theorem andricaAt_of_ge_3003131_lt_3350911 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3350911) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3347263, 3343607, 3339967, 3336323, 3332687, 3329041, 3325403, 3321781, 3318167, 3314527] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3314527 hlo

private theorem andricaAt_of_ge_3003131_lt_3387473 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3387473) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3383801, 3380137, 3376463, 3372799, 3369143, 3365491, 3361847, 3358213, 3354553, 3350911] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3350911 hlo

theorem andricaAt_of_ge_3003131_lt_3420581 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3420581) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3416891, 3413197, 3409529, 3405841, 3402173, 3398497, 3394813, 3391133, 3387473] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3387473 hlo

private theorem andricaAt_of_ge_3003131_lt_3457481 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3457481) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3453787, 3450091, 3446383, 3442717, 3439013, 3435331, 3431641, 3427967, 3424271, 3420581] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3420581 hlo

private theorem andricaAt_of_ge_3003131_lt_3494693 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3494693) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3490961, 3487229, 3483497, 3479789, 3476063, 3472349, 3468637, 3464917, 3461197, 3457481] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3457481 hlo

private theorem andricaAt_of_ge_3003131_lt_3532033 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3532033) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3528289, 3524537, 3520787, 3517037, 3513329, 3509591, 3505889, 3502159, 3498419, 3494693] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3494693 hlo

theorem andricaAt_of_ge_3003131_lt_3565819 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3565819) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3562051, 3558283, 3554527, 3550787, 3547039, 3543289, 3539533, 3535781, 3532033] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3532033 hlo

private theorem andricaAt_of_ge_3003131_lt_3603563 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3603563) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3599779, 3596003, 3592213, 3588427, 3584641, 3580861, 3577109, 3573341, 3569591, 3565819] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3565819 hlo

private theorem andricaAt_of_ge_3003131_lt_3641509 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3641509) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3637709, 3633907, 3630101, 3626309, 3622511, 3618709, 3614917, 3611119, 3607327, 3603563] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3603563 hlo

private theorem andricaAt_of_ge_3003131_lt_3679601 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3679601) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3675767, 3671939, 3668129, 3664343, 3660523, 3656707, 3652903, 3649097, 3645307, 3641509] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3641509 hlo

theorem andricaAt_of_ge_3003131_lt_3714133 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3714133) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3710281, 3706433, 3702593, 3698753, 3694913, 3691087, 3687251, 3683431, 3679601] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3679601 hlo

private theorem andricaAt_of_ge_3003131_lt_3752681 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3752681) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3748819, 3744953, 3741097, 3737233, 3733381, 3729521, 3725663, 3721813, 3717979, 3714133] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3714133 hlo

private theorem andricaAt_of_ge_3003131_lt_3791419 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3791419) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3787529, 3783649, 3779779, 3775897, 3772019, 3768139, 3764273, 3760411, 3756551, 3752681] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3752681 hlo

private theorem andricaAt_of_ge_3003131_lt_3830317 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3830317) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3826409, 3822509, 3818603, 3814721, 3810823, 3806927, 3803047, 3799171, 3795289, 3791419] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3791419 hlo

theorem andricaAt_of_ge_3003131_lt_3865529 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3865529) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3861607, 3857683, 3853763, 3849847, 3845939, 3842029, 3838139, 3834227, 3830317] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3830317 hlo

private theorem andricaAt_of_ge_3003131_lt_3900907 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3900907) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3896969, 3893023, 3889079, 3885149, 3881221, 3877283, 3873391, 3869461, 3865529] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3865529 hlo

private theorem andricaAt_of_ge_3003131_lt_3936353 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3936353) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3932447, 3928493, 3924581, 3920629, 3916673, 3912721, 3908771, 3904829, 3900907] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3900907 hlo

private theorem andricaAt_of_ge_3003131_lt_3972037 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 3972037) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3968077, 3964117, 3960137, 3956171, 3952199, 3948229, 3944257, 3940319, 3936353] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3936353 hlo

/-- **T64.1 (`3,003,131 → 4,003,793` Pratt Sparse Prime Ladder Window)**: Kernel-verified (`proved`,
zero `native_decide`) contiguous window covering `[3003131, 4003793)` in `269` rungs. -/
theorem andricaAt_of_ge_3003131_lt_4003793 {n : ℕ}
    (hlo : 3003131 ≤ nthPrime n) (hn : nthPrime n < 4003793) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [3999803, 3995851, 3991891, 3987943, 3983989, 3980003, 3976019, 3972037] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_ge_3003131_lt_3972037 hlo

theorem andricaAt_of_nthPrime_lt_4003793 {n : ℕ} (hn : nthPrime n < 4003793) : AndricaAt n := by
  rcases lt_or_ge (nthPrime n) 3003131 with hlt | hge
  · exact andricaAt_of_nthPrime_lt_3003131 hlt
  · exact andricaAt_of_ge_3003131_lt_4003793 hge hn

/-- **T64.2 (Four-Million `4,000,000` Contiguous Ladder Milestone)**: Kernel-verified (`proved`,
zero `native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime
`nthPrime n < 4000000` (covering all `283,146` primes below four million in `2,021` total rungs). -/
theorem andricaAt_of_nthPrime_lt_4000000 {n : ℕ} (hn : nthPrime n < 4000000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_4003793 (by omega)

/-- **T64.3 (Exact Critical-Line Oscillation Equivalence Above `4,000,000`)**: Four-million upgrade
combining `andricaAt_iff_shortIntervalThetaOscillation_lt` with `andricaAt_of_nthPrime_lt_4000000`. -/
theorem andricaConjecture_iff_theta_oscillation_ge_4000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 4000000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 4000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_4000000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

/-- **T64.4 (Binomial Smoothness Reformulation of Full `AndricaConjecture` Above `4,000,000`)**:
Four-million upgrade combining `andricaAt_iff_exists_prime_dvd_andricaBinom` with
`andricaAt_of_nthPrime_lt_4000000`. -/
theorem andricaConjecture_iff_binomial_roughness_ge_4000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 4000000 ≤ nthPrime n →
        ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ q ∣ andricaBinom n := by
  constructor
  · intro h n _
    exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 4000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_4000000 hlt
    · exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mpr (h n hge)

end Andrica
