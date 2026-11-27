import Andrica.Verified

/-!
# Task T25 — Contiguous `500,000` Sparse Prime Ladder Extension (`250,871 → 500,287`)

Extends our contiguous kernel-verified sparse prime ladder from `250,871` past `500,000`
(`500,287`, certifying the first `41,562` primes in `721` total rungs with zero `native_decide`).
-/

namespace Andrica

theorem andricaAt_of_nthPrime_lt_305219 {n : ℕ} (hn : nthPrime n < 305219) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [304127, 303029, 301949, 300869, 299777, 298693, 297607, 296519, 295433, 294347, 293263, 292181, 291101, 290023, 288947, 287887, 286831, 285781, 284731, 283669, 282617, 281563, 280507, 279451, 278413, 277363, 276319, 275269, 274223, 273181, 272141, 271109, 270073, 269041, 268013, 266993, 265961, 264949, 263927, 262901, 261881, 260861, 259841, 258847, 257837, 256831, 255841, 254831, 253823, 252829, 251861, 250871] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_250871

theorem andricaAt_of_nthPrime_lt_364883 {n : ℕ} (hn : nthPrime n < 364883) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [363677, 362473, 361271, 360071, 358879, 357703, 356509, 355321, 354139, 352951, 351773, 350593, 349411, 348241, 347063, 345889, 344719, 343559, 342389, 341233, 340079, 338927, 337781, 336631, 335477, 334349, 333197, 332053, 330917, 329789, 328651, 327511, 326369, 325231, 324097, 322963, 321833, 320713, 319601, 318473, 317363, 316243, 315127, 314021, 312937, 311821, 310711, 309599, 308507, 307399, 306301, 305219] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_305219

theorem andricaAt_of_nthPrime_lt_429889 {n : ℕ} (hn : nthPrime n < 429889) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [428579, 427309, 426011, 424729, 423439, 422141, 420859, 419597, 418303, 417019, 415729, 414451, 413167, 411883, 410629, 409351, 408077, 406811, 405541, 404273, 403003, 401743, 400481, 399227, 397973, 396713, 395459, 394211, 392963, 391711, 390463, 389219, 387977, 386747, 385519, 384289, 383051, 381817, 380591, 379369, 378151, 376933, 375707, 374483, 373273, 372067, 370883, 369673, 368471, 367277, 366077, 364883] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_364883

theorem andricaAt_of_nthPrime_lt_500287 {n : ℕ} (hn : nthPrime n < 500287) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [498881, 497479, 496079, 494699, 493301, 491899, 490519, 489127, 487733, 486341, 484951, 483577, 482189, 480803, 479419, 478039, 476659, 475301, 473929, 472561, 471193, 469823, 468463, 467101, 465743, 464383, 463033, 461717, 460403, 459047, 457697, 456353, 455011, 453671, 452329, 450991, 449653, 448321, 446983, 445657, 444349, 443041, 441713, 440389, 439063, 437753, 436439, 435131, 433817, 432503, 431191, 429889] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_429889

/-- **T25 (Track B — Half-Million `500,000` Contiguous Ladder Milestone)**: Kernel-verified
(`proved`, zero `native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime
`nthPrime n < 500000` (covering the first `41,562` primes in `721` rungs). -/
theorem andricaAt_of_nthPrime_lt_500000 {n : ℕ} (hn : nthPrime n < 500000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_500287 (by omega)

end Andrica
