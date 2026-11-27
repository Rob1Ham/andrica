import Andrica.Ladder
import Mathlib.Tactic.NormNum.Prime

/-!
# Task T05B (Track B): Kernel-Verified Sparse Prime Ladder up to 100,000

**Assigned File**: `Andrica/Tasks/T05B_Verified100k.lean`
Certifies `AndricaAt n` for all primes `nthPrime n < 100000` (in fact `< 100393`) using
only 327 prime-ladder steps across 6 shallow chunks (`proved`, ZERO `native_decide`).

Instructions for Neon Prover T05B:
- Complete/verify the `run_tac` proofs (modeled on `Mathlib/NumberTheory/Bertrand.lean:235-241`)
  and `andricaAt_of_nthPrime_lt_100000_task` so `lake lean Andrica/Tasks/T05B_Verified100k.lean`
  exits 0 with zero `sorry`s and zero `native_decide`.
-/

namespace Andrica.Tasks.T05B

open Andrica

theorem andricaAt_of_nthPrime_lt_2633 {n : ℕ} (hn : nthPrime n < 2633) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2543, 2447, 2357, 2273, 2179, 2089, 1999, 1913, 1831, 1747, 1669, 1601, 1523, 1447, 1373, 1301, 1231, 1163, 1097, 1033, 971, 911, 853, 797, 743, 691, 641, 593, 547, 503, 463, 421, 389, 353, 317, 283, 257, 227, 199, 173, 151, 131, 113, 101, 83, 67, 53, 43, 31, 23, 19, 13, 7, 5, 2] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact fun h2 => absurd h2 (not_lt.mpr (two_le_nthPrime n))

theorem andricaAt_of_nthPrime_lt_10789 {n : ℕ} (hn : nthPrime n < 10789) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [10589, 10391, 10193, 10009, 9817, 9623, 9431, 9239, 9049, 8867, 8681, 8501, 8329, 8171, 7993, 7823, 7649, 7489, 7321, 7159, 7001, 6841, 6679, 6521, 6361, 6203, 6047, 5897, 5749, 5623, 5483, 5351, 5227, 5087, 4951, 4813, 4679, 4549, 4423, 4297, 4177, 4049, 3923, 3803, 3691, 3571, 3457, 3343, 3229, 3137, 3041, 2939, 2833, 2731, 2633] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2633

theorem andricaAt_of_nthPrime_lt_24749 {n : ℕ} (hn : nthPrime n < 24749) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [24443, 24137, 23833, 23549, 23251, 22963, 22669, 22369, 22079, 21787, 21503, 21211, 20929, 20641, 20369, 20101, 19819, 19543, 19273, 19001, 18731, 18461, 18191, 17923, 17657, 17393, 17137, 16889, 16633, 16381, 16127, 15877, 15629, 15383, 15139, 14897, 14669, 14431, 14197, 13963, 13729, 13513, 13291, 13063, 12853, 12659, 12437, 12227, 12011, 11813, 11597, 11399, 11197, 10993, 10789] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_10789

theorem andricaAt_of_nthPrime_lt_44711 {n : ℕ} (hn : nthPrime n < 44711) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [44293, 43891, 43481, 43067, 42667, 42257, 41851, 41443, 41039, 40639, 40241, 39841, 39443, 39047, 38653, 38273, 37889, 37507, 37123, 36749, 36373, 35993, 35617, 35257, 34883, 34519, 34159, 33791, 33427, 33073, 32719, 32381, 32029, 31687, 31333, 30983, 30637, 30293, 29947, 29611, 29269, 28933, 28607, 28277, 27943, 27611, 27283, 26959, 26641, 26321, 25999, 25679, 25373, 25057, 24749] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_24749

theorem andricaAt_of_nthPrime_lt_70537 {n : ℕ} (hn : nthPrime n < 70537) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [70009, 69481, 68963, 68449, 67943, 67433, 66923, 66413, 65899, 65407, 64901, 64403, 63901, 63397, 62897, 62401, 61909, 61417, 60923, 60443, 59957, 59473, 58991, 58511, 58049, 57571, 57107, 56633, 56179, 55717, 55249, 54787, 54331, 53881, 53419, 52973, 52517, 52067, 51613, 51169, 50723, 50291, 49853, 49411, 48973, 48541, 48109, 47681, 47251, 46829, 46399, 45979, 45553, 45131, 44711] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_44711

theorem andricaAt_of_nthPrime_lt_100393 {n : ℕ} (hn : nthPrime n < 100393) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [99761, 99133, 98507, 97883, 97283, 96661, 96043, 95429, 94823, 94219, 93607, 93001, 92419, 91823, 91229, 90631, 90031, 89449, 88853, 88261, 87671, 87083, 86509, 85933, 85381, 84809, 84229, 83653, 83077, 82507, 81943, 81373, 80819, 80263, 79699, 79159, 78607, 78059, 77513, 76963, 76423, 75883, 75337, 74797, 74257, 73721, 73181, 72647, 72109, 71597, 71069, 70537] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_70537

theorem andricaAt_of_nthPrime_lt_100000_task {n : ℕ} (hn : nthPrime n < 100000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_100393 (by omega)

end Andrica.Tasks.T05B
