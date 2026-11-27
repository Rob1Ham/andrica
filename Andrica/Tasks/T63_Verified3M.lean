import Andrica.Verified2M

/-!
# Task `T63` — Three-Million (`3,000,000`) Contiguous Pratt Sparse Prime Ladder (`2,000,381 → 3,003,131`)

Isolated Neon proof task (`Andrica/Tasks/T63_Verified3M.lean`).
Read `Andrica/Verified2M.lean` first! Use the exact `10`-rung `private theorem` sub-chunk pattern
(`3` `private theorem`s + `1` public `theorem` per `40`-rung chunk) with `(by pratt_prime)` and
`(by norm_num1)` so every declaration stays far below `200,000` heartbeats with zero `maxHeartbeats`
overrides and zero `native_decide`!

Pre-verified `40`-rung descending chunk lists (`2000381 → 3003131`):
- Chunk 1 (`2000381 → 2114627`): `[2111737, 2108857, 2105969, 2103083, 2100193, 2097317, 2094439, 2091553, 2088683, 2085803, 2082917, 2080049, 2077189, 2074327, 2071453, 2068579, 2065711, 2062843, 2059979, 2057113, 2054257, 2051429, 2048569, 2045713, 2042863, 2040019, 2037169, 2034343, 2031493, 2028679, 2025833, 2022991, 2020153, 2017319, 2014487, 2011657, 2008823, 2006021, 2003201, 2000381]`
- Chunk 2 (`2114627 → 2232023`): `[2229043, 2226089, 2223119, 2220157, 2217181, 2214221, 2211281, 2208319, 2205353, 2202391, 2199433, 2196473, 2193523, 2190583, 2187629, 2184673, 2181737, 2178829, 2175889, 2172943, 2169997, 2167063, 2164121, 2161189, 2158259, 2155333, 2152433, 2149517, 2146589, 2143667, 2140781, 2137871, 2134949, 2132033, 2129123, 2126227, 2123327, 2120423, 2117513, 2114627]`
- Chunk 3 (`2232023 → 2352481`): `[2349433, 2346413, 2343361, 2340313, 2337271, 2334229, 2331191, 2328181, 2325149, 2322121, 2319077, 2316037, 2313007, 2309999, 2306981, 2303947, 2300927, 2297909, 2294891, 2291867, 2288843, 2285821, 2282807, 2279813, 2276809, 2273807, 2270803, 2267813, 2264809, 2261807, 2258821, 2255821, 2252821, 2249867, 2246903, 2243911, 2240941, 2237957, 2234993, 2232023]`
- Chunk 4 (`2352481 → 2476189`): `[2473063, 2469923, 2466787, 2463653, 2460527, 2457397, 2454281, 2451151, 2448049, 2444933, 2441819, 2438717, 2435633, 2432543, 2429437, 2426341, 2423233, 2420123, 2417033, 2413963, 2410867, 2407781, 2404687, 2401603, 2398523, 2395433, 2392373, 2389297, 2386211, 2383127, 2380043, 2376971, 2373907, 2370833, 2367767, 2364709, 2361649, 2358583, 2355539, 2352481]`
- Chunk 5 (`2476189 → 2603143`): `[2599931, 2596739, 2593561, 2590373, 2587159, 2583947, 2580749, 2577539, 2574337, 2571139, 2567941, 2564747, 2561551, 2558377, 2555197, 2552009, 2548817, 2545633, 2542453, 2539267, 2536099, 2532919, 2529749, 2526583, 2523419, 2520263, 2517103, 2513941, 2510803, 2507641, 2504479, 2501333, 2498183, 2495047, 2491903, 2488757, 2485607, 2482463, 2479327, 2476189]`
- Chunk 6 (`2603143 → 2733373`): `[2730071, 2726771, 2723473, 2720197, 2716927, 2713651, 2710363, 2707073, 2703787, 2700521, 2697241, 2693969, 2690689, 2687423, 2684179, 2680907, 2677643, 2674381, 2671121, 2667859, 2664601, 2661341, 2658107, 2654881, 2651629, 2648377, 2645129, 2641879, 2638633, 2635387, 2632153, 2628911, 2625671, 2622443, 2619223, 2615989, 2612759, 2609539, 2606353, 2603143]`
- Chunk 7 (`2733373 → 2866613`): `[2863229, 2859877, 2856521, 2853157, 2849783, 2846413, 2843059, 2839699, 2836369, 2833013, 2829653, 2826293, 2822933, 2819599, 2816269, 2812919, 2809567, 2806249, 2802901, 2799557, 2796229, 2792897, 2789593, 2786257, 2782939, 2779633, 2776309, 2773003, 2769677, 2766389, 2763071, 2759761, 2756459, 2753147, 2749849, 2746543, 2743259, 2739977, 2736673, 2733373]`
- Chunk 8 (`2866613 → 3003131`): `[2999677, 2996219, 2992777, 2989321, 2985901, 2982461, 2979023, 2975593, 2972171, 2968733, 2965289, 2961863, 2958427, 2955011, 2951579, 2948159, 2944727, 2941297, 2937881, 2934479, 2931067, 2927651, 2924237, 2920837, 2917433, 2914033, 2910641, 2907239, 2903837, 2900441, 2897053, 2893679, 2890301, 2886911, 2883541, 2880149, 2876761, 2873371, 2869987, 2866613]`

Do NOT edit any other file. Keep every public `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private theorem andricaAt_of_nthPrime_lt_2028679 {n : ℕ} (hn : nthPrime n < 2028679) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2025833, 2022991, 2020153, 2017319, 2014487, 2011657, 2008823, 2006021, 2003201, 2000381] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2000381

private theorem andricaAt_of_nthPrime_lt_2057113 {n : ℕ} (hn : nthPrime n < 2057113) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2054257, 2051429, 2048569, 2045713, 2042863, 2040019, 2037169, 2034343, 2031493, 2028679] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2028679

private theorem andricaAt_of_nthPrime_lt_2085803 {n : ℕ} (hn : nthPrime n < 2085803) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2082917, 2080049, 2077189, 2074327, 2071453, 2068579, 2065711, 2062843, 2059979, 2057113] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2057113

theorem andricaAt_of_nthPrime_lt_2114627 {n : ℕ} (hn : nthPrime n < 2114627) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2111737, 2108857, 2105969, 2103083, 2100193, 2097317, 2094439, 2091553, 2088683, 2085803] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2085803

private theorem andricaAt_of_nthPrime_lt_2143667 {n : ℕ} (hn : nthPrime n < 2143667) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2140781, 2137871, 2134949, 2132033, 2129123, 2126227, 2123327, 2120423, 2117513, 2114627] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2114627

private theorem andricaAt_of_nthPrime_lt_2172943 {n : ℕ} (hn : nthPrime n < 2172943) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2169997, 2167063, 2164121, 2161189, 2158259, 2155333, 2152433, 2149517, 2146589, 2143667] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2143667

private theorem andricaAt_of_nthPrime_lt_2202391 {n : ℕ} (hn : nthPrime n < 2202391) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2199433, 2196473, 2193523, 2190583, 2187629, 2184673, 2181737, 2178829, 2175889, 2172943] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2172943

theorem andricaAt_of_nthPrime_lt_2232023 {n : ℕ} (hn : nthPrime n < 2232023) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2229043, 2226089, 2223119, 2220157, 2217181, 2214221, 2211281, 2208319, 2205353, 2202391] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2202391

private theorem andricaAt_of_nthPrime_lt_2261807 {n : ℕ} (hn : nthPrime n < 2261807) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2258821, 2255821, 2252821, 2249867, 2246903, 2243911, 2240941, 2237957, 2234993, 2232023] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2232023

private theorem andricaAt_of_nthPrime_lt_2291867 {n : ℕ} (hn : nthPrime n < 2291867) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2288843, 2285821, 2282807, 2279813, 2276809, 2273807, 2270803, 2267813, 2264809, 2261807] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2261807

private theorem andricaAt_of_nthPrime_lt_2322121 {n : ℕ} (hn : nthPrime n < 2322121) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2319077, 2316037, 2313007, 2309999, 2306981, 2303947, 2300927, 2297909, 2294891, 2291867] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2291867

theorem andricaAt_of_nthPrime_lt_2352481 {n : ℕ} (hn : nthPrime n < 2352481) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2349433, 2346413, 2343361, 2340313, 2337271, 2334229, 2331191, 2328181, 2325149, 2322121] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2322121

private theorem andricaAt_of_nthPrime_lt_2383127 {n : ℕ} (hn : nthPrime n < 2383127) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2380043, 2376971, 2373907, 2370833, 2367767, 2364709, 2361649, 2358583, 2355539, 2352481] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2352481

private theorem andricaAt_of_nthPrime_lt_2413963 {n : ℕ} (hn : nthPrime n < 2413963) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2410867, 2407781, 2404687, 2401603, 2398523, 2395433, 2392373, 2389297, 2386211, 2383127] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2383127

private theorem andricaAt_of_nthPrime_lt_2444933 {n : ℕ} (hn : nthPrime n < 2444933) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2441819, 2438717, 2435633, 2432543, 2429437, 2426341, 2423233, 2420123, 2417033, 2413963] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2413963

theorem andricaAt_of_nthPrime_lt_2476189 {n : ℕ} (hn : nthPrime n < 2476189) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2473063, 2469923, 2466787, 2463653, 2460527, 2457397, 2454281, 2451151, 2448049, 2444933] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2444933

private theorem andricaAt_of_nthPrime_lt_2507641 {n : ℕ} (hn : nthPrime n < 2507641) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2504479, 2501333, 2498183, 2495047, 2491903, 2488757, 2485607, 2482463, 2479327, 2476189] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2476189

private theorem andricaAt_of_nthPrime_lt_2539267 {n : ℕ} (hn : nthPrime n < 2539267) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2536099, 2532919, 2529749, 2526583, 2523419, 2520263, 2517103, 2513941, 2510803, 2507641] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2507641

private theorem andricaAt_of_nthPrime_lt_2571139 {n : ℕ} (hn : nthPrime n < 2571139) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2567941, 2564747, 2561551, 2558377, 2555197, 2552009, 2548817, 2545633, 2542453, 2539267] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2539267

theorem andricaAt_of_nthPrime_lt_2603143 {n : ℕ} (hn : nthPrime n < 2603143) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2599931, 2596739, 2593561, 2590373, 2587159, 2583947, 2580749, 2577539, 2574337, 2571139] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2571139

private theorem andricaAt_of_nthPrime_lt_2635387 {n : ℕ} (hn : nthPrime n < 2635387) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2632153, 2628911, 2625671, 2622443, 2619223, 2615989, 2612759, 2609539, 2606353, 2603143] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2603143

private theorem andricaAt_of_nthPrime_lt_2667859 {n : ℕ} (hn : nthPrime n < 2667859) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2664601, 2661341, 2658107, 2654881, 2651629, 2648377, 2645129, 2641879, 2638633, 2635387] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2635387

private theorem andricaAt_of_nthPrime_lt_2700521 {n : ℕ} (hn : nthPrime n < 2700521) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2697241, 2693969, 2690689, 2687423, 2684179, 2680907, 2677643, 2674381, 2671121, 2667859] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2667859

theorem andricaAt_of_nthPrime_lt_2733373 {n : ℕ} (hn : nthPrime n < 2733373) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2730071, 2726771, 2723473, 2720197, 2716927, 2713651, 2710363, 2707073, 2703787, 2700521] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2700521

private theorem andricaAt_of_nthPrime_lt_2766389 {n : ℕ} (hn : nthPrime n < 2766389) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2763071, 2759761, 2756459, 2753147, 2749849, 2746543, 2743259, 2739977, 2736673, 2733373] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2733373

private theorem andricaAt_of_nthPrime_lt_2799557 {n : ℕ} (hn : nthPrime n < 2799557) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2796229, 2792897, 2789593, 2786257, 2782939, 2779633, 2776309, 2773003, 2769677, 2766389] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2766389

private theorem andricaAt_of_nthPrime_lt_2833013 {n : ℕ} (hn : nthPrime n < 2833013) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2829653, 2826293, 2822933, 2819599, 2816269, 2812919, 2809567, 2806249, 2802901, 2799557] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2799557

theorem andricaAt_of_nthPrime_lt_2866613 {n : ℕ} (hn : nthPrime n < 2866613) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2863229, 2859877, 2856521, 2853157, 2849783, 2846413, 2843059, 2839699, 2836369, 2833013] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2833013

private theorem andricaAt_of_nthPrime_lt_2900441 {n : ℕ} (hn : nthPrime n < 2900441) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2897053, 2893679, 2890301, 2886911, 2883541, 2880149, 2876761, 2873371, 2869987, 2866613] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2866613

private theorem andricaAt_of_nthPrime_lt_2934479 {n : ℕ} (hn : nthPrime n < 2934479) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2931067, 2927651, 2924237, 2920837, 2917433, 2914033, 2910641, 2907239, 2903837, 2900441] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2900441

private theorem andricaAt_of_nthPrime_lt_2968733 {n : ℕ} (hn : nthPrime n < 2968733) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2965289, 2961863, 2958427, 2955011, 2951579, 2948159, 2944727, 2941297, 2937881, 2934479] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2934479

theorem andricaAt_of_nthPrime_lt_3003131 {n : ℕ} (hn : nthPrime n < 3003131) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [2999677, 2996219, 2992777, 2989321, 2985901, 2982461, 2979023, 2975593, 2972171, 2968733] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_2968733

/-- **T63.1 (Three-Million `3,000,000` Contiguous Ladder Milestone)**: Kernel-verified (`proved`,
zero `native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime
`nthPrime n < 3000000` (covering all `216,816` primes below three million). -/
theorem andricaAt_of_nthPrime_lt_3000000 {n : ℕ} (hn : nthPrime n < 3000000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_3003131 (by omega)

end Andrica
