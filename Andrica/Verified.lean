import Andrica.Ladder
import Mathlib.Tactic.NormNum.Prime

/-!
# Track B — Kernel-Verified Sparse Prime Ladder Certifying `nthPrime n < 100,000`

Certifies `AndricaAt n` for all primes `nthPrime n < 100000` (in fact `< 100393`, covering the
first `9,595` primes) using only 327 prime-ladder steps across 6 shallow chunks (`proved` in
`research/Audit.lean` with ZERO `native_decide`).
-/

namespace Andrica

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

/-- **T05B (Track B)**: Kernel-verified Sparse Prime Ladder certifying Andrica's conjecture for
every prime `nthPrime n < 100000` (with zero `native_decide`). -/
theorem andricaAt_of_nthPrime_lt_100000 {n : ℕ} (hn : nthPrime n < 100000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_100393 (by omega)

/-! ### Wave 5 (`T21e`) — Contiguous Sparse Prime Ladder Extension `100,393 → 250,871` -/

theorem andricaAt_of_nthPrime_lt_142939 {n : ℕ} (hn : nthPrime n < 142939) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [142189, 141439, 140689, 139943, 139201, 138469, 137737, 136999, 136261, 135533, 134807, 134081, 133351, 132647, 131927, 131203, 130489, 129769, 129061, 128351, 127649, 126943, 126233, 125527, 124823, 124139, 123439, 122743, 122053, 121357, 120671, 119983, 119299, 118621, 117937, 117269, 116593, 115933, 115279, 114617, 113957, 113287, 112643, 111977, 111317, 110651, 109987, 109331, 108677, 108023, 107377, 106781, 106129, 105499, 104851, 104207, 103573, 102931, 102301, 101663, 101027, 100393] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_100393

theorem andricaAt_of_nthPrime_lt_193201 {n : ℕ} (hn : nthPrime n < 193201) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [192323, 191453, 190583, 189713, 188843, 187987, 187141, 186283, 185429, 184571, 183713, 182857, 182009, 181157, 180331, 179483, 178643, 177823, 176989, 176161, 175327, 174491, 173659, 172829, 172001, 171179, 170371, 169553, 168737, 167917, 167099, 166289, 165479, 164677, 163871, 163063, 162257, 161453, 160651, 159857, 159059, 158269, 157489, 156707, 155921, 155153, 154373, 153589, 152821, 152041, 151279, 150503, 149731, 148961, 148207, 147457, 146701, 145949, 145193, 144439, 143687, 142939] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_142939

theorem andricaAt_of_nthPrime_lt_250871 {n : ℕ} (hn : nthPrime n < 250871) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [249881, 248909, 247913, 246931, 245941, 244957, 243973, 242989, 242009, 241037, 240059, 239081, 238109, 237137, 236167, 235211, 234259, 233297, 232333, 231379, 230431, 229487, 228539, 227593, 226643, 225697, 224771, 223849, 222953, 222023, 221087, 220151, 219217, 218287, 217411, 216481, 215563, 214639, 213721, 212801, 211891, 211007, 210101, 209189, 208277, 207367, 206461, 205559, 204679, 203789, 202889, 202001, 201121, 200231, 199343, 198461, 197573, 196699, 195817, 194933, 194071, 193201] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_193201

/-- **T21e (Track B — `250,000` Contiguous Ladder Milestone)**: Kernel-verified (`proved`, zero
`native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime `nthPrime n < 250000`
(covering the first `22,044` primes in `513` rungs). -/
theorem andricaAt_of_nthPrime_lt_250000 {n : ℕ} (hn : nthPrime n < 250000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_250871 (by omega)

/-! ### Wave 6 (`T25`) — Contiguous Half-Million Sparse Prime Ladder `250,871 → 500,287` -/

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

theorem andricaAt_of_nthPrime_lt_572941 {n : ℕ} (hn : nthPrime n < 572941) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [571433, 569939, 568441, 566939, 565441, 563947, 562459, 560977, 559483, 558007, 556519, 555029, 553543, 552059, 550577, 549121, 547643, 546173, 544699, 543241, 541777, 540307, 538841, 537403, 535943, 534491, 533033, 531589, 530143, 528691, 527251, 525817, 524389, 522947, 521503, 520073, 518657, 517249, 515813, 514399, 512977, 511549, 510127, 508709, 507289, 505877, 504479, 503077, 501701, 500287] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_500287

theorem andricaAt_of_nthPrime_lt_650627 {n : ℕ} (hn : nthPrime n < 650627) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [649039, 647441, 645833, 644227, 642623, 641051, 639451, 637883, 636301, 634717, 633133, 631559, 629977, 628399, 626833, 625253, 623681, 622103, 620531, 618971, 617401, 615833, 614297, 612751, 611189, 609641, 608089, 606539, 604997, 603443, 601903, 600361, 598817, 597271, 595741, 594227, 592693, 591163, 589643, 588121, 586589, 585061, 583537, 582011, 580487, 578971, 577457, 575941, 574439, 572941] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_572941

theorem andricaAt_of_nthPrime_lt_733277 {n : ℕ} (hn : nthPrime n < 733277) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [731567, 729877, 728191, 726497, 724813, 723133, 721451, 719779, 718093, 716413, 714751, 713077, 711409, 709729, 708053, 706373, 704713, 703039, 701401, 699733, 698083, 696427, 694763, 693097, 691433, 689771, 688111, 686453, 684799, 683149, 681497, 679859, 678217, 676573, 674929, 673291, 671651, 670039, 668407, 666773, 665141, 663517, 661897, 660281, 658663, 657049, 655439, 653831, 652241, 650627] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_650627

theorem andricaAt_of_nthPrime_lt_820909 {n : ℕ} (hn : nthPrime n < 820909) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [819101, 817321, 815519, 813721, 811933, 810137, 808343, 806549, 804767, 802987, 801197, 799427, 797647, 795871, 794089, 792317, 790547, 788789, 787021, 785249, 783487, 781733, 779971, 778213, 776453, 774703, 772963, 771209, 769459, 767707, 765971, 764233, 762499, 760783, 759047, 757307, 755569, 753839, 752111, 750383, 748669, 746957, 745231, 743507, 741809, 740099, 738391, 736679, 734971, 733277] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_733277

theorem andricaAt_of_nthPrime_lt_913417 {n : ℕ} (hn : nthPrime n < 913417) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [911507, 909599, 907703, 905803, 903913, 902017, 900121, 898231, 896341, 894451, 892609, 890737, 888871, 886999, 885133, 883279, 881417, 879553, 877699, 875851, 874009, 872149, 870283, 868423, 866581, 864737, 862879, 861043, 859189, 857357, 855511, 853669, 851831, 849991, 848149, 846323, 844489, 842657, 840859, 839029, 837203, 835399, 833593, 831769, 829949, 828133, 826339, 824531, 822721, 820909] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_820909

theorem andricaAt_of_nthPrime_lt_1001003 {n : ℕ} (hn : nthPrime n < 1001003) : AndricaAt n := by
  revert hn
  open Lean Elab Tactic in
  run_tac do
    for i in [999007, 997019, 995023, 993049, 991057, 989071, 987083, 985097, 983119, 981139, 979163, 977191, 975217, 973279, 971309, 969359, 967397, 965453, 963499, 961567, 959617, 957659, 955729, 953791, 951851, 949903, 947963, 946021, 944077, 942169, 940229, 938293, 936361, 934441, 932513, 930583, 928661, 926747, 924841, 922931, 921031, 919129, 917219, 915311, 913417] do
      let i : Term := quote i
      evalTactic <| ←
        `(tactic| refine andricaAt_below_step (q := $i) (by norm_num1) (by norm_num1) ?_)
  exact andricaAt_of_nthPrime_lt_913417

/-- **T27 (Track B — One-Million `1,000,000` Contiguous Ladder Milestone)**: Kernel-verified
(`proved`, zero `native_decide`) Sparse Prime Ladder certifying `AndricaAt n` for every prime
`nthPrime n < 1000000` (covering all `78,498` primes below one million in `1,016` rungs). -/
theorem andricaAt_of_nthPrime_lt_1000000 {n : ℕ} (hn : nthPrime n < 1000000) :
    AndricaAt n :=
  andricaAt_of_nthPrime_lt_1001003 (by omega)

end Andrica
