import Andrica.Verified

/-!
# Task T27 — Contiguous One-Million `1,000,000` Sparse Prime Ladder (`500,287 → 1,001,003`, `Milestone 1B`)

Extends our contiguous kernel-verified sparse prime ladder from `500,287` past `1,000,000`
(`1,001,003`, covering all `78,498` primes `< 10^6` in `1,016` total rungs with zero `native_decide`).
-/

namespace Andrica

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
