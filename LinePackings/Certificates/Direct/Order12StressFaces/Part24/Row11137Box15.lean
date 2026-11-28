module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11137_15_start : Option (Grid 12) := box11137_15_startRows.map Grid.ofRows
private theorem box11137_15_start_eq : (some (angleStart row11137Pattern row11137Cuts (209329421742506, 209698857649439))) = box11137_15_start := by decide +kernel

private def box11137_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_start.bind (run row11137Orientation.signs 9 0xb3a793a753a7ba7582a4b38493846384a083))).map Grid.toRows)
private def box11137_15_gram0_run0 : Option (Grid 12) := box11137_15_gram0_run0Rows.map Grid.ofRows
private theorem box11137_15_gram0_run0_eq : (box11137_15_start.bind (run row11137Orientation.signs 9 0xb3a793a753a7ba7582a4b38493846384a083)) = box11137_15_gram0_run0 := by decide +kernel

private theorem box11137_15_gram0_run : box11137_15_start.bind (run row11137Orientation.signs 9 0xb3a793a753a7ba7582a4b38493846384a083) = box11137_15_gram0_run0 :=
  box11137_15_gram0_run0_eq

private def box11137_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram0_run0 0 0 1 10 (103663212319742) false).map Grid.toRows)
private def box11137_15_gram0_left : Option (Grid 12) := box11137_15_gram0_leftRows.map Grid.ofRows
private theorem box11137_15_gram0_left_eq : splitChild? row11137Orientation.signs box11137_15_gram0_run0 0 0 1 10 (103663212319742) false = box11137_15_gram0_left := by decide +kernel

private def box11137_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram0_run0 0 0 1 10 (103663212319742) true).map Grid.toRows)
private def box11137_15_gram0_right : Option (Grid 12) := box11137_15_gram0_rightRows.map Grid.ofRows
private theorem box11137_15_gram0_right_eq : splitChild? row11137Orientation.signs box11137_15_gram0_run0 0 0 1 10 (103663212319742) true = box11137_15_gram0_right := by decide +kernel

private theorem box11137_15_gram1_run : box11137_15_gram0_left.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram0_left :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram0_left

private def box11137_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram0_left 0 0 1 10 (76521346270089) false).map Grid.toRows)
private def box11137_15_gram1_left : Option (Grid 12) := box11137_15_gram1_leftRows.map Grid.ofRows
private theorem box11137_15_gram1_left_eq : splitChild? row11137Orientation.signs box11137_15_gram0_left 0 0 1 10 (76521346270089) false = box11137_15_gram1_left := by decide +kernel

private def box11137_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram0_left 0 0 1 10 (76521346270089) true).map Grid.toRows)
private def box11137_15_gram1_right : Option (Grid 12) := box11137_15_gram1_rightRows.map Grid.ofRows
private theorem box11137_15_gram1_right_eq : splitChild? row11137Orientation.signs box11137_15_gram0_left 0 0 1 10 (76521346270089) true = box11137_15_gram1_right := by decide +kernel

private def box11137_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram1_left.bind (run row11137Orientation.signs 6 0xa63163a761a4a164a671a641))).map Grid.toRows)
private def box11137_15_gram2_run0 : Option (Grid 12) := box11137_15_gram2_run0Rows.map Grid.ofRows
private theorem box11137_15_gram2_run0_eq : (box11137_15_gram1_left.bind (run row11137Orientation.signs 6 0xa63163a761a4a164a671a641)) = box11137_15_gram2_run0 := by decide +kernel

private theorem box11137_15_gram2_run : box11137_15_gram1_left.bind (run row11137Orientation.signs 6 0xa63163a761a4a164a671a641) = box11137_15_gram2_run0 :=
  box11137_15_gram2_run0_eq

def box11137_15_gram2 : Tree 12 := .close 6 0xa63163a761a4a164a671a641
private theorem box11137_15_gram2_checked : box11137_15_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram2_run (by decide +kernel)

private def box11137_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram1_right.bind (run row11137Orientation.signs 32 0xb493321021a0b3a886a793a7ba97a9649164a643a24363a743a761a474a193a1a671b39898a7a96491647183a64393a763a791a774a661a4a96481a3a67181a771a3a641a031))).map Grid.toRows)
private def box11137_15_gram3_run0 : Option (Grid 12) := box11137_15_gram3_run0Rows.map Grid.ofRows
private theorem box11137_15_gram3_run0_eq : (box11137_15_gram1_right.bind (run row11137Orientation.signs 32 0xb493321021a0b3a886a793a7ba97a9649164a643a24363a743a761a474a193a1a671b39898a7a96491647183a64393a763a791a774a661a4a96481a3a67181a771a3a641a031)) = box11137_15_gram3_run0 := by decide +kernel

private def box11137_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram3_run0.bind (run row11137Orientation.signs 3 0xb493321021a0))).map Grid.toRows)
private def box11137_15_gram3_run32 : Option (Grid 12) := box11137_15_gram3_run32Rows.map Grid.ofRows
private theorem box11137_15_gram3_run32_eq : (box11137_15_gram3_run0.bind (run row11137Orientation.signs 3 0xb493321021a0)) = box11137_15_gram3_run32 := by decide +kernel

private theorem box11137_15_gram3_run : box11137_15_gram1_right.bind (run row11137Orientation.signs 35 0xb493321021a0b3a886a793a7ba97a9649164a643a24363a743a761a474a193a1a671b39898a7a96491647183a64393a763a791a774a661a4a96481a3a67181a771a3a641a031) = box11137_15_gram3_run32 :=
  run_from_eq row11137Orientation.signs 32 3 0xb493321021a0b3a886a793a7ba97a9649164a643a24363a743a761a474a193a1a671b39898a7a96491647183a64393a763a791a774a661a4a96481a3a67181a771a3a641a031 box11137_15_gram3_run0_eq (box11137_15_gram3_run32_eq)

private def box11137_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram3_run32 0 0 1 10 (90092279294915) false).map Grid.toRows)
private def box11137_15_gram3_left : Option (Grid 12) := box11137_15_gram3_leftRows.map Grid.ofRows
private theorem box11137_15_gram3_left_eq : splitChild? row11137Orientation.signs box11137_15_gram3_run32 0 0 1 10 (90092279294915) false = box11137_15_gram3_left := by decide +kernel

private def box11137_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram3_run32 0 0 1 10 (90092279294915) true).map Grid.toRows)
private def box11137_15_gram3_right : Option (Grid 12) := box11137_15_gram3_rightRows.map Grid.ofRows
private theorem box11137_15_gram3_right_eq : splitChild? row11137Orientation.signs box11137_15_gram3_run32 0 0 1 10 (90092279294915) true = box11137_15_gram3_right := by decide +kernel

private def box11137_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram3_left.bind (run row11137Orientation.signs 23 0xa152a25151a021a0a21050a995b751b7b19791a661a4b184976497a374a393a143a190a1a671a241a03151a021a0))).map Grid.toRows)
private def box11137_15_gram4_run0 : Option (Grid 12) := box11137_15_gram4_run0Rows.map Grid.ofRows
private theorem box11137_15_gram4_run0_eq : (box11137_15_gram3_left.bind (run row11137Orientation.signs 23 0xa152a25151a021a0a21050a995b751b7b19791a661a4b184976497a374a393a143a190a1a671a241a03151a021a0)) = box11137_15_gram4_run0 := by decide +kernel

private theorem box11137_15_gram4_run : box11137_15_gram3_left.bind (run row11137Orientation.signs 23 0xa152a25151a021a0a21050a995b751b7b19791a661a4b184976497a374a393a143a190a1a671a241a03151a021a0) = box11137_15_gram4_run0 :=
  box11137_15_gram4_run0_eq

def box11137_15_gram4 : Tree 12 := .close 23 0xa152a25151a021a0a21050a995b751b7b19791a661a4b184976497a374a393a143a190a1a671a241a03151a021a0
private theorem box11137_15_gram4_checked : box11137_15_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram4_run (by decide +kernel)

private def box11137_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram3_right.bind (run row11137Orientation.signs 32 0x64b9b681b180b09890b786a7b19798b461a4a6849864b052b781a671b2717261803121a084b950a995b7b497b197a2b572b5b1949864976484a374a3b1a381a371a370a3b493b24343a190a1a031))).map Grid.toRows)
private def box11137_15_gram5_run0 : Option (Grid 12) := box11137_15_gram5_run0Rows.map Grid.ofRows
private theorem box11137_15_gram5_run0_eq : (box11137_15_gram3_right.bind (run row11137Orientation.signs 32 0x64b9b681b180b09890b786a7b19798b461a4a6849864b052b781a671b2717261803121a084b950a995b7b497b197a2b572b5b1949864976484a374a3b1a381a371a370a3b493b24343a190a1a031)) = box11137_15_gram5_run0 := by decide +kernel

private def box11137_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram5_run0.bind (run row11137Orientation.signs 7 0x64b9b681b180b09890b786a7b197))).map Grid.toRows)
private def box11137_15_gram5_run32 : Option (Grid 12) := box11137_15_gram5_run32Rows.map Grid.ofRows
private theorem box11137_15_gram5_run32_eq : (box11137_15_gram5_run0.bind (run row11137Orientation.signs 7 0x64b9b681b180b09890b786a7b197)) = box11137_15_gram5_run32 := by decide +kernel

private theorem box11137_15_gram5_run : box11137_15_gram3_right.bind (run row11137Orientation.signs 39 0x64b9b681b180b09890b786a7b19798b461a4a6849864b052b781a671b2717261803121a084b950a995b7b497b197a2b572b5b1949864976484a374a3b1a381a371a370a3b493b24343a190a1a031) = box11137_15_gram5_run32 :=
  run_from_eq row11137Orientation.signs 32 7 0x64b9b681b180b09890b786a7b19798b461a4a6849864b052b781a671b2717261803121a084b950a995b7b497b197a2b572b5b1949864976484a374a3b1a381a371a370a3b493b24343a190a1a031 box11137_15_gram5_run0_eq (box11137_15_gram5_run32_eq)

def box11137_15_gram5 : Tree 12 := .close 39 0x64b9b681b180b09890b786a7b19798b461a4a6849864b052b781a671b2717261803121a084b950a995b7b497b197a2b572b5b1949864976484a374a3b1a381a371a370a3b493b24343a190a1a031
private theorem box11137_15_gram5_checked : box11137_15_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram5_run (by decide +kernel)

def box11137_15_gram3 : Tree 12 := .split 35 0xb493321021a0b3a886a793a7ba97a9649164a643a24363a743a761a474a193a1a671b39898a7a96491647183a64393a763a791a774a661a4a96481a3a67181a771a3a641a031 1 10 (90092279294915) box11137_15_gram4 box11137_15_gram5
private theorem box11137_15_gram3_checked : box11137_15_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram3_run box11137_15_gram3_left_eq box11137_15_gram3_right_eq box11137_15_gram4_checked box11137_15_gram5_checked

def box11137_15_gram1 : Tree 12 := .split 0 0x0 1 10 (76521346270089) box11137_15_gram2 box11137_15_gram3
private theorem box11137_15_gram1_checked : box11137_15_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram1_run box11137_15_gram1_left_eq box11137_15_gram1_right_eq box11137_15_gram2_checked box11137_15_gram3_checked

private def box11137_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram0_right.bind (run row11137Orientation.signs 2 0x321051a3))).map Grid.toRows)
private def box11137_15_gram6_run0 : Option (Grid 12) := box11137_15_gram6_run0Rows.map Grid.ofRows
private theorem box11137_15_gram6_run0_eq : (box11137_15_gram0_right.bind (run row11137Orientation.signs 2 0x321051a3)) = box11137_15_gram6_run0 := by decide +kernel

private theorem box11137_15_gram6_run : box11137_15_gram0_right.bind (run row11137Orientation.signs 2 0x321051a3) = box11137_15_gram6_run0 :=
  box11137_15_gram6_run0_eq

private def box11137_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram6_run0 0 0 1 10 (130805078369394) false).map Grid.toRows)
private def box11137_15_gram6_left : Option (Grid 12) := box11137_15_gram6_leftRows.map Grid.ofRows
private theorem box11137_15_gram6_left_eq : splitChild? row11137Orientation.signs box11137_15_gram6_run0 0 0 1 10 (130805078369394) false = box11137_15_gram6_left := by decide +kernel

private def box11137_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram6_run0 0 0 1 10 (130805078369394) true).map Grid.toRows)
private def box11137_15_gram6_right : Option (Grid 12) := box11137_15_gram6_rightRows.map Grid.ofRows
private theorem box11137_15_gram6_right_eq : splitChild? row11137Orientation.signs box11137_15_gram6_run0 0 0 1 10 (130805078369394) true = box11137_15_gram6_right := by decide +kernel

private theorem box11137_15_gram7_run : box11137_15_gram6_left.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram6_left :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram6_left

private def box11137_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram6_left 0 0 1 10 (117234145344568) false).map Grid.toRows)
private def box11137_15_gram7_left : Option (Grid 12) := box11137_15_gram7_leftRows.map Grid.ofRows
private theorem box11137_15_gram7_left_eq : splitChild? row11137Orientation.signs box11137_15_gram6_left 0 0 1 10 (117234145344568) false = box11137_15_gram7_left := by decide +kernel

private def box11137_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram6_left 0 0 1 10 (117234145344568) true).map Grid.toRows)
private def box11137_15_gram7_right : Option (Grid 12) := box11137_15_gram7_rightRows.map Grid.ofRows
private theorem box11137_15_gram7_right_eq : splitChild? row11137Orientation.signs box11137_15_gram6_left 0 0 1 10 (117234145344568) true = box11137_15_gram7_right := by decide +kernel

private theorem box11137_15_gram8_run : box11137_15_gram7_left.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram7_left :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram7_left

private def box11137_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram7_left 0 0 1 10 (110448678832155) false).map Grid.toRows)
private def box11137_15_gram8_left : Option (Grid 12) := box11137_15_gram8_leftRows.map Grid.ofRows
private theorem box11137_15_gram8_left_eq : splitChild? row11137Orientation.signs box11137_15_gram7_left 0 0 1 10 (110448678832155) false = box11137_15_gram8_left := by decide +kernel

private def box11137_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram7_left 0 0 1 10 (110448678832155) true).map Grid.toRows)
private def box11137_15_gram8_right : Option (Grid 12) := box11137_15_gram8_rightRows.map Grid.ofRows
private theorem box11137_15_gram8_right_eq : splitChild? row11137Orientation.signs box11137_15_gram7_left 0 0 1 10 (110448678832155) true = box11137_15_gram8_right := by decide +kernel

private def box11137_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram8_left.bind (run row11137Orientation.signs 32 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b05290a1b781b271ba97b197b175b1849184a9649864976484a374a381a3807374a143a150a17081a6718671726151a021a07480a240431081a771a370a140a1a031))).map Grid.toRows)
private def box11137_15_gram9_run0 : Option (Grid 12) := box11137_15_gram9_run0Rows.map Grid.ofRows
private theorem box11137_15_gram9_run0_eq : (box11137_15_gram8_left.bind (run row11137Orientation.signs 32 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b05290a1b781b271ba97b197b175b1849184a9649864976484a374a381a3807374a143a150a17081a6718671726151a021a07480a240431081a771a370a140a1a031)) = box11137_15_gram9_run0 := by decide +kernel

private def box11137_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram9_run0.bind (run row11137Orientation.signs 14 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b052))).map Grid.toRows)
private def box11137_15_gram9_run32 : Option (Grid 12) := box11137_15_gram9_run32Rows.map Grid.ofRows
private theorem box11137_15_gram9_run32_eq : (box11137_15_gram9_run0.bind (run row11137Orientation.signs 14 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b052)) = box11137_15_gram9_run32 := by decide +kernel

private theorem box11137_15_gram9_run : box11137_15_gram8_left.bind (run row11137Orientation.signs 46 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b05290a1b781b271ba97b197b175b1849184a9649864976484a374a381a3807374a143a150a17081a6718671726151a021a07480a240431081a771a370a140a1a031) = box11137_15_gram9_run32 :=
  run_from_eq row11137Orientation.signs 32 14 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b05290a1b781b271ba97b197b175b1849184a9649864976484a374a381a3807374a143a150a17081a6718671726151a021a07480a240431081a771a370a140a1a031 box11137_15_gram9_run0_eq (box11137_15_gram9_run32_eq)

def box11137_15_gram9 : Tree 12 := .close 46 0xa052a24121a0a24050a990b8b09895b790b74276a2b572b59043b05290a1b781b271ba97b197b175b1849184a9649864976484a374a381a3807374a143a150a17081a6718671726151a021a07480a240431081a771a370a140a1a031
private theorem box11137_15_gram9_checked : box11137_15_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram9_run (by decide +kernel)

private def box11137_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram8_right.bind (run row11137Orientation.signs 3 0xa073708181a3))).map Grid.toRows)
private def box11137_15_gram10_run0 : Option (Grid 12) := box11137_15_gram10_run0Rows.map Grid.ofRows
private theorem box11137_15_gram10_run0_eq : (box11137_15_gram8_right.bind (run row11137Orientation.signs 3 0xa073708181a3)) = box11137_15_gram10_run0 := by decide +kernel

private theorem box11137_15_gram10_run : box11137_15_gram8_right.bind (run row11137Orientation.signs 3 0xa073708181a3) = box11137_15_gram10_run0 :=
  box11137_15_gram10_run0_eq

private def box11137_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram10_run0 0 0 1 10 (113841412088361) false).map Grid.toRows)
private def box11137_15_gram10_left : Option (Grid 12) := box11137_15_gram10_leftRows.map Grid.ofRows
private theorem box11137_15_gram10_left_eq : splitChild? row11137Orientation.signs box11137_15_gram10_run0 0 0 1 10 (113841412088361) false = box11137_15_gram10_left := by decide +kernel

private def box11137_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram10_run0 0 0 1 10 (113841412088361) true).map Grid.toRows)
private def box11137_15_gram10_right : Option (Grid 12) := box11137_15_gram10_rightRows.map Grid.ofRows
private theorem box11137_15_gram10_right_eq : splitChild? row11137Orientation.signs box11137_15_gram10_run0 0 0 1 10 (113841412088361) true = box11137_15_gram10_right := by decide +kernel

private theorem box11137_15_gram11_run : box11137_15_gram10_left.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram10_left :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram10_left

private def box11137_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram10_left 0 0 1 10 (112145045460258) false).map Grid.toRows)
private def box11137_15_gram11_left : Option (Grid 12) := box11137_15_gram11_leftRows.map Grid.ofRows
private theorem box11137_15_gram11_left_eq : splitChild? row11137Orientation.signs box11137_15_gram10_left 0 0 1 10 (112145045460258) false = box11137_15_gram11_left := by decide +kernel

private def box11137_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram10_left 0 0 1 10 (112145045460258) true).map Grid.toRows)
private def box11137_15_gram11_right : Option (Grid 12) := box11137_15_gram11_rightRows.map Grid.ofRows
private theorem box11137_15_gram11_right_eq : splitChild? row11137Orientation.signs box11137_15_gram10_left 0 0 1 10 (112145045460258) true = box11137_15_gram11_right := by decide +kernel

private def box11137_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram11_left.bind (run row11137Orientation.signs 21 0x812082a521a551a4a253a2438243543253a143a1857151a032402140431081a771a380a343a140a1a031))).map Grid.toRows)
private def box11137_15_gram12_run0 : Option (Grid 12) := box11137_15_gram12_run0Rows.map Grid.ofRows
private theorem box11137_15_gram12_run0_eq : (box11137_15_gram11_left.bind (run row11137Orientation.signs 21 0x812082a521a551a4a253a2438243543253a143a1857151a032402140431081a771a380a343a140a1a031)) = box11137_15_gram12_run0 := by decide +kernel

private theorem box11137_15_gram12_run : box11137_15_gram11_left.bind (run row11137Orientation.signs 21 0x812082a521a551a4a253a2438243543253a143a1857151a032402140431081a771a380a343a140a1a031) = box11137_15_gram12_run0 :=
  box11137_15_gram12_run0_eq

def box11137_15_gram12 : Tree 12 := .close 21 0x812082a521a551a4a253a2438243543253a143a1857151a032402140431081a771a380a343a140a1a031
private theorem box11137_15_gram12_checked : box11137_15_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram12_run (by decide +kernel)

private def box11137_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram11_right.bind (run row11137Orientation.signs 1 0x43a1))).map Grid.toRows)
private def box11137_15_gram13_run0 : Option (Grid 12) := box11137_15_gram13_run0Rows.map Grid.ofRows
private theorem box11137_15_gram13_run0_eq : (box11137_15_gram11_right.bind (run row11137Orientation.signs 1 0x43a1)) = box11137_15_gram13_run0 := by decide +kernel

private theorem box11137_15_gram13_run : box11137_15_gram11_right.bind (run row11137Orientation.signs 1 0x43a1) = box11137_15_gram13_run0 :=
  box11137_15_gram13_run0_eq

private def box11137_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram13_run0 0 0 0 10 (15834875200664) false).map Grid.toRows)
private def box11137_15_gram13_left : Option (Grid 12) := box11137_15_gram13_leftRows.map Grid.ofRows
private theorem box11137_15_gram13_left_eq : splitChild? row11137Orientation.signs box11137_15_gram13_run0 0 0 0 10 (15834875200664) false = box11137_15_gram13_left := by decide +kernel

private def box11137_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram13_run0 0 0 0 10 (15834875200664) true).map Grid.toRows)
private def box11137_15_gram13_right : Option (Grid 12) := box11137_15_gram13_rightRows.map Grid.ofRows
private theorem box11137_15_gram13_right_eq : splitChild? row11137Orientation.signs box11137_15_gram13_run0 0 0 0 10 (15834875200664) true = box11137_15_gram13_right := by decide +kernel

private def box11137_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram13_left.bind (run row11137Orientation.signs 12 0x7261723132a071a021a0a240713070a3a07340a130a1a031))).map Grid.toRows)
private def box11137_15_gram14_run0 : Option (Grid 12) := box11137_15_gram14_run0Rows.map Grid.ofRows
private theorem box11137_15_gram14_run0_eq : (box11137_15_gram13_left.bind (run row11137Orientation.signs 12 0x7261723132a071a021a0a240713070a3a07340a130a1a031)) = box11137_15_gram14_run0 := by decide +kernel

private theorem box11137_15_gram14_run : box11137_15_gram13_left.bind (run row11137Orientation.signs 12 0x7261723132a071a021a0a240713070a3a07340a130a1a031) = box11137_15_gram14_run0 :=
  box11137_15_gram14_run0_eq

def box11137_15_gram14 : Tree 12 := .close 12 0x7261723132a071a021a0a240713070a3a07340a130a1a031
private theorem box11137_15_gram14_checked : box11137_15_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram14_run (by decide +kernel)

private def box11137_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram13_right.bind (run row11137Orientation.signs 22 0x321032a882a521a551a4a253a2438243543253a143a1857184a051a021a0a2403240431080a350a140a1a031))).map Grid.toRows)
private def box11137_15_gram15_run0 : Option (Grid 12) := box11137_15_gram15_run0Rows.map Grid.ofRows
private theorem box11137_15_gram15_run0_eq : (box11137_15_gram13_right.bind (run row11137Orientation.signs 22 0x321032a882a521a551a4a253a2438243543253a143a1857184a051a021a0a2403240431080a350a140a1a031)) = box11137_15_gram15_run0 := by decide +kernel

private theorem box11137_15_gram15_run : box11137_15_gram13_right.bind (run row11137Orientation.signs 22 0x321032a882a521a551a4a253a2438243543253a143a1857184a051a021a0a2403240431080a350a140a1a031) = box11137_15_gram15_run0 :=
  box11137_15_gram15_run0_eq

def box11137_15_gram15 : Tree 12 := .close 22 0x321032a882a521a551a4a253a2438243543253a143a1857184a051a021a0a2403240431080a350a140a1a031
private theorem box11137_15_gram15_checked : box11137_15_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram15_run (by decide +kernel)

def box11137_15_gram13 : Tree 12 := .split 1 0x43a1 0 10 (15834875200664) box11137_15_gram14 box11137_15_gram15
private theorem box11137_15_gram13_checked : box11137_15_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram13_run box11137_15_gram13_left_eq box11137_15_gram13_right_eq box11137_15_gram14_checked box11137_15_gram15_checked

def box11137_15_gram11 : Tree 12 := .split 0 0x0 1 10 (112145045460258) box11137_15_gram12 box11137_15_gram13
private theorem box11137_15_gram11_checked : box11137_15_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram11_run box11137_15_gram11_left_eq box11137_15_gram11_right_eq box11137_15_gram12_checked box11137_15_gram13_checked

private theorem box11137_15_gram16_run : box11137_15_gram10_right.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram10_right :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram10_right

private def box11137_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram10_right 0 0 1 10 (115537778716464) false).map Grid.toRows)
private def box11137_15_gram16_left : Option (Grid 12) := box11137_15_gram16_leftRows.map Grid.ofRows
private theorem box11137_15_gram16_left_eq : splitChild? row11137Orientation.signs box11137_15_gram10_right 0 0 1 10 (115537778716464) false = box11137_15_gram16_left := by decide +kernel

private def box11137_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram10_right 0 0 1 10 (115537778716464) true).map Grid.toRows)
private def box11137_15_gram16_right : Option (Grid 12) := box11137_15_gram16_rightRows.map Grid.ofRows
private theorem box11137_15_gram16_right_eq : splitChild? row11137Orientation.signs box11137_15_gram10_right 0 0 1 10 (115537778716464) true = box11137_15_gram16_right := by decide +kernel

private def box11137_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram16_left.bind (run row11137Orientation.signs 1 0x43a1))).map Grid.toRows)
private def box11137_15_gram17_run0 : Option (Grid 12) := box11137_15_gram17_run0Rows.map Grid.ofRows
private theorem box11137_15_gram17_run0_eq : (box11137_15_gram16_left.bind (run row11137Orientation.signs 1 0x43a1)) = box11137_15_gram17_run0 := by decide +kernel

private theorem box11137_15_gram17_run : box11137_15_gram16_left.bind (run row11137Orientation.signs 1 0x43a1) = box11137_15_gram17_run0 :=
  box11137_15_gram17_run0_eq

private def box11137_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram17_run0 0 0 0 10 (16548447562510) false).map Grid.toRows)
private def box11137_15_gram17_left : Option (Grid 12) := box11137_15_gram17_leftRows.map Grid.ofRows
private theorem box11137_15_gram17_left_eq : splitChild? row11137Orientation.signs box11137_15_gram17_run0 0 0 0 10 (16548447562510) false = box11137_15_gram17_left := by decide +kernel

private def box11137_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram17_run0 0 0 0 10 (16548447562510) true).map Grid.toRows)
private def box11137_15_gram17_right : Option (Grid 12) := box11137_15_gram17_rightRows.map Grid.ofRows
private theorem box11137_15_gram17_right_eq : splitChild? row11137Orientation.signs box11137_15_gram17_run0 0 0 0 10 (16548447562510) true = box11137_15_gram17_right := by decide +kernel

private def box11137_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram17_left.bind (run row11137Orientation.signs 15 0xa3727281a271726182a032a021a0a24021408130713080a370a340a1a031))).map Grid.toRows)
private def box11137_15_gram18_run0 : Option (Grid 12) := box11137_15_gram18_run0Rows.map Grid.ofRows
private theorem box11137_15_gram18_run0_eq : (box11137_15_gram17_left.bind (run row11137Orientation.signs 15 0xa3727281a271726182a032a021a0a24021408130713080a370a340a1a031)) = box11137_15_gram18_run0 := by decide +kernel

private theorem box11137_15_gram18_run : box11137_15_gram17_left.bind (run row11137Orientation.signs 15 0xa3727281a271726182a032a021a0a24021408130713080a370a340a1a031) = box11137_15_gram18_run0 :=
  box11137_15_gram18_run0_eq

def box11137_15_gram18 : Tree 12 := .close 15 0xa3727281a271726182a032a021a0a24021408130713080a370a340a1a031
private theorem box11137_15_gram18_checked : box11137_15_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram18_run (by decide +kernel)

private def box11137_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram17_right.bind (run row11137Orientation.signs 20 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a032402140431050a140a1a031))).map Grid.toRows)
private def box11137_15_gram19_run0 : Option (Grid 12) := box11137_15_gram19_run0Rows.map Grid.ofRows
private theorem box11137_15_gram19_run0_eq : (box11137_15_gram17_right.bind (run row11137Orientation.signs 20 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a032402140431050a140a1a031)) = box11137_15_gram19_run0 := by decide +kernel

private theorem box11137_15_gram19_run : box11137_15_gram17_right.bind (run row11137Orientation.signs 20 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a032402140431050a140a1a031) = box11137_15_gram19_run0 :=
  box11137_15_gram19_run0_eq

def box11137_15_gram19 : Tree 12 := .close 20 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a032402140431050a140a1a031
private theorem box11137_15_gram19_checked : box11137_15_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram19_run (by decide +kernel)

def box11137_15_gram17 : Tree 12 := .split 1 0x43a1 0 10 (16548447562510) box11137_15_gram18 box11137_15_gram19
private theorem box11137_15_gram17_checked : box11137_15_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram17_run box11137_15_gram17_left_eq box11137_15_gram17_right_eq box11137_15_gram18_checked box11137_15_gram19_checked

private def box11137_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram16_right.bind (run row11137Orientation.signs 6 0x61a4b25443a140a1a671a031))).map Grid.toRows)
private def box11137_15_gram20_run0 : Option (Grid 12) := box11137_15_gram20_run0Rows.map Grid.ofRows
private theorem box11137_15_gram20_run0_eq : (box11137_15_gram16_right.bind (run row11137Orientation.signs 6 0x61a4b25443a140a1a671a031)) = box11137_15_gram20_run0 := by decide +kernel

private theorem box11137_15_gram20_run : box11137_15_gram16_right.bind (run row11137Orientation.signs 6 0x61a4b25443a140a1a671a031) = box11137_15_gram20_run0 :=
  box11137_15_gram20_run0_eq

private def box11137_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram20_run0 0 0 0 10 (17260778803601) false).map Grid.toRows)
private def box11137_15_gram20_left : Option (Grid 12) := box11137_15_gram20_leftRows.map Grid.ofRows
private theorem box11137_15_gram20_left_eq : splitChild? row11137Orientation.signs box11137_15_gram20_run0 0 0 0 10 (17260778803601) false = box11137_15_gram20_left := by decide +kernel

private def box11137_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram20_run0 0 0 0 10 (17260778803601) true).map Grid.toRows)
private def box11137_15_gram20_right : Option (Grid 12) := box11137_15_gram20_rightRows.map Grid.ofRows
private theorem box11137_15_gram20_right_eq : splitChild? row11137Orientation.signs box11137_15_gram20_run0 0 0 0 10 (17260778803601) true = box11137_15_gram20_right := by decide +kernel

private def box11137_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram20_left.bind (run row11137Orientation.signs 32 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a67186718621632184a053a043a0b2a082a032a021a0ba405340a2408240813071302130a620b0a8b07560a4b08480a370a39243504354a250a2536240a1a03132a0a240))).map Grid.toRows)
private def box11137_15_gram21_run0 : Option (Grid 12) := box11137_15_gram21_run0Rows.map Grid.ofRows
private theorem box11137_15_gram21_run0_eq : (box11137_15_gram20_left.bind (run row11137Orientation.signs 32 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a67186718621632184a053a043a0b2a082a032a021a0ba405340a2408240813071302130a620b0a8b07560a4b08480a370a39243504354a250a2536240a1a03132a0a240)) = box11137_15_gram21_run0 := by decide +kernel

private def box11137_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram21_run0.bind (run row11137Orientation.signs 18 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a6718671))).map Grid.toRows)
private def box11137_15_gram21_run32 : Option (Grid 12) := box11137_15_gram21_run32Rows.map Grid.ofRows
private theorem box11137_15_gram21_run32_eq : (box11137_15_gram21_run0.bind (run row11137Orientation.signs 18 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a6718671)) = box11137_15_gram21_run32 := by decide +kernel

private theorem box11137_15_gram21_run : box11137_15_gram20_left.bind (run row11137Orientation.signs 50 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a67186718621632184a053a043a0b2a082a032a021a0ba405340a2408240813071302130a620b0a8b07560a4b08480a370a39243504354a250a2536240a1a03132a0a240) = box11137_15_gram21_run32 :=
  run_from_eq row11137Orientation.signs 32 18 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a67186718621632184a053a043a0b2a082a032a021a0ba405340a2408240813071302130a620b0a8b07560a4b08480a370a39243504354a250a2536240a1a03132a0a240 box11137_15_gram21_run0_eq (box11137_15_gram21_run32_eq)

def box11137_15_gram21 : Tree 12 := .close 50 0xb094908490749864976486a374a3b4839062b352b052a63263a143a174816081a67186718621632184a053a043a0b2a082a032a021a0ba405340a2408240813071302130a620b0a8b07560a4b08480a370a39243504354a250a2536240a1a03132a0a240
private theorem box11137_15_gram21_checked : box11137_15_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram21_run (by decide +kernel)

private def box11137_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram20_right.bind (run row11137Orientation.signs 22 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a021a0a24032407130431070a340a1a031))).map Grid.toRows)
private def box11137_15_gram22_run0 : Option (Grid 12) := box11137_15_gram22_run0Rows.map Grid.ofRows
private theorem box11137_15_gram22_run0_eq : (box11137_15_gram20_right.bind (run row11137Orientation.signs 22 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a021a0a24032407130431070a340a1a031)) = box11137_15_gram22_run0 := by decide +kernel

private theorem box11137_15_gram22_run : box11137_15_gram20_right.bind (run row11137Orientation.signs 22 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a021a0a24032407130431070a340a1a031) = box11137_15_gram22_run0 :=
  box11137_15_gram22_run0_eq

def box11137_15_gram22 : Tree 12 := .close 22 0x321032a882a521a551a482a3a253a2438243543253a143a1857151a021a0a24032407130431070a340a1a031
private theorem box11137_15_gram22_checked : box11137_15_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram22_run (by decide +kernel)

def box11137_15_gram20 : Tree 12 := .split 6 0x61a4b25443a140a1a671a031 0 10 (17260778803601) box11137_15_gram21 box11137_15_gram22
private theorem box11137_15_gram20_checked : box11137_15_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram20_run box11137_15_gram20_left_eq box11137_15_gram20_right_eq box11137_15_gram21_checked box11137_15_gram22_checked

def box11137_15_gram16 : Tree 12 := .split 0 0x0 1 10 (115537778716464) box11137_15_gram17 box11137_15_gram20
private theorem box11137_15_gram16_checked : box11137_15_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram16_run box11137_15_gram16_left_eq box11137_15_gram16_right_eq box11137_15_gram17_checked box11137_15_gram20_checked

def box11137_15_gram10 : Tree 12 := .split 3 0xa073708181a3 1 10 (113841412088361) box11137_15_gram11 box11137_15_gram16
private theorem box11137_15_gram10_checked : box11137_15_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram10_run box11137_15_gram10_left_eq box11137_15_gram10_right_eq box11137_15_gram11_checked box11137_15_gram16_checked

def box11137_15_gram8 : Tree 12 := .split 0 0x0 1 10 (110448678832155) box11137_15_gram9 box11137_15_gram10
private theorem box11137_15_gram8_checked : box11137_15_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram8_run box11137_15_gram8_left_eq box11137_15_gram8_right_eq box11137_15_gram9_checked box11137_15_gram10_checked

private def box11137_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram7_right.bind (run row11137Orientation.signs 6 0x9041708181a3a24343a140a1))).map Grid.toRows)
private def box11137_15_gram23_run0 : Option (Grid 12) := box11137_15_gram23_run0Rows.map Grid.ofRows
private theorem box11137_15_gram23_run0_eq : (box11137_15_gram7_right.bind (run row11137Orientation.signs 6 0x9041708181a3a24343a140a1)) = box11137_15_gram23_run0 := by decide +kernel

private theorem box11137_15_gram23_run : box11137_15_gram7_right.bind (run row11137Orientation.signs 6 0x9041708181a3a24343a140a1) = box11137_15_gram23_run0 :=
  box11137_15_gram23_run0_eq

private def box11137_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram23_run0 0 0 1 10 (124019611856981) false).map Grid.toRows)
private def box11137_15_gram23_left : Option (Grid 12) := box11137_15_gram23_leftRows.map Grid.ofRows
private theorem box11137_15_gram23_left_eq : splitChild? row11137Orientation.signs box11137_15_gram23_run0 0 0 1 10 (124019611856981) false = box11137_15_gram23_left := by decide +kernel

private def box11137_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram23_run0 0 0 1 10 (124019611856981) true).map Grid.toRows)
private def box11137_15_gram23_right : Option (Grid 12) := box11137_15_gram23_rightRows.map Grid.ofRows
private theorem box11137_15_gram23_right_eq : splitChild? row11137Orientation.signs box11137_15_gram23_run0 0 0 1 10 (124019611856981) true = box11137_15_gram23_right := by decide +kernel

private theorem box11137_15_gram24_run : box11137_15_gram23_left.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram23_left :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram23_left

private def box11137_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram23_left 0 0 1 10 (120626878600774) false).map Grid.toRows)
private def box11137_15_gram24_left : Option (Grid 12) := box11137_15_gram24_leftRows.map Grid.ofRows
private theorem box11137_15_gram24_left_eq : splitChild? row11137Orientation.signs box11137_15_gram23_left 0 0 1 10 (120626878600774) false = box11137_15_gram24_left := by decide +kernel

private def box11137_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram23_left 0 0 1 10 (120626878600774) true).map Grid.toRows)
private def box11137_15_gram24_right : Option (Grid 12) := box11137_15_gram24_rightRows.map Grid.ofRows
private theorem box11137_15_gram24_right_eq : splitChild? row11137Orientation.signs box11137_15_gram23_left 0 0 1 10 (120626878600774) true = box11137_15_gram24_right := by decide +kernel

private theorem box11137_15_gram25_run : box11137_15_gram24_left.bind (run row11137Orientation.signs 0 0x0) = box11137_15_gram24_left :=
  run_from_zero row11137Orientation.signs 0 box11137_15_gram24_left

private def box11137_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram24_left 0 0 1 10 (118930511972671) false).map Grid.toRows)
private def box11137_15_gram25_left : Option (Grid 12) := box11137_15_gram25_leftRows.map Grid.ofRows
private theorem box11137_15_gram25_left_eq : splitChild? row11137Orientation.signs box11137_15_gram24_left 0 0 1 10 (118930511972671) false = box11137_15_gram25_left := by decide +kernel

private def box11137_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram24_left 0 0 1 10 (118930511972671) true).map Grid.toRows)
private def box11137_15_gram25_right : Option (Grid 12) := box11137_15_gram25_rightRows.map Grid.ofRows
private theorem box11137_15_gram25_right_eq : splitChild? row11137Orientation.signs box11137_15_gram24_left 0 0 1 10 (118930511972671) true = box11137_15_gram25_right := by decide +kernel

private def box11137_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram25_left.bind (run row11137Orientation.signs 11 0x63a750a2a67185a99864b25471a3a24343a140a1a031))).map Grid.toRows)
private def box11137_15_gram26_run0 : Option (Grid 12) := box11137_15_gram26_run0Rows.map Grid.ofRows
private theorem box11137_15_gram26_run0_eq : (box11137_15_gram25_left.bind (run row11137Orientation.signs 11 0x63a750a2a67185a99864b25471a3a24343a140a1a031)) = box11137_15_gram26_run0 := by decide +kernel

private theorem box11137_15_gram26_run : box11137_15_gram25_left.bind (run row11137Orientation.signs 11 0x63a750a2a67185a99864b25471a3a24343a140a1a031) = box11137_15_gram26_run0 :=
  box11137_15_gram26_run0_eq

private def box11137_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram26_run0 0 0 0 10 (17971336231552) false).map Grid.toRows)
private def box11137_15_gram26_left : Option (Grid 12) := box11137_15_gram26_leftRows.map Grid.ofRows
private theorem box11137_15_gram26_left_eq : splitChild? row11137Orientation.signs box11137_15_gram26_run0 0 0 0 10 (17971336231552) false = box11137_15_gram26_left := by decide +kernel

private def box11137_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram26_run0 0 0 0 10 (17971336231552) true).map Grid.toRows)
private def box11137_15_gram26_right : Option (Grid 12) := box11137_15_gram26_rightRows.map Grid.ofRows
private theorem box11137_15_gram26_right_eq : splitChild? row11137Orientation.signs box11137_15_gram26_run0 0 0 0 10 (17971336231552) true = box11137_15_gram26_right := by decide +kernel

private def box11137_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram26_left.bind (run row11137Orientation.signs 32 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632653243a1632184a053a043a0b2a032a021a0b490b480ba405340a2402130b0a850a8b08790a4b084a96490a380a370a354a250a25362a63240a1a03132a0a240))).map Grid.toRows)
private def box11137_15_gram27_run0 : Option (Grid 12) := box11137_15_gram27_run0Rows.map Grid.ofRows
private theorem box11137_15_gram27_run0_eq : (box11137_15_gram26_left.bind (run row11137Orientation.signs 32 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632653243a1632184a053a043a0b2a032a021a0b490b480ba405340a2402130b0a850a8b08790a4b084a96490a380a370a354a250a25362a63240a1a03132a0a240)) = box11137_15_gram27_run0 := by decide +kernel

private def box11137_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram27_run0.bind (run row11137Orientation.signs 13 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632))).map Grid.toRows)
private def box11137_15_gram27_run32 : Option (Grid 12) := box11137_15_gram27_run32Rows.map Grid.ofRows
private theorem box11137_15_gram27_run32_eq : (box11137_15_gram27_run0.bind (run row11137Orientation.signs 13 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632)) = box11137_15_gram27_run32 := by decide +kernel

private theorem box11137_15_gram27_run : box11137_15_gram26_left.bind (run row11137Orientation.signs 45 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632653243a1632184a053a043a0b2a032a021a0b490b480ba405340a2402130b0a850a8b08790a4b084a96490a380a370a354a250a25362a63240a1a03132a0a240) = box11137_15_gram27_run32 :=
  run_from_eq row11137Orientation.signs 32 13 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632653243a1632184a053a043a0b2a032a021a0b490b480ba405340a2402130b0a850a8b08790a4b084a96490a380a370a354a250a25362a63240a1a03132a0a240 box11137_15_gram27_run0_eq (box11137_15_gram27_run32_eq)

def box11137_15_gram27 : Tree 12 := .close 45 0xb07660b5b675b06560a4b694608475a350a3b48350a2b352a632653243a1632184a053a043a0b2a032a021a0b490b480ba405340a2402130b0a850a8b08790a4b084a96490a380a370a354a250a25362a63240a1a03132a0a240
private theorem box11137_15_gram27_checked : box11137_15_gram27.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram27_run (by decide +kernel)

private def box11137_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram26_right.bind (run row11137Orientation.signs 25 0x42b8b2a8ba97b497b475976484a374a354a382a342a3a253a243824353a143a151a074803240431050a880a170a140a1a031))).map Grid.toRows)
private def box11137_15_gram28_run0 : Option (Grid 12) := box11137_15_gram28_run0Rows.map Grid.ofRows
private theorem box11137_15_gram28_run0_eq : (box11137_15_gram26_right.bind (run row11137Orientation.signs 25 0x42b8b2a8ba97b497b475976484a374a354a382a342a3a253a243824353a143a151a074803240431050a880a170a140a1a031)) = box11137_15_gram28_run0 := by decide +kernel

private theorem box11137_15_gram28_run : box11137_15_gram26_right.bind (run row11137Orientation.signs 25 0x42b8b2a8ba97b497b475976484a374a354a382a342a3a253a243824353a143a151a074803240431050a880a170a140a1a031) = box11137_15_gram28_run0 :=
  box11137_15_gram28_run0_eq

def box11137_15_gram28 : Tree 12 := .close 25 0x42b8b2a8ba97b497b475976484a374a354a382a342a3a253a243824353a143a151a074803240431050a880a170a140a1a031
private theorem box11137_15_gram28_checked : box11137_15_gram28.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram28_run (by decide +kernel)

def box11137_15_gram26 : Tree 12 := .split 11 0x63a750a2a67185a99864b25471a3a24343a140a1a031 0 10 (17971336231552) box11137_15_gram27 box11137_15_gram28
private theorem box11137_15_gram26_checked : box11137_15_gram26.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram26_run box11137_15_gram26_left_eq box11137_15_gram26_right_eq box11137_15_gram27_checked box11137_15_gram28_checked

private def box11137_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram25_right.bind (run row11137Orientation.signs 10 0x6081a67161a450a271a3a24343a140a1a671a031))).map Grid.toRows)
private def box11137_15_gram29_run0 : Option (Grid 12) := box11137_15_gram29_run0Rows.map Grid.ofRows
private theorem box11137_15_gram29_run0_eq : (box11137_15_gram25_right.bind (run row11137Orientation.signs 10 0x6081a67161a450a271a3a24343a140a1a671a031)) = box11137_15_gram29_run0 := by decide +kernel

private theorem box11137_15_gram29_run : box11137_15_gram25_right.bind (run row11137Orientation.signs 10 0x6081a67161a450a271a3a24343a140a1a671a031) = box11137_15_gram29_run0 :=
  box11137_15_gram29_run0_eq

private def box11137_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram29_run0 0 0 0 10 (18679025497903) false).map Grid.toRows)
private def box11137_15_gram29_left : Option (Grid 12) := box11137_15_gram29_leftRows.map Grid.ofRows
private theorem box11137_15_gram29_left_eq : splitChild? row11137Orientation.signs box11137_15_gram29_run0 0 0 0 10 (18679025497903) false = box11137_15_gram29_left := by decide +kernel

private def box11137_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram29_run0 0 0 0 10 (18679025497903) true).map Grid.toRows)
private def box11137_15_gram29_right : Option (Grid 12) := box11137_15_gram29_rightRows.map Grid.ofRows
private theorem box11137_15_gram29_right_eq : splitChild? row11137Orientation.signs box11137_15_gram29_run0 0 0 0 10 (18679025497903) true = box11137_15_gram29_right := by decide +kernel

private def box11137_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram29_left.bind (run row11137Orientation.signs 32 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0b1a021a0b490b48085405340a2408240813071302130a620b0a8b08790a460a4b184b084a96490a380a370a3504354a250a2536240a1a03184a032a0a240a620))).map Grid.toRows)
private def box11137_15_gram30_run0 : Option (Grid 12) := box11137_15_gram30_run0Rows.map Grid.ofRows
private theorem box11137_15_gram30_run0_eq : (box11137_15_gram29_left.bind (run row11137Orientation.signs 32 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0b1a021a0b490b48085405340a2408240813071302130a620b0a8b08790a460a4b184b084a96490a380a370a3504354a250a2536240a1a03184a032a0a240a620)) = box11137_15_gram30_run0 := by decide +kernel

private def box11137_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram30_run0.bind (run row11137Orientation.signs 19 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0))).map Grid.toRows)
private def box11137_15_gram30_run32 : Option (Grid 12) := box11137_15_gram30_run32Rows.map Grid.ofRows
private theorem box11137_15_gram30_run32_eq : (box11137_15_gram30_run0.bind (run row11137Orientation.signs 19 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0)) = box11137_15_gram30_run32 := by decide +kernel

private theorem box11137_15_gram30_run : box11137_15_gram29_left.bind (run row11137Orientation.signs 51 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0b1a021a0b490b48085405340a2408240813071302130a620b0a8b08790a460a4b184b084a96490a380a370a3504354a250a2536240a1a03184a032a0a240a620) = box11137_15_gram30_run32 :=
  run_from_eq row11137Orientation.signs 32 19 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0b1a021a0b490b48085405340a2408240813071302130a620b0a8b08790a460a4b184b084a96490a380a370a3504354a250a2536240a1a03184a032a0a240a620 box11137_15_gram30_run0_eq (box11137_15_gram30_run32_eq)

def box11137_15_gram30 : Tree 12 := .close 51 0x817686b561a4b694a67485a374a3b4837483b352653243a1b2816371632184a053a043a032a0b1a021a0b490b48085405340a2408240813071302130a620b0a8b08790a460a4b184b084a96490a380a370a3504354a250a2536240a1a03184a032a0a240a620
private theorem box11137_15_gram30_checked : box11137_15_gram30.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram30_run (by decide +kernel)

private def box11137_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram29_right.bind (run row11137Orientation.signs 23 0x42b8b2a8b49782a5b475976484a374a354a382a342a3a253a243824353a143a151a032407430431050a140a1a031))).map Grid.toRows)
private def box11137_15_gram31_run0 : Option (Grid 12) := box11137_15_gram31_run0Rows.map Grid.ofRows
private theorem box11137_15_gram31_run0_eq : (box11137_15_gram29_right.bind (run row11137Orientation.signs 23 0x42b8b2a8b49782a5b475976484a374a354a382a342a3a253a243824353a143a151a032407430431050a140a1a031)) = box11137_15_gram31_run0 := by decide +kernel

private theorem box11137_15_gram31_run : box11137_15_gram29_right.bind (run row11137Orientation.signs 23 0x42b8b2a8b49782a5b475976484a374a354a382a342a3a253a243824353a143a151a032407430431050a140a1a031) = box11137_15_gram31_run0 :=
  box11137_15_gram31_run0_eq

def box11137_15_gram31 : Tree 12 := .close 23 0x42b8b2a8b49782a5b475976484a374a354a382a342a3a253a243824353a143a151a032407430431050a140a1a031
private theorem box11137_15_gram31_checked : box11137_15_gram31.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram31_run (by decide +kernel)

def box11137_15_gram29 : Tree 12 := .split 10 0x6081a67161a450a271a3a24343a140a1a671a031 0 10 (18679025497903) box11137_15_gram30 box11137_15_gram31
private theorem box11137_15_gram29_checked : box11137_15_gram29.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram29_run box11137_15_gram29_left_eq box11137_15_gram29_right_eq box11137_15_gram30_checked box11137_15_gram31_checked

def box11137_15_gram25 : Tree 12 := .split 0 0x0 1 10 (118930511972671) box11137_15_gram26 box11137_15_gram29
private theorem box11137_15_gram25_checked : box11137_15_gram25.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram25_run box11137_15_gram25_left_eq box11137_15_gram25_right_eq box11137_15_gram26_checked box11137_15_gram29_checked

private def box11137_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram24_right.bind (run row11137Orientation.signs 14 0x9164547661a47481a67161a484a374a371a351a3a24353a143a1a671))).map Grid.toRows)
private def box11137_15_gram32_run0 : Option (Grid 12) := box11137_15_gram32_run0Rows.map Grid.ofRows
private theorem box11137_15_gram32_run0_eq : (box11137_15_gram24_right.bind (run row11137Orientation.signs 14 0x9164547661a47481a67161a484a374a371a351a3a24353a143a1a671)) = box11137_15_gram32_run0 := by decide +kernel

private theorem box11137_15_gram32_run : box11137_15_gram24_right.bind (run row11137Orientation.signs 14 0x9164547661a47481a67161a484a374a371a351a3a24353a143a1a671) = box11137_15_gram32_run0 :=
  box11137_15_gram32_run0_eq

private def box11137_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram32_run0 0 0 1 10 (122323245228877) false).map Grid.toRows)
private def box11137_15_gram32_left : Option (Grid 12) := box11137_15_gram32_leftRows.map Grid.ofRows
private theorem box11137_15_gram32_left_eq : splitChild? row11137Orientation.signs box11137_15_gram32_run0 0 0 1 10 (122323245228877) false = box11137_15_gram32_left := by decide +kernel

private def box11137_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram32_run0 0 0 1 10 (122323245228877) true).map Grid.toRows)
private def box11137_15_gram32_right : Option (Grid 12) := box11137_15_gram32_rightRows.map Grid.ofRows
private theorem box11137_15_gram32_right_eq : splitChild? row11137Orientation.signs box11137_15_gram32_run0 0 0 1 10 (122323245228877) true = box11137_15_gram32_right := by decide +kernel

private def box11137_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram32_left.bind (run row11137Orientation.signs 32 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97b197547691a4a964b183a2636532a671b3a8b39893a763a7ba9761a4a96498648073a671324086a7b384b18484a374a354a381a371a370a343a140a1a671a031))).map Grid.toRows)
private def box11137_15_gram33_run0 : Option (Grid 12) := box11137_15_gram33_run0Rows.map Grid.ofRows
private theorem box11137_15_gram33_run0_eq : (box11137_15_gram32_left.bind (run row11137Orientation.signs 32 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97b197547691a4a964b183a2636532a671b3a8b39893a763a7ba9761a4a96498648073a671324086a7b384b18484a374a354a381a371a370a343a140a1a671a031)) = box11137_15_gram33_run0 := by decide +kernel

private def box11137_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram33_run0.bind (run row11137Orientation.signs 22 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97))).map Grid.toRows)
private def box11137_15_gram33_run32 : Option (Grid 12) := box11137_15_gram33_run32Rows.map Grid.ofRows
private theorem box11137_15_gram33_run32_eq : (box11137_15_gram33_run0.bind (run row11137Orientation.signs 22 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97)) = box11137_15_gram33_run32 := by decide +kernel

private theorem box11137_15_gram33_run : box11137_15_gram32_left.bind (run row11137Orientation.signs 54 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97b197547691a4a964b183a2636532a671b3a8b39893a763a7ba9761a4a96498648073a671324086a7b384b18484a374a354a381a371a370a343a140a1a671a031) = box11137_15_gram33_run32 :=
  run_from_eq row11137Orientation.signs 32 22 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97b197547691a4a964b183a2636532a671b3a8b39893a763a7ba9761a4a96498648073a671324086a7b384b18484a374a354a381a371a370a343a140a1a671a031 box11137_15_gram33_run0_eq (box11137_15_gram33_run32_eq)

private def box11137_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram33_run32 0 0 0 10 (19380647448704) false).map Grid.toRows)
private def box11137_15_gram33_left : Option (Grid 12) := box11137_15_gram33_leftRows.map Grid.ofRows
private theorem box11137_15_gram33_left_eq : splitChild? row11137Orientation.signs box11137_15_gram33_run32 0 0 0 10 (19380647448704) false = box11137_15_gram33_left := by decide +kernel

private def box11137_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_15_gram33_run32 0 0 0 10 (19380647448704) true).map Grid.toRows)
private def box11137_15_gram33_right : Option (Grid 12) := box11137_15_gram33_rightRows.map Grid.ofRows
private theorem box11137_15_gram33_right_eq : splitChild? row11137Orientation.signs box11137_15_gram33_run32 0 0 0 10 (19380647448704) true = box11137_15_gram33_right := by decide +kernel

private def box11137_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram33_left.bind (run row11137Orientation.signs 16 0xba90ba80a94090b8b0a8986490a380a3b04240a1a03184a0b2a0ba80ba40a240))).map Grid.toRows)
private def box11137_15_gram34_run0 : Option (Grid 12) := box11137_15_gram34_run0Rows.map Grid.ofRows
private theorem box11137_15_gram34_run0_eq : (box11137_15_gram33_left.bind (run row11137Orientation.signs 16 0xba90ba80a94090b8b0a8986490a380a3b04240a1a03184a0b2a0ba80ba40a240)) = box11137_15_gram34_run0 := by decide +kernel

private theorem box11137_15_gram34_run : box11137_15_gram33_left.bind (run row11137Orientation.signs 16 0xba90ba80a94090b8b0a8986490a380a3b04240a1a03184a0b2a0ba80ba40a240) = box11137_15_gram34_run0 :=
  box11137_15_gram34_run0_eq

def box11137_15_gram34 : Tree 12 := .close 16 0xba90ba80a94090b8b0a8986490a380a3b04240a1a03184a0b2a0ba80ba40a240
private theorem box11137_15_gram34_checked : box11137_15_gram34.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box11137_15_gram34_run (by decide +kernel)

private def box11137_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram33_right.bind (run row11137Orientation.signs 11 0xba90ba80a94090b880a3b05290a150a140a1a03151a0))).map Grid.toRows)
private def box11137_15_gram35_run0 : Option (Grid 12) := box11137_15_gram35_run0Rows.map Grid.ofRows
private theorem box11137_15_gram35_run0_eq : (box11137_15_gram33_right.bind (run row11137Orientation.signs 11 0xba90ba80a94090b880a3b05290a150a140a1a03151a0)) = box11137_15_gram35_run0 := by decide +kernel

private theorem box11137_15_gram35_run : box11137_15_gram33_right.bind (run row11137Orientation.signs 11 0xba90ba80a94090b880a3b05290a150a140a1a03151a0) = box11137_15_gram35_run0 :=
  box11137_15_gram35_run0_eq

def box11137_15_gram35 : Tree 12 := .close 11 0xba90ba80a94090b880a3b05290a150a140a1a03151a0
private theorem box11137_15_gram35_checked : box11137_15_gram35.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram35_run (by decide +kernel)

def box11137_15_gram33 : Tree 12 := .split 54 0xb042b052b243b043b052b497b496b694b243b496b6949062b4969243504350a2b6816081b3a886a793a7ba97b197547691a4a964b183a2636532a671b3a8b39893a763a7ba9761a4a96498648073a671324086a7b384b18484a374a354a381a371a370a343a140a1a671a031 0 10 (19380647448704) box11137_15_gram34 box11137_15_gram35
private theorem box11137_15_gram33_checked : box11137_15_gram33.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram33_run box11137_15_gram33_left_eq box11137_15_gram33_right_eq box11137_15_gram34_checked box11137_15_gram35_checked

private def box11137_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram32_right.bind (run row11137Orientation.signs 32 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a67185403240b3a8b398ba97b197b0875476b17591a461a4b384b1846084a96498649764b25484a374a354a381a371a351a370a3a243504350a253a143a140a1a671a031))).map Grid.toRows)
private def box11137_15_gram36_run0 : Option (Grid 12) := box11137_15_gram36_run0Rows.map Grid.ofRows
private theorem box11137_15_gram36_run0_eq : (box11137_15_gram32_right.bind (run row11137Orientation.signs 32 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a67185403240b3a8b398ba97b197b0875476b17591a461a4b384b1846084a96498649764b25484a374a354a381a371a351a370a3a243504350a253a143a140a1a671a031)) = box11137_15_gram36_run0 := by decide +kernel

private def box11137_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram36_run0.bind (run row11137Orientation.signs 32 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a6718540))).map Grid.toRows)
private def box11137_15_gram36_run32 : Option (Grid 12) := box11137_15_gram36_run32Rows.map Grid.ofRows
private theorem box11137_15_gram36_run32_eq : (box11137_15_gram36_run0.bind (run row11137Orientation.signs 32 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a6718540)) = box11137_15_gram36_run32 := by decide +kernel

private def box11137_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram36_run32.bind (run row11137Orientation.signs 9 0x431040b8b496b694b062b6816081b490b180))).map Grid.toRows)
private def box11137_15_gram36_run64 : Option (Grid 12) := box11137_15_gram36_run64Rows.map Grid.ofRows
private theorem box11137_15_gram36_run64_eq : (box11137_15_gram36_run32.bind (run row11137Orientation.signs 9 0x431040b8b496b694b062b6816081b490b180)) = box11137_15_gram36_run64 := by decide +kernel

private theorem box11137_15_gram36_run : box11137_15_gram32_right.bind (run row11137Orientation.signs 73 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a67185403240b3a8b398ba97b197b0875476b17591a461a4b384b1846084a96498649764b25484a374a354a381a371a351a370a3a243504350a253a143a140a1a671a031) = box11137_15_gram36_run64 :=
  run_from_eq row11137Orientation.signs 32 41 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a67185403240b3a8b398ba97b197b0875476b17591a461a4b384b1846084a96498649764b25484a374a354a381a371a351a370a3a243504350a253a143a140a1a671a031 box11137_15_gram36_run0_eq (run_from_eq row11137Orientation.signs 32 9 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a6718540 box11137_15_gram36_run32_eq (box11137_15_gram36_run64_eq))

def box11137_15_gram36 : Tree 12 := .close 73 0x431040b8b496b694b062b6816081b490b18090b8b19886a7b197b6949864916490a3b243b0439062b052b342a671b240b3a850a886a793a7ba97b497b49661a4a964b0738073924350a2b052b681a67185403240b3a8b398ba97b197b0875476b17591a461a4b384b1846084a96498649764b25484a374a354a381a371a351a370a3a243504350a253a143a140a1a671a031
private theorem box11137_15_gram36_checked : box11137_15_gram36.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram36_run (by decide +kernel)

def box11137_15_gram32 : Tree 12 := .split 14 0x9164547661a47481a67161a484a374a371a351a3a24353a143a1a671 1 10 (122323245228877) box11137_15_gram33 box11137_15_gram36
private theorem box11137_15_gram32_checked : box11137_15_gram32.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram32_run box11137_15_gram32_left_eq box11137_15_gram32_right_eq box11137_15_gram33_checked box11137_15_gram36_checked

def box11137_15_gram24 : Tree 12 := .split 0 0x0 1 10 (120626878600774) box11137_15_gram25 box11137_15_gram32
private theorem box11137_15_gram24_checked : box11137_15_gram24.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram24_run box11137_15_gram24_left_eq box11137_15_gram24_right_eq box11137_15_gram25_checked box11137_15_gram32_checked

private def box11137_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram23_right.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a085405340824032402140b498b398b197b087547682a5b17561a4b384b1849184a67498649764b25484a374a354a381a371a351a380a370a37483a24350a253a143a140a1a671a031))).map Grid.toRows)
private def box11137_15_gram37_run0 : Option (Grid 12) := box11137_15_gram37_run0Rows.map Grid.ofRows
private theorem box11137_15_gram37_run0_eq : (box11137_15_gram23_right.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a085405340824032402140b498b398b197b087547682a5b17561a4b384b1849184a67498649764b25484a374a354a381a371a351a380a370a37483a24350a253a143a140a1a671a031)) = box11137_15_gram37_run0 := by decide +kernel

private def box11137_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram37_run0.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a08540534082403240))).map Grid.toRows)
private def box11137_15_gram37_run32 : Option (Grid 12) := box11137_15_gram37_run32Rows.map Grid.ofRows
private theorem box11137_15_gram37_run32_eq : (box11137_15_gram37_run0.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a08540534082403240)) = box11137_15_gram37_run32 := by decide +kernel

private def box11137_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram37_run32.bind (run row11137Orientation.signs 5 0x40b8b496b694b052b681))).map Grid.toRows)
private def box11137_15_gram37_run64 : Option (Grid 12) := box11137_15_gram37_run64Rows.map Grid.ofRows
private theorem box11137_15_gram37_run64_eq : (box11137_15_gram37_run32.bind (run row11137Orientation.signs 5 0x40b8b496b694b052b681)) = box11137_15_gram37_run64 := by decide +kernel

private theorem box11137_15_gram37_run : box11137_15_gram23_right.bind (run row11137Orientation.signs 69 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a085405340824032402140b498b398b197b087547682a5b17561a4b384b1849184a67498649764b25484a374a354a381a371a351a380a370a37483a24350a253a143a140a1a671a031) = box11137_15_gram37_run64 :=
  run_from_eq row11137Orientation.signs 32 37 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a085405340824032402140b498b398b197b087547682a5b17561a4b384b1849184a67498649764b25484a374a354a381a371a351a380a370a37483a24350a253a143a140a1a671a031 box11137_15_gram37_run0_eq (run_from_eq row11137Orientation.signs 32 5 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a08540534082403240 box11137_15_gram37_run32_eq (box11137_15_gram37_run64_eq))

def box11137_15_gram37 : Tree 12 := .close 69 0x40b8b496b694b052b681b28140818671b1802180b0a850a8b198ba97b497b19782b561a4a9649864916482a38073a253b24350a2b05250a1b281a671867151a021a085405340824032402140b498b398b197b087547682a5b17561a4b384b1849184a67498649764b25484a374a354a381a371a351a380a370a37483a24350a253a143a140a1a671a031
private theorem box11137_15_gram37_checked : box11137_15_gram37.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram37_run (by decide +kernel)

def box11137_15_gram23 : Tree 12 := .split 6 0x9041708181a3a24343a140a1 1 10 (124019611856981) box11137_15_gram24 box11137_15_gram37
private theorem box11137_15_gram23_checked : box11137_15_gram23.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram23_run box11137_15_gram23_left_eq box11137_15_gram23_right_eq box11137_15_gram24_checked box11137_15_gram37_checked

def box11137_15_gram7 : Tree 12 := .split 0 0x0 1 10 (117234145344568) box11137_15_gram8 box11137_15_gram23
private theorem box11137_15_gram7_checked : box11137_15_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11137_15_gram7_run box11137_15_gram7_left_eq box11137_15_gram7_right_eq box11137_15_gram8_checked box11137_15_gram23_checked

private def box11137_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_15_gram6_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_15_gram38_run0 : Option (Grid 12) := box11137_15_gram38_run0Rows.map Grid.ofRows
private theorem box11137_15_gram38_run0_eq : (box11137_15_gram6_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_15_gram38_run0 := by decide +kernel

private theorem box11137_15_gram38_run : box11137_15_gram6_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_15_gram38_run0 :=
  box11137_15_gram38_run0_eq

def box11137_15_gram38 : Tree 12 := .close 1 0xa031
private theorem box11137_15_gram38_checked : box11137_15_gram38.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11137_15_gram38_run (by decide +kernel)

def box11137_15_gram6 : Tree 12 := .split 2 0x321051a3 1 10 (130805078369394) box11137_15_gram7 box11137_15_gram38
private theorem box11137_15_gram6_checked : box11137_15_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_15_gram6_run box11137_15_gram6_left_eq box11137_15_gram6_right_eq box11137_15_gram7_checked box11137_15_gram38_checked

def box11137_15_gram0 : Tree 12 := .split 9 0xb3a793a753a7ba7582a4b38493846384a083 1 10 (103663212319742) box11137_15_gram1 box11137_15_gram6
private theorem box11137_15_gram0_checked : box11137_15_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_15_start = true :=
  Tree.checkToFrom_split_eq box11137_15_gram0_run box11137_15_gram0_left_eq box11137_15_gram0_right_eq box11137_15_gram1_checked box11137_15_gram6_checked

def box11137_15 : CoherenceTree 12 := .box box11137_15_gram0

theorem box11137_15_checked : box11137_15.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11137_15_gram0)
    box11137_15_start_eq box11137_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
