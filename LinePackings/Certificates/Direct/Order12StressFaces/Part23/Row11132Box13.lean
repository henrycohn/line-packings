module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11132_13_start : Option (Grid 12) := box11132_13_startRows.map Grid.ofRows
private theorem box11132_13_start_eq : (some (angleStart row11132Pattern row11132Cuts (208590549928640, 208959985835573))) = box11132_13_start := by decide +kernel

private def box11132_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_start.bind (run row11132Orientation.signs 2 0x82a4b384))).map Grid.toRows)
private def box11132_13_gram0_run0 : Option (Grid 12) := box11132_13_gram0_run0Rows.map Grid.ofRows
private theorem box11132_13_gram0_run0_eq : (box11132_13_start.bind (run row11132Orientation.signs 2 0x82a4b384)) = box11132_13_gram0_run0 := by decide +kernel

private theorem box11132_13_gram0_run : box11132_13_start.bind (run row11132Orientation.signs 2 0x82a4b384) = box11132_13_gram0_run0 :=
  box11132_13_gram0_run0_eq

private def box11132_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram0_run0 0 0 4 7 (-129809955329371) false).map Grid.toRows)
private def box11132_13_gram0_left : Option (Grid 12) := box11132_13_gram0_leftRows.map Grid.ofRows
private theorem box11132_13_gram0_left_eq : splitChild? row11132Orientation.signs box11132_13_gram0_run0 0 0 4 7 (-129809955329371) false = box11132_13_gram0_left := by decide +kernel

private def box11132_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram0_run0 0 0 4 7 (-129809955329371) true).map Grid.toRows)
private def box11132_13_gram0_right : Option (Grid 12) := box11132_13_gram0_rightRows.map Grid.ofRows
private theorem box11132_13_gram0_right_eq : splitChild? row11132Orientation.signs box11132_13_gram0_run0 0 0 4 7 (-129809955329371) true = box11132_13_gram0_right := by decide +kernel

private theorem box11132_13_gram1_run : box11132_13_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram0_left

private def box11132_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram0_left 0 0 3 4 (72230636056537) false).map Grid.toRows)
private def box11132_13_gram1_left : Option (Grid 12) := box11132_13_gram1_leftRows.map Grid.ofRows
private theorem box11132_13_gram1_left_eq : splitChild? row11132Orientation.signs box11132_13_gram0_left 0 0 3 4 (72230636056537) false = box11132_13_gram1_left := by decide +kernel

private def box11132_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram0_left 0 0 3 4 (72230636056537) true).map Grid.toRows)
private def box11132_13_gram1_right : Option (Grid 12) := box11132_13_gram1_rightRows.map Grid.ofRows
private theorem box11132_13_gram1_right_eq : splitChild? row11132Orientation.signs box11132_13_gram0_left 0 0 3 4 (72230636056537) true = box11132_13_gram1_right := by decide +kernel

private theorem box11132_13_gram2_run : box11132_13_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram1_left

private def box11132_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram1_left 0 0 4 7 (-169384970582472) false).map Grid.toRows)
private def box11132_13_gram2_left : Option (Grid 12) := box11132_13_gram2_leftRows.map Grid.ofRows
private theorem box11132_13_gram2_left_eq : splitChild? row11132Orientation.signs box11132_13_gram1_left 0 0 4 7 (-169384970582472) false = box11132_13_gram2_left := by decide +kernel

private def box11132_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram1_left 0 0 4 7 (-169384970582472) true).map Grid.toRows)
private def box11132_13_gram2_right : Option (Grid 12) := box11132_13_gram2_rightRows.map Grid.ofRows
private theorem box11132_13_gram2_right_eq : splitChild? row11132Orientation.signs box11132_13_gram1_left 0 0 4 7 (-169384970582472) true = box11132_13_gram2_right := by decide +kernel

private def box11132_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram2_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_13_gram3_run0 : Option (Grid 12) := box11132_13_gram3_run0Rows.map Grid.ofRows
private theorem box11132_13_gram3_run0_eq : (box11132_13_gram2_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_13_gram3_run0 := by decide +kernel

private theorem box11132_13_gram3_run : box11132_13_gram2_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_13_gram3_run0 :=
  box11132_13_gram3_run0_eq

def box11132_13_gram3 : Tree 12 := .close 1 0x7041
private theorem box11132_13_gram3_checked : box11132_13_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram3_run (by decide +kernel)

private theorem box11132_13_gram4_run : box11132_13_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram2_right

private def box11132_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram2_right 0 0 3 4 (49956464079432) false).map Grid.toRows)
private def box11132_13_gram4_left : Option (Grid 12) := box11132_13_gram4_leftRows.map Grid.ofRows
private theorem box11132_13_gram4_left_eq : splitChild? row11132Orientation.signs box11132_13_gram2_right 0 0 3 4 (49956464079432) false = box11132_13_gram4_left := by decide +kernel

private def box11132_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram2_right 0 0 3 4 (49956464079432) true).map Grid.toRows)
private def box11132_13_gram4_right : Option (Grid 12) := box11132_13_gram4_rightRows.map Grid.ofRows
private theorem box11132_13_gram4_right_eq : splitChild? row11132Orientation.signs box11132_13_gram2_right 0 0 3 4 (49956464079432) true = box11132_13_gram4_right := by decide +kernel

private theorem box11132_13_gram5_run : box11132_13_gram4_left.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram4_left :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram4_left

private def box11132_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram4_left 0 0 4 7 (-149597462955922) false).map Grid.toRows)
private def box11132_13_gram5_left : Option (Grid 12) := box11132_13_gram5_leftRows.map Grid.ofRows
private theorem box11132_13_gram5_left_eq : splitChild? row11132Orientation.signs box11132_13_gram4_left 0 0 4 7 (-149597462955922) false = box11132_13_gram5_left := by decide +kernel

private def box11132_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram4_left 0 0 4 7 (-149597462955922) true).map Grid.toRows)
private def box11132_13_gram5_right : Option (Grid 12) := box11132_13_gram5_rightRows.map Grid.ofRows
private theorem box11132_13_gram5_right_eq : splitChild? row11132Orientation.signs box11132_13_gram4_left 0 0 4 7 (-149597462955922) true = box11132_13_gram5_right := by decide +kernel

private def box11132_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram5_left.bind (run row11132Orientation.signs 4 0xa964a67493749764))).map Grid.toRows)
private def box11132_13_gram6_run0 : Option (Grid 12) := box11132_13_gram6_run0Rows.map Grid.ofRows
private theorem box11132_13_gram6_run0_eq : (box11132_13_gram5_left.bind (run row11132Orientation.signs 4 0xa964a67493749764)) = box11132_13_gram6_run0 := by decide +kernel

private theorem box11132_13_gram6_run : box11132_13_gram5_left.bind (run row11132Orientation.signs 4 0xa964a67493749764) = box11132_13_gram6_run0 :=
  box11132_13_gram6_run0_eq

private def box11132_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram6_run0 0 0 3 4 (38819378090880) false).map Grid.toRows)
private def box11132_13_gram6_left : Option (Grid 12) := box11132_13_gram6_leftRows.map Grid.ofRows
private theorem box11132_13_gram6_left_eq : splitChild? row11132Orientation.signs box11132_13_gram6_run0 0 0 3 4 (38819378090880) false = box11132_13_gram6_left := by decide +kernel

private def box11132_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram6_run0 0 0 3 4 (38819378090880) true).map Grid.toRows)
private def box11132_13_gram6_right : Option (Grid 12) := box11132_13_gram6_rightRows.map Grid.ofRows
private theorem box11132_13_gram6_right_eq : splitChild? row11132Orientation.signs box11132_13_gram6_run0 0 0 3 4 (38819378090880) true = box11132_13_gram6_right := by decide +kernel

private def box11132_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram6_left.bind (run row11132Orientation.signs 4 0x9364874386436341))).map Grid.toRows)
private def box11132_13_gram7_run0 : Option (Grid 12) := box11132_13_gram7_run0Rows.map Grid.ofRows
private theorem box11132_13_gram7_run0_eq : (box11132_13_gram6_left.bind (run row11132Orientation.signs 4 0x9364874386436341)) = box11132_13_gram7_run0 := by decide +kernel

private theorem box11132_13_gram7_run : box11132_13_gram6_left.bind (run row11132Orientation.signs 4 0x9364874386436341) = box11132_13_gram7_run0 :=
  box11132_13_gram7_run0_eq

private def box11132_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram7_run0 0 0 4 7 (-159491216769197) false).map Grid.toRows)
private def box11132_13_gram7_left : Option (Grid 12) := box11132_13_gram7_leftRows.map Grid.ofRows
private theorem box11132_13_gram7_left_eq : splitChild? row11132Orientation.signs box11132_13_gram7_run0 0 0 4 7 (-159491216769197) false = box11132_13_gram7_left := by decide +kernel

private def box11132_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram7_run0 0 0 4 7 (-159491216769197) true).map Grid.toRows)
private def box11132_13_gram7_right : Option (Grid 12) := box11132_13_gram7_rightRows.map Grid.ofRows
private theorem box11132_13_gram7_right_eq : splitChild? row11132Orientation.signs box11132_13_gram7_run0 0 0 4 7 (-159491216769197) true = box11132_13_gram7_right := by decide +kernel

private def box11132_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram7_left.bind (run row11132Orientation.signs 14 0x43b993a7b384a38484b9b49898a787a484b998a7a964a67497648743))).map Grid.toRows)
private def box11132_13_gram8_run0 : Option (Grid 12) := box11132_13_gram8_run0Rows.map Grid.ofRows
private theorem box11132_13_gram8_run0_eq : (box11132_13_gram7_left.bind (run row11132Orientation.signs 14 0x43b993a7b384a38484b9b49898a787a484b998a7a964a67497648743)) = box11132_13_gram8_run0 := by decide +kernel

private theorem box11132_13_gram8_run : box11132_13_gram7_left.bind (run row11132Orientation.signs 14 0x43b993a7b384a38484b9b49898a787a484b998a7a964a67497648743) = box11132_13_gram8_run0 :=
  box11132_13_gram8_run0_eq

def box11132_13_gram8 : Tree 12 := .close 14 0x43b993a7b384a38484b9b49898a787a484b998a7a964a67497648743
private theorem box11132_13_gram8_checked : box11132_13_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram8_run (by decide +kernel)

private def box11132_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram7_right.bind (run row11132Orientation.signs 16 0x43b993a7b384a384b49384b9b39893a7a384986484b998a7a96486a7a6749764))).map Grid.toRows)
private def box11132_13_gram9_run0 : Option (Grid 12) := box11132_13_gram9_run0Rows.map Grid.ofRows
private theorem box11132_13_gram9_run0_eq : (box11132_13_gram7_right.bind (run row11132Orientation.signs 16 0x43b993a7b384a384b49384b9b39893a7a384986484b998a7a96486a7a6749764)) = box11132_13_gram9_run0 := by decide +kernel

private theorem box11132_13_gram9_run : box11132_13_gram7_right.bind (run row11132Orientation.signs 16 0x43b993a7b384a384b49384b9b39893a7a384986484b998a7a96486a7a6749764) = box11132_13_gram9_run0 :=
  box11132_13_gram9_run0_eq

def box11132_13_gram9 : Tree 12 := .close 16 0x43b993a7b384a384b49384b9b39893a7a384986484b998a7a96486a7a6749764
private theorem box11132_13_gram9_checked : box11132_13_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram9_run (by decide +kernel)

def box11132_13_gram7 : Tree 12 := .split 4 0x9364874386436341 4 7 (-159491216769197) box11132_13_gram8 box11132_13_gram9
private theorem box11132_13_gram7_checked : box11132_13_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram7_run box11132_13_gram7_left_eq box11132_13_gram7_right_eq box11132_13_gram8_checked box11132_13_gram9_checked

private def box11132_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram6_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031))).map Grid.toRows)
private def box11132_13_gram10_run0 : Option (Grid 12) := box11132_13_gram10_run0Rows.map Grid.ofRows
private theorem box11132_13_gram10_run0_eq : (box11132_13_gram6_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031)) = box11132_13_gram10_run0 := by decide +kernel

private theorem box11132_13_gram10_run : box11132_13_gram6_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031) = box11132_13_gram10_run0 :=
  box11132_13_gram10_run0_eq

private def box11132_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram10_run0 0 0 4 7 (-159491216769197) false).map Grid.toRows)
private def box11132_13_gram10_left : Option (Grid 12) := box11132_13_gram10_leftRows.map Grid.ofRows
private theorem box11132_13_gram10_left_eq : splitChild? row11132Orientation.signs box11132_13_gram10_run0 0 0 4 7 (-159491216769197) false = box11132_13_gram10_left := by decide +kernel

private def box11132_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram10_run0 0 0 4 7 (-159491216769197) true).map Grid.toRows)
private def box11132_13_gram10_right : Option (Grid 12) := box11132_13_gram10_rightRows.map Grid.ofRows
private theorem box11132_13_gram10_right_eq : splitChild? row11132Orientation.signs box11132_13_gram10_run0 0 0 4 7 (-159491216769197) true = box11132_13_gram10_right := by decide +kernel

private def box11132_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram10_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_13_gram11_run0 : Option (Grid 12) := box11132_13_gram11_run0Rows.map Grid.ofRows
private theorem box11132_13_gram11_run0_eq : (box11132_13_gram10_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_13_gram11_run0 := by decide +kernel

private theorem box11132_13_gram11_run : box11132_13_gram10_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_13_gram11_run0 :=
  box11132_13_gram11_run0_eq

def box11132_13_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_13_gram11_checked : box11132_13_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram11_run (by decide +kernel)

private def box11132_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram10_right.bind (run row11132Orientation.signs 32 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194b184a184b08460848143b0438043b4824280824084b9b49898a782b5a964b0838643b243804384b985a9b498b39898a786a763a7a974a674a374937491749764))).map Grid.toRows)
private def box11132_13_gram12_run0 : Option (Grid 12) := box11132_13_gram12_run0Rows.map Grid.ofRows
private theorem box11132_13_gram12_run0_eq : (box11132_13_gram10_right.bind (run row11132Orientation.signs 32 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194b184a184b08460848143b0438043b4824280824084b9b49898a782b5a964b0838643b243804384b985a9b498b39898a786a763a7a974a674a374937491749764)) = box11132_13_gram12_run0 := by decide +kernel

private def box11132_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram12_run0.bind (run row11132Orientation.signs 12 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194))).map Grid.toRows)
private def box11132_13_gram12_run32 : Option (Grid 12) := box11132_13_gram12_run32Rows.map Grid.ofRows
private theorem box11132_13_gram12_run32_eq : (box11132_13_gram12_run0.bind (run row11132Orientation.signs 12 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194)) = box11132_13_gram12_run32 := by decide +kernel

private theorem box11132_13_gram12_run : box11132_13_gram10_right.bind (run row11132Orientation.signs 44 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194b184a184b08460848143b0438043b4824280824084b9b49898a782b5a964b0838643b243804384b985a9b498b39898a786a763a7a974a674a374937491749764) = box11132_13_gram12_run32 :=
  run_from_eq row11132Orientation.signs 32 12 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194b184a184b08460848143b0438043b4824280824084b9b49898a782b5a964b0838643b243804384b985a9b498b39898a786a763a7a974a674a374937491749764 box11132_13_gram12_run0_eq (box11132_13_gram12_run32_eq)

def box11132_13_gram12 : Tree 12 := .close 44 0x10b8b19898a781b6b186b08698b487a486a461a4b694b194b184a184b08460848143b0438043b4824280824084b9b49898a782b5a964b0838643b243804384b985a9b498b39898a786a763a7a974a674a374937491749764
private theorem box11132_13_gram12_checked : box11132_13_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram12_run (by decide +kernel)

def box11132_13_gram10 : Tree 12 := .split 6 0x324084b998a7936487434031 4 7 (-159491216769197) box11132_13_gram11 box11132_13_gram12
private theorem box11132_13_gram10_checked : box11132_13_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram10_run box11132_13_gram10_left_eq box11132_13_gram10_right_eq box11132_13_gram11_checked box11132_13_gram12_checked

def box11132_13_gram6 : Tree 12 := .split 4 0xa964a67493749764 3 4 (38819378090880) box11132_13_gram7 box11132_13_gram10
private theorem box11132_13_gram6_checked : box11132_13_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram6_run box11132_13_gram6_left_eq box11132_13_gram6_right_eq box11132_13_gram7_checked box11132_13_gram10_checked

private def box11132_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram5_right.bind (run row11132Orientation.signs 3 0xa964a6749764))).map Grid.toRows)
private def box11132_13_gram13_run0 : Option (Grid 12) := box11132_13_gram13_run0Rows.map Grid.ofRows
private theorem box11132_13_gram13_run0_eq : (box11132_13_gram5_right.bind (run row11132Orientation.signs 3 0xa964a6749764)) = box11132_13_gram13_run0 := by decide +kernel

private theorem box11132_13_gram13_run : box11132_13_gram5_right.bind (run row11132Orientation.signs 3 0xa964a6749764) = box11132_13_gram13_run0 :=
  box11132_13_gram13_run0_eq

private def box11132_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram13_run0 0 0 3 4 (38819378090880) false).map Grid.toRows)
private def box11132_13_gram13_left : Option (Grid 12) := box11132_13_gram13_leftRows.map Grid.ofRows
private theorem box11132_13_gram13_left_eq : splitChild? row11132Orientation.signs box11132_13_gram13_run0 0 0 3 4 (38819378090880) false = box11132_13_gram13_left := by decide +kernel

private def box11132_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram13_run0 0 0 3 4 (38819378090880) true).map Grid.toRows)
private def box11132_13_gram13_right : Option (Grid 12) := box11132_13_gram13_rightRows.map Grid.ofRows
private theorem box11132_13_gram13_right_eq : splitChild? row11132Orientation.signs box11132_13_gram13_run0 0 0 3 4 (38819378090880) true = box11132_13_gram13_right := by decide +kernel

private def box11132_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram13_left.bind (run row11132Orientation.signs 15 0x84b9986484b986a79864874384b998a786a7874384b998a7874386436341))).map Grid.toRows)
private def box11132_13_gram14_run0 : Option (Grid 12) := box11132_13_gram14_run0Rows.map Grid.ofRows
private theorem box11132_13_gram14_run0_eq : (box11132_13_gram13_left.bind (run row11132Orientation.signs 15 0x84b9986484b986a79864874384b998a786a7874384b998a7874386436341)) = box11132_13_gram14_run0 := by decide +kernel

private theorem box11132_13_gram14_run : box11132_13_gram13_left.bind (run row11132Orientation.signs 15 0x84b9986484b986a79864874384b998a786a7874384b998a7874386436341) = box11132_13_gram14_run0 :=
  box11132_13_gram14_run0_eq

def box11132_13_gram14 : Tree 12 := .close 15 0x84b9986484b986a79864874384b998a786a7874384b998a7874386436341
private theorem box11132_13_gram14_checked : box11132_13_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram14_run (by decide +kernel)

private def box11132_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram13_right.bind (run row11132Orientation.signs 6 0x324084b998a7938487434031))).map Grid.toRows)
private def box11132_13_gram15_run0 : Option (Grid 12) := box11132_13_gram15_run0Rows.map Grid.ofRows
private theorem box11132_13_gram15_run0_eq : (box11132_13_gram13_right.bind (run row11132Orientation.signs 6 0x324084b998a7938487434031)) = box11132_13_gram15_run0 := by decide +kernel

private theorem box11132_13_gram15_run : box11132_13_gram13_right.bind (run row11132Orientation.signs 6 0x324084b998a7938487434031) = box11132_13_gram15_run0 :=
  box11132_13_gram15_run0_eq

private def box11132_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram15_run0 0 0 4 7 (-139703709142647) false).map Grid.toRows)
private def box11132_13_gram15_left : Option (Grid 12) := box11132_13_gram15_leftRows.map Grid.ofRows
private theorem box11132_13_gram15_left_eq : splitChild? row11132Orientation.signs box11132_13_gram15_run0 0 0 4 7 (-139703709142647) false = box11132_13_gram15_left := by decide +kernel

private def box11132_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram15_run0 0 0 4 7 (-139703709142647) true).map Grid.toRows)
private def box11132_13_gram15_right : Option (Grid 12) := box11132_13_gram15_rightRows.map Grid.ofRows
private theorem box11132_13_gram15_right_eq : splitChild? row11132Orientation.signs box11132_13_gram15_run0 0 0 4 7 (-139703709142647) true = box11132_13_gram15_right := by decide +kernel

private def box11132_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram15_left.bind (run row11132Orientation.signs 32 0xb38686b5b694b394b3849364b643b4826532428053a8b49863a782b5a38498648643b24382438043536284b985a9b498b39898a793a763a7a384a964a364936484b998a786a765a7a67497648743))).map Grid.toRows)
private def box11132_13_gram16_run0 : Option (Grid 12) := box11132_13_gram16_run0Rows.map Grid.ofRows
private theorem box11132_13_gram16_run0_eq : (box11132_13_gram15_left.bind (run row11132Orientation.signs 32 0xb38686b5b694b394b3849364b643b4826532428053a8b49863a782b5a38498648643b24382438043536284b985a9b498b39898a793a763a7a384a964a364936484b998a786a765a7a67497648743)) = box11132_13_gram16_run0 := by decide +kernel

private def box11132_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram16_run0.bind (run row11132Orientation.signs 7 0xb38686b5b694b394b3849364b643))).map Grid.toRows)
private def box11132_13_gram16_run32 : Option (Grid 12) := box11132_13_gram16_run32Rows.map Grid.ofRows
private theorem box11132_13_gram16_run32_eq : (box11132_13_gram16_run0.bind (run row11132Orientation.signs 7 0xb38686b5b694b394b3849364b643)) = box11132_13_gram16_run32 := by decide +kernel

private theorem box11132_13_gram16_run : box11132_13_gram15_left.bind (run row11132Orientation.signs 39 0xb38686b5b694b394b3849364b643b4826532428053a8b49863a782b5a38498648643b24382438043536284b985a9b498b39898a793a763a7a384a964a364936484b998a786a765a7a67497648743) = box11132_13_gram16_run32 :=
  run_from_eq row11132Orientation.signs 32 7 0xb38686b5b694b394b3849364b643b4826532428053a8b49863a782b5a38498648643b24382438043536284b985a9b498b39898a793a763a7a384a964a364936484b998a786a765a7a67497648743 box11132_13_gram16_run0_eq (box11132_13_gram16_run32_eq)

def box11132_13_gram16 : Tree 12 := .close 39 0xb38686b5b694b394b3849364b643b4826532428053a8b49863a782b5a38498648643b24382438043536284b985a9b498b39898a793a763a7a384a964a364936484b998a786a765a7a67497648743
private theorem box11132_13_gram16_checked : box11132_13_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram16_run (by decide +kernel)

private def box11132_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram15_right.bind (run row11132Orientation.signs 4 0x84b998a797648743))).map Grid.toRows)
private def box11132_13_gram17_run0 : Option (Grid 12) := box11132_13_gram17_run0Rows.map Grid.ofRows
private theorem box11132_13_gram17_run0_eq : (box11132_13_gram15_right.bind (run row11132Orientation.signs 4 0x84b998a797648743)) = box11132_13_gram17_run0 := by decide +kernel

private theorem box11132_13_gram17_run : box11132_13_gram15_right.bind (run row11132Orientation.signs 4 0x84b998a797648743) = box11132_13_gram17_run0 :=
  box11132_13_gram17_run0_eq

def box11132_13_gram17 : Tree 12 := .close 4 0x84b998a797648743
private theorem box11132_13_gram17_checked : box11132_13_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram17_run (by decide +kernel)

def box11132_13_gram15 : Tree 12 := .split 6 0x324084b998a7938487434031 4 7 (-139703709142647) box11132_13_gram16 box11132_13_gram17
private theorem box11132_13_gram15_checked : box11132_13_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram15_run box11132_13_gram15_left_eq box11132_13_gram15_right_eq box11132_13_gram16_checked box11132_13_gram17_checked

def box11132_13_gram13 : Tree 12 := .split 3 0xa964a6749764 3 4 (38819378090880) box11132_13_gram14 box11132_13_gram15
private theorem box11132_13_gram13_checked : box11132_13_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram13_run box11132_13_gram13_left_eq box11132_13_gram13_right_eq box11132_13_gram14_checked box11132_13_gram15_checked

def box11132_13_gram5 : Tree 12 := .split 0 0x0 4 7 (-149597462955922) box11132_13_gram6 box11132_13_gram13
private theorem box11132_13_gram5_checked : box11132_13_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram5_run box11132_13_gram5_left_eq box11132_13_gram5_right_eq box11132_13_gram6_checked box11132_13_gram13_checked

private theorem box11132_13_gram18_run : box11132_13_gram4_right.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram4_right :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram4_right

private def box11132_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram4_right 0 0 4 7 (-149597462955922) false).map Grid.toRows)
private def box11132_13_gram18_left : Option (Grid 12) := box11132_13_gram18_leftRows.map Grid.ofRows
private theorem box11132_13_gram18_left_eq : splitChild? row11132Orientation.signs box11132_13_gram4_right 0 0 4 7 (-149597462955922) false = box11132_13_gram18_left := by decide +kernel

private def box11132_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram4_right 0 0 4 7 (-149597462955922) true).map Grid.toRows)
private def box11132_13_gram18_right : Option (Grid 12) := box11132_13_gram18_rightRows.map Grid.ofRows
private theorem box11132_13_gram18_right_eq : splitChild? row11132Orientation.signs box11132_13_gram4_right 0 0 4 7 (-149597462955922) true = box11132_13_gram18_right := by decide +kernel

private def box11132_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram18_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_13_gram19_run0 : Option (Grid 12) := box11132_13_gram19_run0Rows.map Grid.ofRows
private theorem box11132_13_gram19_run0_eq : (box11132_13_gram18_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_13_gram19_run0 := by decide +kernel

private theorem box11132_13_gram19_run : box11132_13_gram18_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_13_gram19_run0 :=
  box11132_13_gram19_run0_eq

def box11132_13_gram19 : Tree 12 := .close 1 0x7043
private theorem box11132_13_gram19_checked : box11132_13_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram19_run (by decide +kernel)

private def box11132_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram18_right.bind (run row11132Orientation.signs 4 0x9384a964a6749764))).map Grid.toRows)
private def box11132_13_gram20_run0 : Option (Grid 12) := box11132_13_gram20_run0Rows.map Grid.ofRows
private theorem box11132_13_gram20_run0_eq : (box11132_13_gram18_right.bind (run row11132Orientation.signs 4 0x9384a964a6749764)) = box11132_13_gram20_run0 := by decide +kernel

private theorem box11132_13_gram20_run : box11132_13_gram18_right.bind (run row11132Orientation.signs 4 0x9384a964a6749764) = box11132_13_gram20_run0 :=
  box11132_13_gram20_run0_eq

private def box11132_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram20_run0 0 0 3 4 (61093550067984) false).map Grid.toRows)
private def box11132_13_gram20_left : Option (Grid 12) := box11132_13_gram20_leftRows.map Grid.ofRows
private theorem box11132_13_gram20_left_eq : splitChild? row11132Orientation.signs box11132_13_gram20_run0 0 0 3 4 (61093550067984) false = box11132_13_gram20_left := by decide +kernel

private def box11132_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram20_run0 0 0 3 4 (61093550067984) true).map Grid.toRows)
private def box11132_13_gram20_right : Option (Grid 12) := box11132_13_gram20_rightRows.map Grid.ofRows
private theorem box11132_13_gram20_right_eq : splitChild? row11132Orientation.signs box11132_13_gram20_run0 0 0 3 4 (61093550067984) true = box11132_13_gram20_right := by decide +kernel

private def box11132_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram20_left.bind (run row11132Orientation.signs 8 0x93646384324084b998a786a787434031))).map Grid.toRows)
private def box11132_13_gram21_run0 : Option (Grid 12) := box11132_13_gram21_run0Rows.map Grid.ofRows
private theorem box11132_13_gram21_run0_eq : (box11132_13_gram20_left.bind (run row11132Orientation.signs 8 0x93646384324084b998a786a787434031)) = box11132_13_gram21_run0 := by decide +kernel

private theorem box11132_13_gram21_run : box11132_13_gram20_left.bind (run row11132Orientation.signs 8 0x93646384324084b998a786a787434031) = box11132_13_gram21_run0 :=
  box11132_13_gram21_run0_eq

private def box11132_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram21_run0 0 0 4 7 (-139703709142647) false).map Grid.toRows)
private def box11132_13_gram21_left : Option (Grid 12) := box11132_13_gram21_leftRows.map Grid.ofRows
private theorem box11132_13_gram21_left_eq : splitChild? row11132Orientation.signs box11132_13_gram21_run0 0 0 4 7 (-139703709142647) false = box11132_13_gram21_left := by decide +kernel

private def box11132_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram21_run0 0 0 4 7 (-139703709142647) true).map Grid.toRows)
private def box11132_13_gram21_right : Option (Grid 12) := box11132_13_gram21_rightRows.map Grid.ofRows
private theorem box11132_13_gram21_right_eq : splitChild? row11132Orientation.signs box11132_13_gram21_run0 0 0 4 7 (-139703709142647) true = box11132_13_gram21_right := by decide +kernel

private def box11132_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram21_left.bind (run row11132Orientation.signs 25 0xb18686a4b694b194b184b482824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743))).map Grid.toRows)
private def box11132_13_gram22_run0 : Option (Grid 12) := box11132_13_gram22_run0Rows.map Grid.ofRows
private theorem box11132_13_gram22_run0_eq : (box11132_13_gram21_left.bind (run row11132Orientation.signs 25 0xb18686a4b694b194b184b482824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743)) = box11132_13_gram22_run0 := by decide +kernel

private theorem box11132_13_gram22_run : box11132_13_gram21_left.bind (run row11132Orientation.signs 25 0xb18686a4b694b194b184b482824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743) = box11132_13_gram22_run0 :=
  box11132_13_gram22_run0_eq

def box11132_13_gram22 : Tree 12 := .close 25 0xb18686a4b694b194b184b482824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743
private theorem box11132_13_gram22_checked : box11132_13_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram22_run (by decide +kernel)

private def box11132_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram21_right.bind (run row11132Orientation.signs 32 0x31b993b891b8b398b18698b4b694b394b194b1849184986493648143b4824280824084b9b49898a782b56384a964b243804384b985a9b498b39898a786a7a6749764))).map Grid.toRows)
private def box11132_13_gram23_run0 : Option (Grid 12) := box11132_13_gram23_run0Rows.map Grid.ofRows
private theorem box11132_13_gram23_run0_eq : (box11132_13_gram21_right.bind (run row11132Orientation.signs 32 0x31b993b891b8b398b18698b4b694b394b194b1849184986493648143b4824280824084b9b49898a782b56384a964b243804384b985a9b498b39898a786a7a6749764)) = box11132_13_gram23_run0 := by decide +kernel

private def box11132_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram23_run0.bind (run row11132Orientation.signs 1 0x31b9))).map Grid.toRows)
private def box11132_13_gram23_run32 : Option (Grid 12) := box11132_13_gram23_run32Rows.map Grid.ofRows
private theorem box11132_13_gram23_run32_eq : (box11132_13_gram23_run0.bind (run row11132Orientation.signs 1 0x31b9)) = box11132_13_gram23_run32 := by decide +kernel

private theorem box11132_13_gram23_run : box11132_13_gram21_right.bind (run row11132Orientation.signs 33 0x31b993b891b8b398b18698b4b694b394b194b1849184986493648143b4824280824084b9b49898a782b56384a964b243804384b985a9b498b39898a786a7a6749764) = box11132_13_gram23_run32 :=
  run_from_eq row11132Orientation.signs 32 1 0x31b993b891b8b398b18698b4b694b394b194b1849184986493648143b4824280824084b9b49898a782b56384a964b243804384b985a9b498b39898a786a7a6749764 box11132_13_gram23_run0_eq (box11132_13_gram23_run32_eq)

def box11132_13_gram23 : Tree 12 := .close 33 0x31b993b891b8b398b18698b4b694b394b194b1849184986493648143b4824280824084b9b49898a782b56384a964b243804384b985a9b498b39898a786a7a6749764
private theorem box11132_13_gram23_checked : box11132_13_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram23_run (by decide +kernel)

def box11132_13_gram21 : Tree 12 := .split 8 0x93646384324084b998a786a787434031 4 7 (-139703709142647) box11132_13_gram22 box11132_13_gram23
private theorem box11132_13_gram21_checked : box11132_13_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram21_run box11132_13_gram21_left_eq box11132_13_gram21_right_eq box11132_13_gram22_checked box11132_13_gram23_checked

private def box11132_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram20_right.bind (run row11132Orientation.signs 31 0x84b99864b482824084b982b598648643b243804384b985a9b498b39863a79864a36484b9986493648643324084b993b898a786a763a7b384a36487434031))).map Grid.toRows)
private def box11132_13_gram24_run0 : Option (Grid 12) := box11132_13_gram24_run0Rows.map Grid.ofRows
private theorem box11132_13_gram24_run0_eq : (box11132_13_gram20_right.bind (run row11132Orientation.signs 31 0x84b99864b482824084b982b598648643b243804384b985a9b498b39863a79864a36484b9986493648643324084b993b898a786a763a7b384a36487434031)) = box11132_13_gram24_run0 := by decide +kernel

private theorem box11132_13_gram24_run : box11132_13_gram20_right.bind (run row11132Orientation.signs 31 0x84b99864b482824084b982b598648643b243804384b985a9b498b39863a79864a36484b9986493648643324084b993b898a786a763a7b384a36487434031) = box11132_13_gram24_run0 :=
  box11132_13_gram24_run0_eq

def box11132_13_gram24 : Tree 12 := .close 31 0x84b99864b482824084b982b598648643b243804384b985a9b498b39863a79864a36484b9986493648643324084b993b898a786a763a7b384a36487434031
private theorem box11132_13_gram24_checked : box11132_13_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram24_run (by decide +kernel)

def box11132_13_gram20 : Tree 12 := .split 4 0x9384a964a6749764 3 4 (61093550067984) box11132_13_gram21 box11132_13_gram24
private theorem box11132_13_gram20_checked : box11132_13_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram20_run box11132_13_gram20_left_eq box11132_13_gram20_right_eq box11132_13_gram21_checked box11132_13_gram24_checked

def box11132_13_gram18 : Tree 12 := .split 0 0x0 4 7 (-149597462955922) box11132_13_gram19 box11132_13_gram20
private theorem box11132_13_gram18_checked : box11132_13_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram18_run box11132_13_gram18_left_eq box11132_13_gram18_right_eq box11132_13_gram19_checked box11132_13_gram20_checked

def box11132_13_gram4 : Tree 12 := .split 0 0x0 3 4 (49956464079432) box11132_13_gram5 box11132_13_gram18
private theorem box11132_13_gram4_checked : box11132_13_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram4_run box11132_13_gram4_left_eq box11132_13_gram4_right_eq box11132_13_gram5_checked box11132_13_gram18_checked

def box11132_13_gram2 : Tree 12 := .split 0 0x0 4 7 (-169384970582472) box11132_13_gram3 box11132_13_gram4
private theorem box11132_13_gram2_checked : box11132_13_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram2_run box11132_13_gram2_left_eq box11132_13_gram2_right_eq box11132_13_gram3_checked box11132_13_gram4_checked

private def box11132_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram1_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_13_gram25_run0 : Option (Grid 12) := box11132_13_gram25_run0Rows.map Grid.ofRows
private theorem box11132_13_gram25_run0_eq : (box11132_13_gram1_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_13_gram25_run0 := by decide +kernel

private theorem box11132_13_gram25_run : box11132_13_gram1_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_13_gram25_run0 :=
  box11132_13_gram25_run0_eq

def box11132_13_gram25 : Tree 12 := .close 1 0x7043
private theorem box11132_13_gram25_checked : box11132_13_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram25_run (by decide +kernel)

def box11132_13_gram1 : Tree 12 := .split 0 0x0 3 4 (72230636056537) box11132_13_gram2 box11132_13_gram25
private theorem box11132_13_gram1_checked : box11132_13_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram1_run box11132_13_gram1_left_eq box11132_13_gram1_right_eq box11132_13_gram2_checked box11132_13_gram25_checked

private def box11132_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_13_gram26_run0 : Option (Grid 12) := box11132_13_gram26_run0Rows.map Grid.ofRows
private theorem box11132_13_gram26_run0_eq : (box11132_13_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_13_gram26_run0 := by decide +kernel

private theorem box11132_13_gram26_run : box11132_13_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_13_gram26_run0 :=
  box11132_13_gram26_run0_eq

private def box11132_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram26_run0 0 0 3 4 (81527440542686) false).map Grid.toRows)
private def box11132_13_gram26_left : Option (Grid 12) := box11132_13_gram26_leftRows.map Grid.ofRows
private theorem box11132_13_gram26_left_eq : splitChild? row11132Orientation.signs box11132_13_gram26_run0 0 0 3 4 (81527440542686) false = box11132_13_gram26_left := by decide +kernel

private def box11132_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram26_run0 0 0 3 4 (81527440542686) true).map Grid.toRows)
private def box11132_13_gram26_right : Option (Grid 12) := box11132_13_gram26_rightRows.map Grid.ofRows
private theorem box11132_13_gram26_right_eq : splitChild? row11132Orientation.signs box11132_13_gram26_run0 0 0 3 4 (81527440542686) true = box11132_13_gram26_right := by decide +kernel

private theorem box11132_13_gram27_run : box11132_13_gram26_left.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram26_left :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram26_left

private def box11132_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram26_left 0 0 4 7 (-90234940076270) false).map Grid.toRows)
private def box11132_13_gram27_left : Option (Grid 12) := box11132_13_gram27_leftRows.map Grid.ofRows
private theorem box11132_13_gram27_left_eq : splitChild? row11132Orientation.signs box11132_13_gram26_left 0 0 4 7 (-90234940076270) false = box11132_13_gram27_left := by decide +kernel

private def box11132_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram26_left 0 0 4 7 (-90234940076270) true).map Grid.toRows)
private def box11132_13_gram27_right : Option (Grid 12) := box11132_13_gram27_rightRows.map Grid.ofRows
private theorem box11132_13_gram27_right_eq : splitChild? row11132Orientation.signs box11132_13_gram26_left 0 0 4 7 (-90234940076270) true = box11132_13_gram27_right := by decide +kernel

private theorem box11132_13_gram28_run : box11132_13_gram27_left.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram27_left :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram27_left

private def box11132_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram27_left 0 0 3 4 (54604866322507) false).map Grid.toRows)
private def box11132_13_gram28_left : Option (Grid 12) := box11132_13_gram28_leftRows.map Grid.ofRows
private theorem box11132_13_gram28_left_eq : splitChild? row11132Orientation.signs box11132_13_gram27_left 0 0 3 4 (54604866322507) false = box11132_13_gram28_left := by decide +kernel

private def box11132_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram27_left 0 0 3 4 (54604866322507) true).map Grid.toRows)
private def box11132_13_gram28_right : Option (Grid 12) := box11132_13_gram28_rightRows.map Grid.ofRows
private theorem box11132_13_gram28_right_eq : splitChild? row11132Orientation.signs box11132_13_gram27_left 0 0 3 4 (54604866322507) true = box11132_13_gram28_right := by decide +kernel

private theorem box11132_13_gram29_run : box11132_13_gram28_left.bind (run row11132Orientation.signs 0 0x0) = box11132_13_gram28_left :=
  run_from_zero row11132Orientation.signs 0 box11132_13_gram28_left

private def box11132_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram28_left 0 0 4 7 (-110022447702821) false).map Grid.toRows)
private def box11132_13_gram29_left : Option (Grid 12) := box11132_13_gram29_leftRows.map Grid.ofRows
private theorem box11132_13_gram29_left_eq : splitChild? row11132Orientation.signs box11132_13_gram28_left 0 0 4 7 (-110022447702821) false = box11132_13_gram29_left := by decide +kernel

private def box11132_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram28_left 0 0 4 7 (-110022447702821) true).map Grid.toRows)
private def box11132_13_gram29_right : Option (Grid 12) := box11132_13_gram29_rightRows.map Grid.ofRows
private theorem box11132_13_gram29_right_eq : splitChild? row11132Orientation.signs box11132_13_gram28_left 0 0 4 7 (-110022447702821) true = box11132_13_gram29_right := by decide +kernel

private def box11132_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram29_left.bind (run row11132Orientation.signs 10 0x82b5a964b25465a754a7a6748574917497647264))).map Grid.toRows)
private def box11132_13_gram30_run0 : Option (Grid 12) := box11132_13_gram30_run0Rows.map Grid.ofRows
private theorem box11132_13_gram30_run0_eq : (box11132_13_gram29_left.bind (run row11132Orientation.signs 10 0x82b5a964b25465a754a7a6748574917497647264)) = box11132_13_gram30_run0 := by decide +kernel

private theorem box11132_13_gram30_run : box11132_13_gram29_left.bind (run row11132Orientation.signs 10 0x82b5a964b25465a754a7a6748574917497647264) = box11132_13_gram30_run0 :=
  box11132_13_gram30_run0_eq

private def box11132_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram30_run0 0 0 3 4 (41143579212417) false).map Grid.toRows)
private def box11132_13_gram30_left : Option (Grid 12) := box11132_13_gram30_leftRows.map Grid.ofRows
private theorem box11132_13_gram30_left_eq : splitChild? row11132Orientation.signs box11132_13_gram30_run0 0 0 3 4 (41143579212417) false = box11132_13_gram30_left := by decide +kernel

private def box11132_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram30_run0 0 0 3 4 (41143579212417) true).map Grid.toRows)
private def box11132_13_gram30_right : Option (Grid 12) := box11132_13_gram30_rightRows.map Grid.ofRows
private theorem box11132_13_gram30_right_eq : splitChild? row11132Orientation.signs box11132_13_gram30_run0 0 0 3 4 (41143579212417) true = box11132_13_gram30_right := by decide +kernel

private def box11132_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram30_left.bind (run row11132Orientation.signs 27 0xa743a3823261213032a863a7a376a27682b532a472848574a37463748274b254874384b998a763a75487a38782b57284857487436341))).map Grid.toRows)
private def box11132_13_gram31_run0 : Option (Grid 12) := box11132_13_gram31_run0Rows.map Grid.ofRows
private theorem box11132_13_gram31_run0_eq : (box11132_13_gram30_left.bind (run row11132Orientation.signs 27 0xa743a3823261213032a863a7a376a27682b532a472848574a37463748274b254874384b998a763a75487a38782b57284857487436341)) = box11132_13_gram31_run0 := by decide +kernel

private theorem box11132_13_gram31_run : box11132_13_gram30_left.bind (run row11132Orientation.signs 27 0xa743a3823261213032a863a7a376a27682b532a472848574a37463748274b254874384b998a763a75487a38782b57284857487436341) = box11132_13_gram31_run0 :=
  box11132_13_gram31_run0_eq

def box11132_13_gram31 : Tree 12 := .close 27 0xa743a3823261213032a863a7a376a27682b532a472848574a37463748274b254874384b998a763a75487a38782b57284857487436341
private theorem box11132_13_gram31_checked : box11132_13_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram31_run (by decide +kernel)

private def box11132_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram30_right.bind (run row11132Orientation.signs 32 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a27642766394538485749374b254817387439043804350a2713084b953a898a793a7a0975487a387a2748743724381437043324084b993b898a77084936487438643a342a04290414031))).map Grid.toRows)
private def box11132_13_gram32_run0 : Option (Grid 12) := box11132_13_gram32_run0Rows.map Grid.ofRows
private theorem box11132_13_gram32_run0_eq : (box11132_13_gram30_right.bind (run row11132Orientation.signs 32 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a27642766394538485749374b254817387439043804350a2713084b953a898a793a7a0975487a387a2748743724381437043324084b993b898a77084936487438643a342a04290414031)) = box11132_13_gram32_run0 := by decide +kernel

private def box11132_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram32_run0.bind (run row11132Orientation.signs 32 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a2764276639453848574))).map Grid.toRows)
private def box11132_13_gram32_run32 : Option (Grid 12) := box11132_13_gram32_run32Rows.map Grid.ofRows
private theorem box11132_13_gram32_run32_eq : (box11132_13_gram32_run0.bind (run row11132Orientation.signs 32 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a2764276639453848574)) = box11132_13_gram32_run32 := by decide +kernel

private def box11132_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram32_run32.bind (run row11132Orientation.signs 7 0x93b8b38686b5b685b694b3948574))).map Grid.toRows)
private def box11132_13_gram32_run64 : Option (Grid 12) := box11132_13_gram32_run64Rows.map Grid.ofRows
private theorem box11132_13_gram32_run64_eq : (box11132_13_gram32_run32.bind (run row11132Orientation.signs 7 0x93b8b38686b5b685b694b3948574)) = box11132_13_gram32_run64 := by decide +kernel

private theorem box11132_13_gram32_run : box11132_13_gram30_right.bind (run row11132Orientation.signs 71 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a27642766394538485749374b254817387439043804350a2713084b953a898a793a7a0975487a387a2748743724381437043324084b993b898a77084936487438643a342a04290414031) = box11132_13_gram32_run64 :=
  run_from_eq row11132Orientation.signs 32 39 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a27642766394538485749374b254817387439043804350a2713084b953a898a793a7a0975487a387a2748743724381437043324084b993b898a77084936487438643a342a04290414031 box11132_13_gram32_run0_eq (run_from_eq row11132Orientation.signs 32 7 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a2764276639453848574 box11132_13_gram32_run32_eq (box11132_13_gram32_run64_eq))

def box11132_13_gram32 : Tree 12 := .close 71 0x93b8b38686b5b685b694b394857493646532b48084b9b49898a786a75487b06553846084857463748743804354a2b052653260815340324084b950a898a786a7a0975487a27642766394538485749374b254817387439043804350a2713084b953a898a793a7a0975487a387a2748743724381437043324084b993b898a77084936487438643a342a04290414031
private theorem box11132_13_gram32_checked : box11132_13_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram32_run (by decide +kernel)

def box11132_13_gram30 : Tree 12 := .split 10 0x82b5a964b25465a754a7a6748574917497647264 3 4 (41143579212417) box11132_13_gram31 box11132_13_gram32
private theorem box11132_13_gram30_checked : box11132_13_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram30_run box11132_13_gram30_left_eq box11132_13_gram30_right_eq box11132_13_gram31_checked box11132_13_gram32_checked

private def box11132_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram29_right.bind (run row11132Orientation.signs 8 0x9743934193a7a3879384917497648743))).map Grid.toRows)
private def box11132_13_gram33_run0 : Option (Grid 12) := box11132_13_gram33_run0Rows.map Grid.ofRows
private theorem box11132_13_gram33_run0_eq : (box11132_13_gram29_right.bind (run row11132Orientation.signs 8 0x9743934193a7a3879384917497648743)) = box11132_13_gram33_run0 := by decide +kernel

private theorem box11132_13_gram33_run : box11132_13_gram29_right.bind (run row11132Orientation.signs 8 0x9743934193a7a3879384917497648743) = box11132_13_gram33_run0 :=
  box11132_13_gram33_run0_eq

def box11132_13_gram33 : Tree 12 := .close 8 0x9743934193a7a3879384917497648743
private theorem box11132_13_gram33_checked : box11132_13_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram33_run (by decide +kernel)

def box11132_13_gram29 : Tree 12 := .split 0 0x0 4 7 (-110022447702821) box11132_13_gram30 box11132_13_gram33
private theorem box11132_13_gram29_checked : box11132_13_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram29_run box11132_13_gram29_left_eq box11132_13_gram29_right_eq box11132_13_gram30_checked box11132_13_gram33_checked

private def box11132_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram28_right.bind (run row11132Orientation.signs 3 0x8240b3844031))).map Grid.toRows)
private def box11132_13_gram34_run0 : Option (Grid 12) := box11132_13_gram34_run0Rows.map Grid.ofRows
private theorem box11132_13_gram34_run0_eq : (box11132_13_gram28_right.bind (run row11132Orientation.signs 3 0x8240b3844031)) = box11132_13_gram34_run0 := by decide +kernel

private theorem box11132_13_gram34_run : box11132_13_gram28_right.bind (run row11132Orientation.signs 3 0x8240b3844031) = box11132_13_gram34_run0 :=
  box11132_13_gram34_run0_eq

private def box11132_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram34_run0 0 0 4 7 (-110022447702821) false).map Grid.toRows)
private def box11132_13_gram34_left : Option (Grid 12) := box11132_13_gram34_leftRows.map Grid.ofRows
private theorem box11132_13_gram34_left_eq : splitChild? row11132Orientation.signs box11132_13_gram34_run0 0 0 4 7 (-110022447702821) false = box11132_13_gram34_left := by decide +kernel

private def box11132_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram34_run0 0 0 4 7 (-110022447702821) true).map Grid.toRows)
private def box11132_13_gram34_right : Option (Grid 12) := box11132_13_gram34_rightRows.map Grid.ofRows
private theorem box11132_13_gram34_right_eq : splitChild? row11132Orientation.signs box11132_13_gram34_run0 0 0 4 7 (-110022447702821) true = box11132_13_gram34_right := by decide +kernel

private def box11132_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram34_left.bind (run row11132Orientation.signs 3 0xa964a6749764))).map Grid.toRows)
private def box11132_13_gram35_run0 : Option (Grid 12) := box11132_13_gram35_run0Rows.map Grid.ofRows
private theorem box11132_13_gram35_run0_eq : (box11132_13_gram34_left.bind (run row11132Orientation.signs 3 0xa964a6749764)) = box11132_13_gram35_run0 := by decide +kernel

private theorem box11132_13_gram35_run : box11132_13_gram34_left.bind (run row11132Orientation.signs 3 0xa964a6749764) = box11132_13_gram35_run0 :=
  box11132_13_gram35_run0_eq

private def box11132_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram35_run0 0 0 3 4 (68066153432596) false).map Grid.toRows)
private def box11132_13_gram35_left : Option (Grid 12) := box11132_13_gram35_leftRows.map Grid.ofRows
private theorem box11132_13_gram35_left_eq : splitChild? row11132Orientation.signs box11132_13_gram35_run0 0 0 3 4 (68066153432596) false = box11132_13_gram35_left := by decide +kernel

private def box11132_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram35_run0 0 0 3 4 (68066153432596) true).map Grid.toRows)
private def box11132_13_gram35_right : Option (Grid 12) := box11132_13_gram35_rightRows.map Grid.ofRows
private theorem box11132_13_gram35_right_eq : splitChild? row11132Orientation.signs box11132_13_gram35_run0 0 0 3 4 (68066153432596) true = box11132_13_gram35_right := by decide +kernel

private def box11132_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram35_left.bind (run row11132Orientation.signs 7 0x9384324084b998a7936487434031))).map Grid.toRows)
private def box11132_13_gram36_run0 : Option (Grid 12) := box11132_13_gram36_run0Rows.map Grid.ofRows
private theorem box11132_13_gram36_run0_eq : (box11132_13_gram35_left.bind (run row11132Orientation.signs 7 0x9384324084b998a7936487434031)) = box11132_13_gram36_run0 := by decide +kernel

private theorem box11132_13_gram36_run : box11132_13_gram35_left.bind (run row11132Orientation.signs 7 0x9384324084b998a7936487434031) = box11132_13_gram36_run0 :=
  box11132_13_gram36_run0_eq

private def box11132_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram36_run0 0 0 4 7 (-119916201516096) false).map Grid.toRows)
private def box11132_13_gram36_left : Option (Grid 12) := box11132_13_gram36_leftRows.map Grid.ofRows
private theorem box11132_13_gram36_left_eq : splitChild? row11132Orientation.signs box11132_13_gram36_run0 0 0 4 7 (-119916201516096) false = box11132_13_gram36_left := by decide +kernel

private def box11132_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram36_run0 0 0 4 7 (-119916201516096) true).map Grid.toRows)
private def box11132_13_gram36_right : Option (Grid 12) := box11132_13_gram36_rightRows.map Grid.ofRows
private theorem box11132_13_gram36_right_eq : splitChild? row11132Orientation.signs box11132_13_gram36_run0 0 0 4 7 (-119916201516096) true = box11132_13_gram36_right := by decide +kernel

private def box11132_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram36_left.bind (run row11132Orientation.signs 28 0xb476b794b694b784b7838743b482b3424280824084b9b498b39898a782b58574a9648743b243804384b9b498b39898a754a7a67497648743))).map Grid.toRows)
private def box11132_13_gram37_run0 : Option (Grid 12) := box11132_13_gram37_run0Rows.map Grid.ofRows
private theorem box11132_13_gram37_run0_eq : (box11132_13_gram36_left.bind (run row11132Orientation.signs 28 0xb476b794b694b784b7838743b482b3424280824084b9b498b39898a782b58574a9648743b243804384b9b498b39898a754a7a67497648743)) = box11132_13_gram37_run0 := by decide +kernel

private theorem box11132_13_gram37_run : box11132_13_gram36_left.bind (run row11132Orientation.signs 28 0xb476b794b694b784b7838743b482b3424280824084b9b498b39898a782b58574a9648743b243804384b9b498b39898a754a7a67497648743) = box11132_13_gram37_run0 :=
  box11132_13_gram37_run0_eq

def box11132_13_gram37 : Tree 12 := .close 28 0xb476b794b694b784b7838743b482b3424280824084b9b498b39898a782b58574a9648743b243804384b9b498b39898a754a7a67497648743
private theorem box11132_13_gram37_checked : box11132_13_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram37_run (by decide +kernel)

private def box11132_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram36_right.bind (run row11132Orientation.signs 6 0xa784874384b998a797648743))).map Grid.toRows)
private def box11132_13_gram38_run0 : Option (Grid 12) := box11132_13_gram38_run0Rows.map Grid.ofRows
private theorem box11132_13_gram38_run0_eq : (box11132_13_gram36_right.bind (run row11132Orientation.signs 6 0xa784874384b998a797648743)) = box11132_13_gram38_run0 := by decide +kernel

private theorem box11132_13_gram38_run : box11132_13_gram36_right.bind (run row11132Orientation.signs 6 0xa784874384b998a797648743) = box11132_13_gram38_run0 :=
  box11132_13_gram38_run0_eq

def box11132_13_gram38 : Tree 12 := .close 6 0xa784874384b998a797648743
private theorem box11132_13_gram38_checked : box11132_13_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram38_run (by decide +kernel)

def box11132_13_gram36 : Tree 12 := .split 7 0x9384324084b998a7936487434031 4 7 (-119916201516096) box11132_13_gram37 box11132_13_gram38
private theorem box11132_13_gram36_checked : box11132_13_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram36_run box11132_13_gram36_left_eq box11132_13_gram36_right_eq box11132_13_gram37_checked box11132_13_gram38_checked

private def box11132_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram35_right.bind (run row11132Orientation.signs 15 0x9062938460849243324084b998a786a7b384938470849364874380434031))).map Grid.toRows)
private def box11132_13_gram39_run0 : Option (Grid 12) := box11132_13_gram39_run0Rows.map Grid.ofRows
private theorem box11132_13_gram39_run0_eq : (box11132_13_gram35_right.bind (run row11132Orientation.signs 15 0x9062938460849243324084b998a786a7b384938470849364874380434031)) = box11132_13_gram39_run0 := by decide +kernel

private theorem box11132_13_gram39_run : box11132_13_gram35_right.bind (run row11132Orientation.signs 15 0x9062938460849243324084b998a786a7b384938470849364874380434031) = box11132_13_gram39_run0 :=
  box11132_13_gram39_run0_eq

private def box11132_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram39_run0 0 0 4 7 (-119916201516096) false).map Grid.toRows)
private def box11132_13_gram39_left : Option (Grid 12) := box11132_13_gram39_leftRows.map Grid.ofRows
private theorem box11132_13_gram39_left_eq : splitChild? row11132Orientation.signs box11132_13_gram39_run0 0 0 4 7 (-119916201516096) false = box11132_13_gram39_left := by decide +kernel

private def box11132_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram39_run0 0 0 4 7 (-119916201516096) true).map Grid.toRows)
private def box11132_13_gram39_right : Option (Grid 12) := box11132_13_gram39_rightRows.map Grid.ofRows
private theorem box11132_13_gram39_right_eq : splitChild? row11132Orientation.signs box11132_13_gram39_run0 0 0 4 7 (-119916201516096) true = box11132_13_gram39_right := by decide +kernel

private def box11132_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram39_left.bind (run row11132Orientation.signs 32 0xb076b794b694b784b0846084b783b482b342b042b6814280824084b9b49898a782b5b1848574a964b2438143804384b9b498b39898a786a754a7a67497648743))).map Grid.toRows)
private def box11132_13_gram40_run0 : Option (Grid 12) := box11132_13_gram40_run0Rows.map Grid.ofRows
private theorem box11132_13_gram40_run0_eq : (box11132_13_gram39_left.bind (run row11132Orientation.signs 32 0xb076b794b694b784b0846084b783b482b342b042b6814280824084b9b49898a782b5b1848574a964b2438143804384b9b498b39898a786a754a7a67497648743)) = box11132_13_gram40_run0 := by decide +kernel

private theorem box11132_13_gram40_run : box11132_13_gram39_left.bind (run row11132Orientation.signs 32 0xb076b794b694b784b0846084b783b482b342b042b6814280824084b9b49898a782b5b1848574a964b2438143804384b9b498b39898a786a754a7a67497648743) = box11132_13_gram40_run0 :=
  box11132_13_gram40_run0_eq

def box11132_13_gram40 : Tree 12 := .close 32 0xb076b794b694b784b0846084b783b482b342b042b6814280824084b9b49898a782b5b1848574a964b2438143804384b9b498b39898a786a754a7a67497648743
private theorem box11132_13_gram40_checked : box11132_13_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram40_run (by decide +kernel)

private def box11132_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram39_right.bind (run row11132Orientation.signs 32 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a782b5619463845384b184918485749174a964b183b24381438043536298403240914084b953b8b498b39898a786a765a754a754764276a6748574907497647240))).map Grid.toRows)
private def box11132_13_gram41_run0 : Option (Grid 12) := box11132_13_gram41_run0Rows.map Grid.ofRows
private theorem box11132_13_gram41_run0_eq : (box11132_13_gram39_right.bind (run row11132Orientation.signs 32 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a782b5619463845384b184918485749174a964b183b24381438043536298403240914084b953b8b498b39898a786a765a754a754764276a6748574907497647240)) = box11132_13_gram41_run0 := by decide +kernel

private def box11132_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram41_run0.bind (run row11132Orientation.signs 17 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a7))).map Grid.toRows)
private def box11132_13_gram41_run32 : Option (Grid 12) := box11132_13_gram41_run32Rows.map Grid.ofRows
private theorem box11132_13_gram41_run32_eq : (box11132_13_gram41_run0.bind (run row11132Orientation.signs 17 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a7)) = box11132_13_gram41_run32 := by decide +kernel

private theorem box11132_13_gram41_run : box11132_13_gram39_right.bind (run row11132Orientation.signs 49 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a782b5619463845384b184918485749174a964b183b24381438043536298403240914084b953b8b498b39898a786a765a754a754764276a6748574907497647240) = box11132_13_gram41_run32 :=
  run_from_eq row11132Orientation.signs 32 17 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a782b5619463845384b184918485749174a964b183b24381438043536298403240914084b953b8b498b39898a786a765a754a754764276a6748574907497647240 box11132_13_gram41_run0_eq (box11132_13_gram41_run32_eq)

def box11132_13_gram41 : Tree 12 := .close 49 0xb38686b5b694b39493849864b48286326532b68193414280824084b9b498b39898a782b5619463845384b184918485749174a964b183b24381438043536298403240914084b953b8b498b39898a786a765a754a754764276a6748574907497647240
private theorem box11132_13_gram41_checked : box11132_13_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram41_run (by decide +kernel)

def box11132_13_gram39 : Tree 12 := .split 15 0x9062938460849243324084b998a786a7b384938470849364874380434031 4 7 (-119916201516096) box11132_13_gram40 box11132_13_gram41
private theorem box11132_13_gram39_checked : box11132_13_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram39_run box11132_13_gram39_left_eq box11132_13_gram39_right_eq box11132_13_gram40_checked box11132_13_gram41_checked

def box11132_13_gram35 : Tree 12 := .split 3 0xa964a6749764 3 4 (68066153432596) box11132_13_gram36 box11132_13_gram39
private theorem box11132_13_gram35_checked : box11132_13_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram35_run box11132_13_gram35_left_eq box11132_13_gram35_right_eq box11132_13_gram36_checked box11132_13_gram39_checked

private def box11132_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram34_right.bind (run row11132Orientation.signs 32 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a260a250a2a0428540a276427672a4724365a254a250a2a097a276427672a4724370437042427672a4a964724390418740324054a7427672a4a674917497647264))).map Grid.toRows)
private def box11132_13_gram42_run0 : Option (Grid 12) := box11132_13_gram42_run0Rows.map Grid.ofRows
private theorem box11132_13_gram42_run0_eq : (box11132_13_gram34_right.bind (run row11132Orientation.signs 32 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a260a250a2a0428540a276427672a4724365a254a250a2a097a276427672a4724370437042427672a4a964724390418740324054a7427672a4a674917497647264)) = box11132_13_gram42_run0 := by decide +kernel

private def box11132_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram42_run0.bind (run row11132Orientation.signs 32 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a2))).map Grid.toRows)
private def box11132_13_gram42_run32 : Option (Grid 12) := box11132_13_gram42_run32Rows.map Grid.ofRows
private theorem box11132_13_gram42_run32_eq : (box11132_13_gram42_run0.bind (run row11132Orientation.signs 32 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a2)) = box11132_13_gram42_run32 := by decide +kernel

private def box11132_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram42_run32.bind (run row11132Orientation.signs 4 0x84b998a78743b480))).map Grid.toRows)
private def box11132_13_gram42_run64 : Option (Grid 12) := box11132_13_gram42_run64Rows.map Grid.ofRows
private theorem box11132_13_gram42_run64_eq : (box11132_13_gram42_run32.bind (run row11132Orientation.signs 4 0x84b998a78743b480)) = box11132_13_gram42_run64 := by decide +kernel

private theorem box11132_13_gram42_run : box11132_13_gram34_right.bind (run row11132Orientation.signs 68 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a260a250a2a0428540a276427672a4724365a254a250a2a097a276427672a4724370437042427672a4a964724390418740324054a7427672a4a674917497647264) = box11132_13_gram42_run64 :=
  run_from_eq row11132Orientation.signs 32 36 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a260a250a2a0428540a276427672a4724365a254a250a2a097a276427672a4724370437042427672a4a964724390418740324054a7427672a4a674917497647264 box11132_13_gram42_run0_eq (run_from_eq row11132Orientation.signs 32 4 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a2 box11132_13_gram42_run32_eq (box11132_13_gram42_run64_eq))

def box11132_13_gram42 : Tree 12 := .close 68 0x84b998a78743b48084b9b48098a7b052873284a050843274b25454a250a2a08284a082a0a276427682b5b06572a45084b2547243a08282a08540a276427682b572a4b254724354a260a250a2a0428540a276427672a4724365a254a250a2a097a276427672a4724370437042427672a4a964724390418740324054a7427672a4a674917497647264
private theorem box11132_13_gram42_checked : box11132_13_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram42_run (by decide +kernel)

def box11132_13_gram34 : Tree 12 := .split 3 0x8240b3844031 4 7 (-110022447702821) box11132_13_gram35 box11132_13_gram42
private theorem box11132_13_gram34_checked : box11132_13_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram34_run box11132_13_gram34_left_eq box11132_13_gram34_right_eq box11132_13_gram35_checked box11132_13_gram42_checked

def box11132_13_gram28 : Tree 12 := .split 0 0x0 3 4 (54604866322507) box11132_13_gram29 box11132_13_gram34
private theorem box11132_13_gram28_checked : box11132_13_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram28_run box11132_13_gram28_left_eq box11132_13_gram28_right_eq box11132_13_gram29_checked box11132_13_gram34_checked

private def box11132_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_13_gram43_run0 : Option (Grid 12) := box11132_13_gram43_run0Rows.map Grid.ofRows
private theorem box11132_13_gram43_run0_eq : (box11132_13_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_13_gram43_run0 := by decide +kernel

private theorem box11132_13_gram43_run : box11132_13_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_13_gram43_run0 :=
  box11132_13_gram43_run0_eq

def box11132_13_gram43 : Tree 12 := .close 2 0xa065a674
private theorem box11132_13_gram43_checked : box11132_13_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram43_run (by decide +kernel)

def box11132_13_gram27 : Tree 12 := .split 0 0x0 4 7 (-90234940076270) box11132_13_gram28 box11132_13_gram43
private theorem box11132_13_gram27_checked : box11132_13_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram27_run box11132_13_gram27_left_eq box11132_13_gram27_right_eq box11132_13_gram28_checked box11132_13_gram43_checked

private def box11132_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram26_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031))).map Grid.toRows)
private def box11132_13_gram44_run0 : Option (Grid 12) := box11132_13_gram44_run0Rows.map Grid.ofRows
private theorem box11132_13_gram44_run0_eq : (box11132_13_gram26_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031)) = box11132_13_gram44_run0 := by decide +kernel

private theorem box11132_13_gram44_run : box11132_13_gram26_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031) = box11132_13_gram44_run0 :=
  box11132_13_gram44_run0_eq

private def box11132_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram44_run0 0 0 4 7 (-91238589404109) false).map Grid.toRows)
private def box11132_13_gram44_left : Option (Grid 12) := box11132_13_gram44_leftRows.map Grid.ofRows
private theorem box11132_13_gram44_left_eq : splitChild? row11132Orientation.signs box11132_13_gram44_run0 0 0 4 7 (-91238589404109) false = box11132_13_gram44_left := by decide +kernel

private def box11132_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram44_run0 0 0 4 7 (-91238589404109) true).map Grid.toRows)
private def box11132_13_gram44_right : Option (Grid 12) := box11132_13_gram44_rightRows.map Grid.ofRows
private theorem box11132_13_gram44_right_eq : splitChild? row11132Orientation.signs box11132_13_gram44_run0 0 0 4 7 (-91238589404109) true = box11132_13_gram44_right := by decide +kernel

private def box11132_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram44_left.bind (run row11132Orientation.signs 3 0x864340314310))).map Grid.toRows)
private def box11132_13_gram45_run0 : Option (Grid 12) := box11132_13_gram45_run0Rows.map Grid.ofRows
private theorem box11132_13_gram45_run0_eq : (box11132_13_gram44_left.bind (run row11132Orientation.signs 3 0x864340314310)) = box11132_13_gram45_run0 := by decide +kernel

private theorem box11132_13_gram45_run : box11132_13_gram44_left.bind (run row11132Orientation.signs 3 0x864340314310) = box11132_13_gram45_run0 :=
  box11132_13_gram45_run0_eq

private def box11132_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram45_run0 0 0 4 7 (-110524272366740) false).map Grid.toRows)
private def box11132_13_gram45_left : Option (Grid 12) := box11132_13_gram45_leftRows.map Grid.ofRows
private theorem box11132_13_gram45_left_eq : splitChild? row11132Orientation.signs box11132_13_gram45_run0 0 0 4 7 (-110524272366740) false = box11132_13_gram45_left := by decide +kernel

private def box11132_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram45_run0 0 0 4 7 (-110524272366740) true).map Grid.toRows)
private def box11132_13_gram45_right : Option (Grid 12) := box11132_13_gram45_rightRows.map Grid.ofRows
private theorem box11132_13_gram45_right_eq : splitChild? row11132Orientation.signs box11132_13_gram45_run0 0 0 4 7 (-110524272366740) true = box11132_13_gram45_right := by decide +kernel

private def box11132_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram45_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743))).map Grid.toRows)
private def box11132_13_gram46_run0 : Option (Grid 12) := box11132_13_gram46_run0Rows.map Grid.ofRows
private theorem box11132_13_gram46_run0_eq : (box11132_13_gram45_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743)) = box11132_13_gram46_run0 := by decide +kernel

private theorem box11132_13_gram46_run : box11132_13_gram45_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743) = box11132_13_gram46_run0 :=
  box11132_13_gram46_run0_eq

def box11132_13_gram46 : Tree 12 := .close 11 0x84b9986484b9986484b998a7a96486a7a67497648743
private theorem box11132_13_gram46_checked : box11132_13_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram46_run (by decide +kernel)

private def box11132_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram45_right.bind (run row11132Orientation.signs 31 0x86a7508485749274a2647264b25487a354a250a2a342a042427672a4427672a4427672a4427672a4427672a4427672a4a264427672a4a96454a7a6749764))).map Grid.toRows)
private def box11132_13_gram47_run0 : Option (Grid 12) := box11132_13_gram47_run0Rows.map Grid.ofRows
private theorem box11132_13_gram47_run0_eq : (box11132_13_gram45_right.bind (run row11132Orientation.signs 31 0x86a7508485749274a2647264b25487a354a250a2a342a042427672a4427672a4427672a4427672a4427672a4427672a4a264427672a4a96454a7a6749764)) = box11132_13_gram47_run0 := by decide +kernel

private theorem box11132_13_gram47_run : box11132_13_gram45_right.bind (run row11132Orientation.signs 31 0x86a7508485749274a2647264b25487a354a250a2a342a042427672a4427672a4427672a4427672a4427672a4427672a4a264427672a4a96454a7a6749764) = box11132_13_gram47_run0 :=
  box11132_13_gram47_run0_eq

private def box11132_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram47_run0 0 0 3 4 (98533557809822) false).map Grid.toRows)
private def box11132_13_gram47_left : Option (Grid 12) := box11132_13_gram47_leftRows.map Grid.ofRows
private theorem box11132_13_gram47_left_eq : splitChild? row11132Orientation.signs box11132_13_gram47_run0 0 0 3 4 (98533557809822) false = box11132_13_gram47_left := by decide +kernel

private def box11132_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_13_gram47_run0 0 0 3 4 (98533557809822) true).map Grid.toRows)
private def box11132_13_gram47_right : Option (Grid 12) := box11132_13_gram47_rightRows.map Grid.ofRows
private theorem box11132_13_gram47_right_eq : splitChild? row11132Orientation.signs box11132_13_gram47_run0 0 0 3 4 (98533557809822) true = box11132_13_gram47_right := by decide +kernel

private def box11132_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram47_left.bind (run row11132Orientation.signs 14 0x84b9b480b0525084857454a250a298a7a09790747083804390624031))).map Grid.toRows)
private def box11132_13_gram48_run0 : Option (Grid 12) := box11132_13_gram48_run0Rows.map Grid.ofRows
private theorem box11132_13_gram48_run0_eq : (box11132_13_gram47_left.bind (run row11132Orientation.signs 14 0x84b9b480b0525084857454a250a298a7a09790747083804390624031)) = box11132_13_gram48_run0 := by decide +kernel

private theorem box11132_13_gram48_run : box11132_13_gram47_left.bind (run row11132Orientation.signs 14 0x84b9b480b0525084857454a250a298a7a09790747083804390624031) = box11132_13_gram48_run0 :=
  box11132_13_gram48_run0_eq

def box11132_13_gram48 : Tree 12 := .close 14 0x84b9b480b0525084857454a250a298a7a09790747083804390624031
private theorem box11132_13_gram48_checked : box11132_13_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box11132_13_gram48_run (by decide +kernel)

private def box11132_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram47_right.bind (run row11132Orientation.signs 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031))).map Grid.toRows)
private def box11132_13_gram49_run0 : Option (Grid 12) := box11132_13_gram49_run0Rows.map Grid.ofRows
private theorem box11132_13_gram49_run0_eq : (box11132_13_gram47_right.bind (run row11132Orientation.signs 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031)) = box11132_13_gram49_run0 := by decide +kernel

private theorem box11132_13_gram49_run : box11132_13_gram47_right.bind (run row11132Orientation.signs 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031) = box11132_13_gram49_run0 :=
  box11132_13_gram49_run0_eq

def box11132_13_gram49 : Tree 12 := .close 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031
private theorem box11132_13_gram49_checked : box11132_13_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram49_run (by decide +kernel)

def box11132_13_gram47 : Tree 12 := .split 31 0x86a7508485749274a2647264b25487a354a250a2a342a042427672a4427672a4427672a4427672a4427672a4427672a4a264427672a4a96454a7a6749764 3 4 (98533557809822) box11132_13_gram48 box11132_13_gram49
private theorem box11132_13_gram47_checked : box11132_13_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram47_run box11132_13_gram47_left_eq box11132_13_gram47_right_eq box11132_13_gram48_checked box11132_13_gram49_checked

def box11132_13_gram45 : Tree 12 := .split 3 0x864340314310 4 7 (-110524272366740) box11132_13_gram46 box11132_13_gram47
private theorem box11132_13_gram45_checked : box11132_13_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box11132_13_gram45_run box11132_13_gram45_left_eq box11132_13_gram45_right_eq box11132_13_gram46_checked box11132_13_gram47_checked

private def box11132_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_13_gram44_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_13_gram50_run0 : Option (Grid 12) := box11132_13_gram50_run0Rows.map Grid.ofRows
private theorem box11132_13_gram50_run0_eq : (box11132_13_gram44_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_13_gram50_run0 := by decide +kernel

private theorem box11132_13_gram50_run : box11132_13_gram44_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_13_gram50_run0 :=
  box11132_13_gram50_run0_eq

def box11132_13_gram50 : Tree 12 := .close 2 0xa065a674
private theorem box11132_13_gram50_checked : box11132_13_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box11132_13_gram50_run (by decide +kernel)

def box11132_13_gram44 : Tree 12 := .split 7 0x70844031431087a3a34284314031 4 7 (-91238589404109) box11132_13_gram45 box11132_13_gram50
private theorem box11132_13_gram44_checked : box11132_13_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram44_run box11132_13_gram44_left_eq box11132_13_gram44_right_eq box11132_13_gram45_checked box11132_13_gram50_checked

def box11132_13_gram26 : Tree 12 := .split 2 0x547672a4 3 4 (81527440542686) box11132_13_gram27 box11132_13_gram44
private theorem box11132_13_gram26_checked : box11132_13_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_13_gram26_run box11132_13_gram26_left_eq box11132_13_gram26_right_eq box11132_13_gram27_checked box11132_13_gram44_checked

def box11132_13_gram0 : Tree 12 := .split 2 0x82a4b384 4 7 (-129809955329371) box11132_13_gram1 box11132_13_gram26
private theorem box11132_13_gram0_checked : box11132_13_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_13_start = true :=
  Tree.checkToFrom_split_eq box11132_13_gram0_run box11132_13_gram0_left_eq box11132_13_gram0_right_eq box11132_13_gram1_checked box11132_13_gram26_checked

def box11132_13 : CoherenceTree 12 := .box box11132_13_gram0

theorem box11132_13_checked : box11132_13.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11132_13_gram0)
    box11132_13_start_eq box11132_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
