module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11132_8_start : Option (Grid 12) := box11132_8_startRows.map Grid.ofRows
private theorem box11132_8_start_eq : (some (angleStart row11132Pattern row11132Cuts (206743370393976, 207112806300908))) = box11132_8_start := by decide +kernel

private def box11132_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_start.bind (run row11132Orientation.signs 3 0x74a982a4a342))).map Grid.toRows)
private def box11132_8_gram0_run0 : Option (Grid 12) := box11132_8_gram0_run0Rows.map Grid.ofRows
private theorem box11132_8_gram0_run0_eq : (box11132_8_start.bind (run row11132Orientation.signs 3 0x74a982a4a342)) = box11132_8_gram0_run0 := by decide +kernel

private theorem box11132_8_gram0_run : box11132_8_start.bind (run row11132Orientation.signs 3 0x74a982a4a342) = box11132_8_gram0_run0 :=
  box11132_8_gram0_run0_eq

private def box11132_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram0_run0 0 0 4 7 (-126943906612381) false).map Grid.toRows)
private def box11132_8_gram0_left : Option (Grid 12) := box11132_8_gram0_leftRows.map Grid.ofRows
private theorem box11132_8_gram0_left_eq : splitChild? row11132Orientation.signs box11132_8_gram0_run0 0 0 4 7 (-126943906612381) false = box11132_8_gram0_left := by decide +kernel

private def box11132_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram0_run0 0 0 4 7 (-126943906612381) true).map Grid.toRows)
private def box11132_8_gram0_right : Option (Grid 12) := box11132_8_gram0_rightRows.map Grid.ofRows
private theorem box11132_8_gram0_right_eq : splitChild? row11132Orientation.signs box11132_8_gram0_run0 0 0 4 7 (-126943906612381) true = box11132_8_gram0_right := by decide +kernel

private theorem box11132_8_gram1_run : box11132_8_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_8_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_8_gram0_left

private def box11132_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram0_left 0 0 3 4 (72155369083148) false).map Grid.toRows)
private def box11132_8_gram1_left : Option (Grid 12) := box11132_8_gram1_leftRows.map Grid.ofRows
private theorem box11132_8_gram1_left_eq : splitChild? row11132Orientation.signs box11132_8_gram0_left 0 0 3 4 (72155369083148) false = box11132_8_gram1_left := by decide +kernel

private def box11132_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram0_left 0 0 3 4 (72155369083148) true).map Grid.toRows)
private def box11132_8_gram1_right : Option (Grid 12) := box11132_8_gram1_rightRows.map Grid.ofRows
private theorem box11132_8_gram1_right_eq : splitChild? row11132Orientation.signs box11132_8_gram0_left 0 0 3 4 (72155369083148) true = box11132_8_gram1_right := by decide +kernel

private theorem box11132_8_gram2_run : box11132_8_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_8_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_8_gram1_left

private def box11132_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram1_left 0 0 4 7 (-167028356456645) false).map Grid.toRows)
private def box11132_8_gram2_left : Option (Grid 12) := box11132_8_gram2_leftRows.map Grid.ofRows
private theorem box11132_8_gram2_left_eq : splitChild? row11132Orientation.signs box11132_8_gram1_left 0 0 4 7 (-167028356456645) false = box11132_8_gram2_left := by decide +kernel

private def box11132_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram1_left 0 0 4 7 (-167028356456645) true).map Grid.toRows)
private def box11132_8_gram2_right : Option (Grid 12) := box11132_8_gram2_rightRows.map Grid.ofRows
private theorem box11132_8_gram2_right_eq : splitChild? row11132Orientation.signs box11132_8_gram1_left 0 0 4 7 (-167028356456645) true = box11132_8_gram2_right := by decide +kernel

private theorem box11132_8_gram3_run : box11132_8_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_8_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_8_gram2_left

private def box11132_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram2_left 0 0 4 7 (-187070581378777) false).map Grid.toRows)
private def box11132_8_gram3_left : Option (Grid 12) := box11132_8_gram3_leftRows.map Grid.ofRows
private theorem box11132_8_gram3_left_eq : splitChild? row11132Orientation.signs box11132_8_gram2_left 0 0 4 7 (-187070581378777) false = box11132_8_gram3_left := by decide +kernel

private def box11132_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram2_left 0 0 4 7 (-187070581378777) true).map Grid.toRows)
private def box11132_8_gram3_right : Option (Grid 12) := box11132_8_gram3_rightRows.map Grid.ofRows
private theorem box11132_8_gram3_right_eq : splitChild? row11132Orientation.signs box11132_8_gram2_left 0 0 4 7 (-187070581378777) true = box11132_8_gram3_right := by decide +kernel

private def box11132_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram3_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_8_gram4_run0 : Option (Grid 12) := box11132_8_gram4_run0Rows.map Grid.ofRows
private theorem box11132_8_gram4_run0_eq : (box11132_8_gram3_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_8_gram4_run0 := by decide +kernel

private theorem box11132_8_gram4_run : box11132_8_gram3_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_8_gram4_run0 :=
  box11132_8_gram4_run0_eq

def box11132_8_gram4 : Tree 12 := .close 1 0x7041
private theorem box11132_8_gram4_checked : box11132_8_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram4_run (by decide +kernel)

private theorem box11132_8_gram5_run : box11132_8_gram3_right.bind (run row11132Orientation.signs 0 0x0) = box11132_8_gram3_right :=
  run_from_zero row11132Orientation.signs 0 box11132_8_gram3_right

private def box11132_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram3_right 0 0 3 4 (40485362863036) false).map Grid.toRows)
private def box11132_8_gram5_left : Option (Grid 12) := box11132_8_gram5_leftRows.map Grid.ofRows
private theorem box11132_8_gram5_left_eq : splitChild? row11132Orientation.signs box11132_8_gram3_right 0 0 3 4 (40485362863036) false = box11132_8_gram5_left := by decide +kernel

private def box11132_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram3_right 0 0 3 4 (40485362863036) true).map Grid.toRows)
private def box11132_8_gram5_right : Option (Grid 12) := box11132_8_gram5_rightRows.map Grid.ofRows
private theorem box11132_8_gram5_right_eq : splitChild? row11132Orientation.signs box11132_8_gram3_right 0 0 3 4 (40485362863036) true = box11132_8_gram5_right := by decide +kernel

private def box11132_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram5_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_8_gram6_run0 : Option (Grid 12) := box11132_8_gram6_run0Rows.map Grid.ofRows
private theorem box11132_8_gram6_run0_eq : (box11132_8_gram5_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_8_gram6_run0 := by decide +kernel

private theorem box11132_8_gram6_run : box11132_8_gram5_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_8_gram6_run0 :=
  box11132_8_gram6_run0_eq

private def box11132_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram6_run0 0 0 4 7 (-177049468917711) false).map Grid.toRows)
private def box11132_8_gram6_left : Option (Grid 12) := box11132_8_gram6_leftRows.map Grid.ofRows
private theorem box11132_8_gram6_left_eq : splitChild? row11132Orientation.signs box11132_8_gram6_run0 0 0 4 7 (-177049468917711) false = box11132_8_gram6_left := by decide +kernel

private def box11132_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram6_run0 0 0 4 7 (-177049468917711) true).map Grid.toRows)
private def box11132_8_gram6_right : Option (Grid 12) := box11132_8_gram6_rightRows.map Grid.ofRows
private theorem box11132_8_gram6_right_eq : splitChild? row11132Orientation.signs box11132_8_gram6_run0 0 0 4 7 (-177049468917711) true = box11132_8_gram6_right := by decide +kernel

private def box11132_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram6_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_8_gram7_run0 : Option (Grid 12) := box11132_8_gram7_run0Rows.map Grid.ofRows
private theorem box11132_8_gram7_run0_eq : (box11132_8_gram6_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_8_gram7_run0 := by decide +kernel

private theorem box11132_8_gram7_run : box11132_8_gram6_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_8_gram7_run0 :=
  box11132_8_gram7_run0_eq

def box11132_8_gram7 : Tree 12 := .close 1 0x7041
private theorem box11132_8_gram7_checked : box11132_8_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram7_run (by decide +kernel)

private def box11132_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram6_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764))).map Grid.toRows)
private def box11132_8_gram8_run0 : Option (Grid 12) := box11132_8_gram8_run0Rows.map Grid.ofRows
private theorem box11132_8_gram8_run0_eq : (box11132_8_gram6_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764)) = box11132_8_gram8_run0 := by decide +kernel

private theorem box11132_8_gram8_run : box11132_8_gram6_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764) = box11132_8_gram8_run0 :=
  box11132_8_gram8_run0_eq

def box11132_8_gram8 : Tree 12 := .close 8 0x84b998a787a484b998a7a964a6749764
private theorem box11132_8_gram8_checked : box11132_8_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram8_run (by decide +kernel)

def box11132_8_gram6 : Tree 12 := .split 1 0x8743 4 7 (-177049468917711) box11132_8_gram7 box11132_8_gram8
private theorem box11132_8_gram6_checked : box11132_8_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram6_run box11132_8_gram6_left_eq box11132_8_gram6_right_eq box11132_8_gram7_checked box11132_8_gram8_checked

private def box11132_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram5_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_8_gram9_run0 : Option (Grid 12) := box11132_8_gram9_run0Rows.map Grid.ofRows
private theorem box11132_8_gram9_run0_eq : (box11132_8_gram5_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_8_gram9_run0 := by decide +kernel

private theorem box11132_8_gram9_run : box11132_8_gram5_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_8_gram9_run0 :=
  box11132_8_gram9_run0_eq

def box11132_8_gram9 : Tree 12 := .close 1 0x7043
private theorem box11132_8_gram9_checked : box11132_8_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram9_run (by decide +kernel)

def box11132_8_gram5 : Tree 12 := .split 0 0x0 3 4 (40485362863036) box11132_8_gram6 box11132_8_gram9
private theorem box11132_8_gram5_checked : box11132_8_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram5_run box11132_8_gram5_left_eq box11132_8_gram5_right_eq box11132_8_gram6_checked box11132_8_gram9_checked

def box11132_8_gram3 : Tree 12 := .split 0 0x0 4 7 (-187070581378777) box11132_8_gram4 box11132_8_gram5
private theorem box11132_8_gram3_checked : box11132_8_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram3_run box11132_8_gram3_left_eq box11132_8_gram3_right_eq box11132_8_gram4_checked box11132_8_gram5_checked

private theorem box11132_8_gram10_run : box11132_8_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_8_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_8_gram2_right

private def box11132_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram2_right 0 0 3 4 (47193201740620) false).map Grid.toRows)
private def box11132_8_gram10_left : Option (Grid 12) := box11132_8_gram10_leftRows.map Grid.ofRows
private theorem box11132_8_gram10_left_eq : splitChild? row11132Orientation.signs box11132_8_gram2_right 0 0 3 4 (47193201740620) false = box11132_8_gram10_left := by decide +kernel

private def box11132_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram2_right 0 0 3 4 (47193201740620) true).map Grid.toRows)
private def box11132_8_gram10_right : Option (Grid 12) := box11132_8_gram10_rightRows.map Grid.ofRows
private theorem box11132_8_gram10_right_eq : splitChild? row11132Orientation.signs box11132_8_gram2_right 0 0 3 4 (47193201740620) true = box11132_8_gram10_right := by decide +kernel

private def box11132_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram10_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_8_gram11_run0 : Option (Grid 12) := box11132_8_gram11_run0Rows.map Grid.ofRows
private theorem box11132_8_gram11_run0_eq : (box11132_8_gram10_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_8_gram11_run0 := by decide +kernel

private theorem box11132_8_gram11_run : box11132_8_gram10_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_8_gram11_run0 :=
  box11132_8_gram11_run0_eq

private def box11132_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram11_run0 0 0 4 7 (-146986131534513) false).map Grid.toRows)
private def box11132_8_gram11_left : Option (Grid 12) := box11132_8_gram11_leftRows.map Grid.ofRows
private theorem box11132_8_gram11_left_eq : splitChild? row11132Orientation.signs box11132_8_gram11_run0 0 0 4 7 (-146986131534513) false = box11132_8_gram11_left := by decide +kernel

private def box11132_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram11_run0 0 0 4 7 (-146986131534513) true).map Grid.toRows)
private def box11132_8_gram11_right : Option (Grid 12) := box11132_8_gram11_rightRows.map Grid.ofRows
private theorem box11132_8_gram11_right_eq : splitChild? row11132Orientation.signs box11132_8_gram11_run0 0 0 4 7 (-146986131534513) true = box11132_8_gram11_right := by decide +kernel

private def box11132_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram11_left.bind (run row11132Orientation.signs 3 0xa964a6749764))).map Grid.toRows)
private def box11132_8_gram12_run0 : Option (Grid 12) := box11132_8_gram12_run0Rows.map Grid.ofRows
private theorem box11132_8_gram12_run0_eq : (box11132_8_gram11_left.bind (run row11132Orientation.signs 3 0xa964a6749764)) = box11132_8_gram12_run0 := by decide +kernel

private theorem box11132_8_gram12_run : box11132_8_gram11_left.bind (run row11132Orientation.signs 3 0xa964a6749764) = box11132_8_gram12_run0 :=
  box11132_8_gram12_run0_eq

private def box11132_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram12_run0 0 0 3 4 (34712118069356) false).map Grid.toRows)
private def box11132_8_gram12_left : Option (Grid 12) := box11132_8_gram12_leftRows.map Grid.ofRows
private theorem box11132_8_gram12_left_eq : splitChild? row11132Orientation.signs box11132_8_gram12_run0 0 0 3 4 (34712118069356) false = box11132_8_gram12_left := by decide +kernel

private def box11132_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram12_run0 0 0 3 4 (34712118069356) true).map Grid.toRows)
private def box11132_8_gram12_right : Option (Grid 12) := box11132_8_gram12_rightRows.map Grid.ofRows
private theorem box11132_8_gram12_right_eq : splitChild? row11132Orientation.signs box11132_8_gram12_run0 0 0 3 4 (34712118069356) true = box11132_8_gram12_right := by decide +kernel

private def box11132_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram12_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_8_gram13_run0 : Option (Grid 12) := box11132_8_gram13_run0Rows.map Grid.ofRows
private theorem box11132_8_gram13_run0_eq : (box11132_8_gram12_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_8_gram13_run0 := by decide +kernel

private theorem box11132_8_gram13_run : box11132_8_gram12_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_8_gram13_run0 :=
  box11132_8_gram13_run0_eq

private def box11132_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram13_run0 0 0 4 7 (-157007243995579) false).map Grid.toRows)
private def box11132_8_gram13_left : Option (Grid 12) := box11132_8_gram13_leftRows.map Grid.ofRows
private theorem box11132_8_gram13_left_eq : splitChild? row11132Orientation.signs box11132_8_gram13_run0 0 0 4 7 (-157007243995579) false = box11132_8_gram13_left := by decide +kernel

private def box11132_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram13_run0 0 0 4 7 (-157007243995579) true).map Grid.toRows)
private def box11132_8_gram13_right : Option (Grid 12) := box11132_8_gram13_rightRows.map Grid.ofRows
private theorem box11132_8_gram13_right_eq : splitChild? row11132Orientation.signs box11132_8_gram13_run0 0 0 4 7 (-157007243995579) true = box11132_8_gram13_right := by decide +kernel

private def box11132_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram13_left.bind (run row11132Orientation.signs 14 0x43b993a7b384a38484b9b49898a7a96484b998a7a674937497648743))).map Grid.toRows)
private def box11132_8_gram14_run0 : Option (Grid 12) := box11132_8_gram14_run0Rows.map Grid.ofRows
private theorem box11132_8_gram14_run0_eq : (box11132_8_gram13_left.bind (run row11132Orientation.signs 14 0x43b993a7b384a38484b9b49898a7a96484b998a7a674937497648743)) = box11132_8_gram14_run0 := by decide +kernel

private theorem box11132_8_gram14_run : box11132_8_gram13_left.bind (run row11132Orientation.signs 14 0x43b993a7b384a38484b9b49898a7a96484b998a7a674937497648743) = box11132_8_gram14_run0 :=
  box11132_8_gram14_run0_eq

def box11132_8_gram14 : Tree 12 := .close 14 0x43b993a7b384a38484b9b49898a7a96484b998a7a674937497648743
private theorem box11132_8_gram14_checked : box11132_8_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram14_run (by decide +kernel)

private def box11132_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram13_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384937484b9b49898a7a96484b998a7a6749764))).map Grid.toRows)
private def box11132_8_gram15_run0 : Option (Grid 12) := box11132_8_gram15_run0Rows.map Grid.ofRows
private theorem box11132_8_gram15_run0_eq : (box11132_8_gram13_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384937484b9b49898a7a96484b998a7a6749764)) = box11132_8_gram15_run0 := by decide +kernel

private theorem box11132_8_gram15_run : box11132_8_gram13_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384937484b9b49898a7a96484b998a7a6749764) = box11132_8_gram15_run0 :=
  box11132_8_gram15_run0_eq

def box11132_8_gram15 : Tree 12 := .close 13 0x43b993a7b384a384937484b9b49898a7a96484b998a7a6749764
private theorem box11132_8_gram15_checked : box11132_8_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram15_run (by decide +kernel)

def box11132_8_gram13 : Tree 12 := .split 1 0x8743 4 7 (-157007243995579) box11132_8_gram14 box11132_8_gram15
private theorem box11132_8_gram13_checked : box11132_8_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram13_run box11132_8_gram13_left_eq box11132_8_gram13_right_eq box11132_8_gram14_checked box11132_8_gram15_checked

private def box11132_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram12_right.bind (run row11132Orientation.signs 7 0x324084b998a79374936487434031))).map Grid.toRows)
private def box11132_8_gram16_run0 : Option (Grid 12) := box11132_8_gram16_run0Rows.map Grid.ofRows
private theorem box11132_8_gram16_run0_eq : (box11132_8_gram12_right.bind (run row11132Orientation.signs 7 0x324084b998a79374936487434031)) = box11132_8_gram16_run0 := by decide +kernel

private theorem box11132_8_gram16_run : box11132_8_gram12_right.bind (run row11132Orientation.signs 7 0x324084b998a79374936487434031) = box11132_8_gram16_run0 :=
  box11132_8_gram16_run0_eq

private def box11132_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram16_run0 0 0 4 7 (-157007243995579) false).map Grid.toRows)
private def box11132_8_gram16_left : Option (Grid 12) := box11132_8_gram16_leftRows.map Grid.ofRows
private theorem box11132_8_gram16_left_eq : splitChild? row11132Orientation.signs box11132_8_gram16_run0 0 0 4 7 (-157007243995579) false = box11132_8_gram16_left := by decide +kernel

private def box11132_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram16_run0 0 0 4 7 (-157007243995579) true).map Grid.toRows)
private def box11132_8_gram16_right : Option (Grid 12) := box11132_8_gram16_rightRows.map Grid.ofRows
private theorem box11132_8_gram16_right_eq : splitChild? row11132Orientation.signs box11132_8_gram16_run0 0 0 4 7 (-157007243995579) true = box11132_8_gram16_right := by decide +kernel

private def box11132_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram16_left.bind (run row11132Orientation.signs 20 0xa8648642428084b998a782b5a9648643b2438243804384b985a9b498b39898a7a974a67497648743))).map Grid.toRows)
private def box11132_8_gram17_run0 : Option (Grid 12) := box11132_8_gram17_run0Rows.map Grid.ofRows
private theorem box11132_8_gram17_run0_eq : (box11132_8_gram16_left.bind (run row11132Orientation.signs 20 0xa8648642428084b998a782b5a9648643b2438243804384b985a9b498b39898a7a974a67497648743)) = box11132_8_gram17_run0 := by decide +kernel

private theorem box11132_8_gram17_run : box11132_8_gram16_left.bind (run row11132Orientation.signs 20 0xa8648642428084b998a782b5a9648643b2438243804384b985a9b498b39898a7a974a67497648743) = box11132_8_gram17_run0 :=
  box11132_8_gram17_run0_eq

def box11132_8_gram17 : Tree 12 := .close 20 0xa8648642428084b998a782b5a9648643b2438243804384b985a9b498b39898a7a974a67497648743
private theorem box11132_8_gram17_checked : box11132_8_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram17_run (by decide +kernel)

private def box11132_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram16_right.bind (run row11132Orientation.signs 19 0xa6848642428084b998a782b5a964b2438243804384b985a9b498b39898a786a7a974a6749764))).map Grid.toRows)
private def box11132_8_gram18_run0 : Option (Grid 12) := box11132_8_gram18_run0Rows.map Grid.ofRows
private theorem box11132_8_gram18_run0_eq : (box11132_8_gram16_right.bind (run row11132Orientation.signs 19 0xa6848642428084b998a782b5a964b2438243804384b985a9b498b39898a786a7a974a6749764)) = box11132_8_gram18_run0 := by decide +kernel

private theorem box11132_8_gram18_run : box11132_8_gram16_right.bind (run row11132Orientation.signs 19 0xa6848642428084b998a782b5a964b2438243804384b985a9b498b39898a786a7a974a6749764) = box11132_8_gram18_run0 :=
  box11132_8_gram18_run0_eq

def box11132_8_gram18 : Tree 12 := .close 19 0xa6848642428084b998a782b5a964b2438243804384b985a9b498b39898a786a7a974a6749764
private theorem box11132_8_gram18_checked : box11132_8_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram18_run (by decide +kernel)

def box11132_8_gram16 : Tree 12 := .split 7 0x324084b998a79374936487434031 4 7 (-157007243995579) box11132_8_gram17 box11132_8_gram18
private theorem box11132_8_gram16_checked : box11132_8_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram16_run box11132_8_gram16_left_eq box11132_8_gram16_right_eq box11132_8_gram17_checked box11132_8_gram18_checked

def box11132_8_gram12 : Tree 12 := .split 3 0xa964a6749764 3 4 (34712118069356) box11132_8_gram13 box11132_8_gram16
private theorem box11132_8_gram12_checked : box11132_8_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram12_run box11132_8_gram12_left_eq box11132_8_gram12_right_eq box11132_8_gram13_checked box11132_8_gram16_checked

private def box11132_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram11_right.bind (run row11132Orientation.signs 7 0x84b998a7a9645476a67491749764))).map Grid.toRows)
private def box11132_8_gram19_run0 : Option (Grid 12) := box11132_8_gram19_run0Rows.map Grid.ofRows
private theorem box11132_8_gram19_run0_eq : (box11132_8_gram11_right.bind (run row11132Orientation.signs 7 0x84b998a7a9645476a67491749764)) = box11132_8_gram19_run0 := by decide +kernel

private theorem box11132_8_gram19_run : box11132_8_gram11_right.bind (run row11132Orientation.signs 7 0x84b998a7a9645476a67491749764) = box11132_8_gram19_run0 :=
  box11132_8_gram19_run0_eq

private def box11132_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram19_run0 0 0 3 4 (34712118069356) false).map Grid.toRows)
private def box11132_8_gram19_left : Option (Grid 12) := box11132_8_gram19_leftRows.map Grid.ofRows
private theorem box11132_8_gram19_left_eq : splitChild? row11132Orientation.signs box11132_8_gram19_run0 0 0 3 4 (34712118069356) false = box11132_8_gram19_left := by decide +kernel

private def box11132_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram19_run0 0 0 3 4 (34712118069356) true).map Grid.toRows)
private def box11132_8_gram19_right : Option (Grid 12) := box11132_8_gram19_rightRows.map Grid.ofRows
private theorem box11132_8_gram19_right_eq : splitChild? row11132Orientation.signs box11132_8_gram19_run0 0 0 3 4 (34712118069356) true = box11132_8_gram19_right := by decide +kernel

private def box11132_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram19_left.bind (run row11132Orientation.signs 6 0x6473637463a7a38787436341))).map Grid.toRows)
private def box11132_8_gram20_run0 : Option (Grid 12) := box11132_8_gram20_run0Rows.map Grid.ofRows
private theorem box11132_8_gram20_run0_eq : (box11132_8_gram19_left.bind (run row11132Orientation.signs 6 0x6473637463a7a38787436341)) = box11132_8_gram20_run0 := by decide +kernel

private theorem box11132_8_gram20_run : box11132_8_gram19_left.bind (run row11132Orientation.signs 6 0x6473637463a7a38787436341) = box11132_8_gram20_run0 :=
  box11132_8_gram20_run0_eq

def box11132_8_gram20 : Tree 12 := .close 6 0x6473637463a7a38787436341
private theorem box11132_8_gram20_checked : box11132_8_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram20_run (by decide +kernel)

private def box11132_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram19_right.bind (run row11132Orientation.signs 32 0x82b5b2438243b482852084b950a8b498b39898a7a09782b5857490748743b243824380437043984084b9b498b39898a793a7a3847084936487438043324084b993b898a7874390414031))).map Grid.toRows)
private def box11132_8_gram21_run0 : Option (Grid 12) := box11132_8_gram21_run0Rows.map Grid.ofRows
private theorem box11132_8_gram21_run0_eq : (box11132_8_gram19_right.bind (run row11132Orientation.signs 32 0x82b5b2438243b482852084b950a8b498b39898a7a09782b5857490748743b243824380437043984084b9b498b39898a793a7a3847084936487438043324084b993b898a7874390414031)) = box11132_8_gram21_run0 := by decide +kernel

private def box11132_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram21_run0.bind (run row11132Orientation.signs 5 0x82b5b2438243b4828520))).map Grid.toRows)
private def box11132_8_gram21_run32 : Option (Grid 12) := box11132_8_gram21_run32Rows.map Grid.ofRows
private theorem box11132_8_gram21_run32_eq : (box11132_8_gram21_run0.bind (run row11132Orientation.signs 5 0x82b5b2438243b4828520)) = box11132_8_gram21_run32 := by decide +kernel

private theorem box11132_8_gram21_run : box11132_8_gram19_right.bind (run row11132Orientation.signs 37 0x82b5b2438243b482852084b950a8b498b39898a7a09782b5857490748743b243824380437043984084b9b498b39898a793a7a3847084936487438043324084b993b898a7874390414031) = box11132_8_gram21_run32 :=
  run_from_eq row11132Orientation.signs 32 5 0x82b5b2438243b482852084b950a8b498b39898a7a09782b5857490748743b243824380437043984084b9b498b39898a793a7a3847084936487438043324084b993b898a7874390414031 box11132_8_gram21_run0_eq (box11132_8_gram21_run32_eq)

def box11132_8_gram21 : Tree 12 := .close 37 0x82b5b2438243b482852084b950a8b498b39898a7a09782b5857490748743b243824380437043984084b9b498b39898a793a7a3847084936487438043324084b993b898a7874390414031
private theorem box11132_8_gram21_checked : box11132_8_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram21_run (by decide +kernel)

def box11132_8_gram19 : Tree 12 := .split 7 0x84b998a7a9645476a67491749764 3 4 (34712118069356) box11132_8_gram20 box11132_8_gram21
private theorem box11132_8_gram19_checked : box11132_8_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram19_run box11132_8_gram19_left_eq box11132_8_gram19_right_eq box11132_8_gram20_checked box11132_8_gram21_checked

def box11132_8_gram11 : Tree 12 := .split 1 0x8743 4 7 (-146986131534513) box11132_8_gram12 box11132_8_gram19
private theorem box11132_8_gram11_checked : box11132_8_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram11_run box11132_8_gram11_left_eq box11132_8_gram11_right_eq box11132_8_gram12_checked box11132_8_gram19_checked

private def box11132_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram10_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_8_gram22_run0 : Option (Grid 12) := box11132_8_gram22_run0Rows.map Grid.ofRows
private theorem box11132_8_gram22_run0_eq : (box11132_8_gram10_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_8_gram22_run0 := by decide +kernel

private theorem box11132_8_gram22_run : box11132_8_gram10_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_8_gram22_run0 :=
  box11132_8_gram22_run0_eq

private def box11132_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram22_run0 0 0 4 7 (-146986131534513) false).map Grid.toRows)
private def box11132_8_gram22_left : Option (Grid 12) := box11132_8_gram22_leftRows.map Grid.ofRows
private theorem box11132_8_gram22_left_eq : splitChild? row11132Orientation.signs box11132_8_gram22_run0 0 0 4 7 (-146986131534513) false = box11132_8_gram22_left := by decide +kernel

private def box11132_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram22_run0 0 0 4 7 (-146986131534513) true).map Grid.toRows)
private def box11132_8_gram22_right : Option (Grid 12) := box11132_8_gram22_rightRows.map Grid.ofRows
private theorem box11132_8_gram22_right_eq : splitChild? row11132Orientation.signs box11132_8_gram22_run0 0 0 4 7 (-146986131534513) true = box11132_8_gram22_right := by decide +kernel

private def box11132_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram22_left.bind (run row11132Orientation.signs 11 0xb49884b985a998a763a7a964a674a374937497648743))).map Grid.toRows)
private def box11132_8_gram23_run0 : Option (Grid 12) := box11132_8_gram23_run0Rows.map Grid.ofRows
private theorem box11132_8_gram23_run0_eq : (box11132_8_gram22_left.bind (run row11132Orientation.signs 11 0xb49884b985a998a763a7a964a674a374937497648743)) = box11132_8_gram23_run0 := by decide +kernel

private theorem box11132_8_gram23_run : box11132_8_gram22_left.bind (run row11132Orientation.signs 11 0xb49884b985a998a763a7a964a674a374937497648743) = box11132_8_gram23_run0 :=
  box11132_8_gram23_run0_eq

private def box11132_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram23_run0 0 0 3 4 (59674285411884) false).map Grid.toRows)
private def box11132_8_gram23_left : Option (Grid 12) := box11132_8_gram23_leftRows.map Grid.ofRows
private theorem box11132_8_gram23_left_eq : splitChild? row11132Orientation.signs box11132_8_gram23_run0 0 0 3 4 (59674285411884) false = box11132_8_gram23_left := by decide +kernel

private def box11132_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram23_run0 0 0 3 4 (59674285411884) true).map Grid.toRows)
private def box11132_8_gram23_right : Option (Grid 12) := box11132_8_gram23_rightRows.map Grid.ofRows
private theorem box11132_8_gram23_right_eq : splitChild? row11132Orientation.signs box11132_8_gram23_run0 0 0 3 4 (59674285411884) true = box11132_8_gram23_right := by decide +kernel

private def box11132_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram23_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031))).map Grid.toRows)
private def box11132_8_gram24_run0 : Option (Grid 12) := box11132_8_gram24_run0Rows.map Grid.ofRows
private theorem box11132_8_gram24_run0_eq : (box11132_8_gram23_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031)) = box11132_8_gram24_run0 := by decide +kernel

private theorem box11132_8_gram24_run : box11132_8_gram23_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031) = box11132_8_gram24_run0 :=
  box11132_8_gram24_run0_eq

def box11132_8_gram24 : Tree 12 := .close 10 0x84b9b48282b5b24382403240b398936480434031
private theorem box11132_8_gram24_checked : box11132_8_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram24_run (by decide +kernel)

private def box11132_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram23_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_8_gram25_run0 : Option (Grid 12) := box11132_8_gram25_run0Rows.map Grid.ofRows
private theorem box11132_8_gram25_run0_eq : (box11132_8_gram23_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_8_gram25_run0 := by decide +kernel

private theorem box11132_8_gram25_run : box11132_8_gram23_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_8_gram25_run0 :=
  box11132_8_gram25_run0_eq

def box11132_8_gram25 : Tree 12 := .close 1 0x7043
private theorem box11132_8_gram25_checked : box11132_8_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram25_run (by decide +kernel)

def box11132_8_gram23 : Tree 12 := .split 11 0xb49884b985a998a763a7a964a674a374937497648743 3 4 (59674285411884) box11132_8_gram24 box11132_8_gram25
private theorem box11132_8_gram23_checked : box11132_8_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram23_run box11132_8_gram23_left_eq box11132_8_gram23_right_eq box11132_8_gram24_checked box11132_8_gram25_checked

private def box11132_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram22_right.bind (run row11132Orientation.signs 11 0x9384638484b985a998a7a96486a765a7a67491749764))).map Grid.toRows)
private def box11132_8_gram26_run0 : Option (Grid 12) := box11132_8_gram26_run0Rows.map Grid.ofRows
private theorem box11132_8_gram26_run0_eq : (box11132_8_gram22_right.bind (run row11132Orientation.signs 11 0x9384638484b985a998a7a96486a765a7a67491749764)) = box11132_8_gram26_run0 := by decide +kernel

private theorem box11132_8_gram26_run : box11132_8_gram22_right.bind (run row11132Orientation.signs 11 0x9384638484b985a998a7a96486a765a7a67491749764) = box11132_8_gram26_run0 :=
  box11132_8_gram26_run0_eq

private def box11132_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram26_run0 0 0 3 4 (59674285411884) false).map Grid.toRows)
private def box11132_8_gram26_left : Option (Grid 12) := box11132_8_gram26_leftRows.map Grid.ofRows
private theorem box11132_8_gram26_left_eq : splitChild? row11132Orientation.signs box11132_8_gram26_run0 0 0 3 4 (59674285411884) false = box11132_8_gram26_left := by decide +kernel

private def box11132_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram26_run0 0 0 3 4 (59674285411884) true).map Grid.toRows)
private def box11132_8_gram26_right : Option (Grid 12) := box11132_8_gram26_rightRows.map Grid.ofRows
private theorem box11132_8_gram26_right_eq : splitChild? row11132Orientation.signs box11132_8_gram26_run0 0 0 3 4 (59674285411884) true = box11132_8_gram26_right := by decide +kernel

private def box11132_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram26_left.bind (run row11132Orientation.signs 14 0x84b9b48282b5b243b498b39898408240904380433240936490414031))).map Grid.toRows)
private def box11132_8_gram27_run0 : Option (Grid 12) := box11132_8_gram27_run0Rows.map Grid.ofRows
private theorem box11132_8_gram27_run0_eq : (box11132_8_gram26_left.bind (run row11132Orientation.signs 14 0x84b9b48282b5b243b498b39898408240904380433240936490414031)) = box11132_8_gram27_run0 := by decide +kernel

private theorem box11132_8_gram27_run : box11132_8_gram26_left.bind (run row11132Orientation.signs 14 0x84b9b48282b5b243b498b39898408240904380433240936490414031) = box11132_8_gram27_run0 :=
  box11132_8_gram27_run0_eq

def box11132_8_gram27 : Tree 12 := .close 14 0x84b9b48282b5b243b498b39898408240904380433240936490414031
private theorem box11132_8_gram27_checked : box11132_8_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram27_run (by decide +kernel)

private def box11132_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram26_right.bind (run row11132Orientation.signs 30 0xb38686b5b694b394b48265324280824053a8b49882b5a38463848573b24380435362324084b953a8b498b39898a763a7b384a384a364936487434031))).map Grid.toRows)
private def box11132_8_gram28_run0 : Option (Grid 12) := box11132_8_gram28_run0Rows.map Grid.ofRows
private theorem box11132_8_gram28_run0_eq : (box11132_8_gram26_right.bind (run row11132Orientation.signs 30 0xb38686b5b694b394b48265324280824053a8b49882b5a38463848573b24380435362324084b953a8b498b39898a763a7b384a384a364936487434031)) = box11132_8_gram28_run0 := by decide +kernel

private theorem box11132_8_gram28_run : box11132_8_gram26_right.bind (run row11132Orientation.signs 30 0xb38686b5b694b394b48265324280824053a8b49882b5a38463848573b24380435362324084b953a8b498b39898a763a7b384a384a364936487434031) = box11132_8_gram28_run0 :=
  box11132_8_gram28_run0_eq

def box11132_8_gram28 : Tree 12 := .close 30 0xb38686b5b694b394b48265324280824053a8b49882b5a38463848573b24380435362324084b953a8b498b39898a763a7b384a384a364936487434031
private theorem box11132_8_gram28_checked : box11132_8_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram28_run (by decide +kernel)

def box11132_8_gram26 : Tree 12 := .split 11 0x9384638484b985a998a7a96486a765a7a67491749764 3 4 (59674285411884) box11132_8_gram27 box11132_8_gram28
private theorem box11132_8_gram26_checked : box11132_8_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram26_run box11132_8_gram26_left_eq box11132_8_gram26_right_eq box11132_8_gram27_checked box11132_8_gram28_checked

def box11132_8_gram22 : Tree 12 := .split 1 0x8743 4 7 (-146986131534513) box11132_8_gram23 box11132_8_gram26
private theorem box11132_8_gram22_checked : box11132_8_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram22_run box11132_8_gram22_left_eq box11132_8_gram22_right_eq box11132_8_gram23_checked box11132_8_gram26_checked

def box11132_8_gram10 : Tree 12 := .split 0 0x0 3 4 (47193201740620) box11132_8_gram11 box11132_8_gram22
private theorem box11132_8_gram10_checked : box11132_8_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram10_run box11132_8_gram10_left_eq box11132_8_gram10_right_eq box11132_8_gram11_checked box11132_8_gram22_checked

def box11132_8_gram2 : Tree 12 := .split 0 0x0 4 7 (-167028356456645) box11132_8_gram3 box11132_8_gram10
private theorem box11132_8_gram2_checked : box11132_8_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram2_run box11132_8_gram2_left_eq box11132_8_gram2_right_eq box11132_8_gram3_checked box11132_8_gram10_checked

private def box11132_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram1_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_8_gram29_run0 : Option (Grid 12) := box11132_8_gram29_run0Rows.map Grid.ofRows
private theorem box11132_8_gram29_run0_eq : (box11132_8_gram1_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_8_gram29_run0 := by decide +kernel

private theorem box11132_8_gram29_run : box11132_8_gram1_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_8_gram29_run0 :=
  box11132_8_gram29_run0_eq

private def box11132_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram29_run0 0 0 3 4 (93931909523190) false).map Grid.toRows)
private def box11132_8_gram29_left : Option (Grid 12) := box11132_8_gram29_leftRows.map Grid.ofRows
private theorem box11132_8_gram29_left_eq : splitChild? row11132Orientation.signs box11132_8_gram29_run0 0 0 3 4 (93931909523190) false = box11132_8_gram29_left := by decide +kernel

private def box11132_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram29_run0 0 0 3 4 (93931909523190) true).map Grid.toRows)
private def box11132_8_gram29_right : Option (Grid 12) := box11132_8_gram29_rightRows.map Grid.ofRows
private theorem box11132_8_gram29_right_eq : splitChild? row11132Orientation.signs box11132_8_gram29_run0 0 0 3 4 (93931909523190) true = box11132_8_gram29_right := by decide +kernel

private def box11132_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram29_left.bind (run row11132Orientation.signs 14 0x9364536284b998a76384a96486a765a7a67497643240743070434031))).map Grid.toRows)
private def box11132_8_gram30_run0 : Option (Grid 12) := box11132_8_gram30_run0Rows.map Grid.ofRows
private theorem box11132_8_gram30_run0_eq : (box11132_8_gram29_left.bind (run row11132Orientation.signs 14 0x9364536284b998a76384a96486a765a7a67497643240743070434031)) = box11132_8_gram30_run0 := by decide +kernel

private theorem box11132_8_gram30_run : box11132_8_gram29_left.bind (run row11132Orientation.signs 14 0x9364536284b998a76384a96486a765a7a67497643240743070434031) = box11132_8_gram30_run0 :=
  box11132_8_gram30_run0_eq

private def box11132_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram30_run0 0 0 4 7 (-140700871047602) false).map Grid.toRows)
private def box11132_8_gram30_left : Option (Grid 12) := box11132_8_gram30_leftRows.map Grid.ofRows
private theorem box11132_8_gram30_left_eq : splitChild? row11132Orientation.signs box11132_8_gram30_run0 0 0 4 7 (-140700871047602) false = box11132_8_gram30_left := by decide +kernel

private def box11132_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram30_run0 0 0 4 7 (-140700871047602) true).map Grid.toRows)
private def box11132_8_gram30_right : Option (Grid 12) := box11132_8_gram30_rightRows.map Grid.ofRows
private theorem box11132_8_gram30_right_eq : splitChild? row11132Orientation.signs box11132_8_gram30_run0 0 0 4 7 (-140700871047602) true = box11132_8_gram30_right := by decide +kernel

private def box11132_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram30_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_8_gram31_run0 : Option (Grid 12) := box11132_8_gram31_run0Rows.map Grid.ofRows
private theorem box11132_8_gram31_run0_eq : (box11132_8_gram30_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_8_gram31_run0 := by decide +kernel

private theorem box11132_8_gram31_run : box11132_8_gram30_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_8_gram31_run0 :=
  box11132_8_gram31_run0_eq

def box11132_8_gram31 : Tree 12 := .close 1 0x7043
private theorem box11132_8_gram31_checked : box11132_8_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram31_run (by decide +kernel)

private def box11132_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram30_right.bind (run row11132Orientation.signs 24 0x82b992b8b29882b598648573b24392435362b3426532824084b9b498b39898a786a763a753a7a974a674a37493749764))).map Grid.toRows)
private def box11132_8_gram32_run0 : Option (Grid 12) := box11132_8_gram32_run0Rows.map Grid.ofRows
private theorem box11132_8_gram32_run0_eq : (box11132_8_gram30_right.bind (run row11132Orientation.signs 24 0x82b992b8b29882b598648573b24392435362b3426532824084b9b498b39898a786a763a753a7a974a674a37493749764)) = box11132_8_gram32_run0 := by decide +kernel

private theorem box11132_8_gram32_run : box11132_8_gram30_right.bind (run row11132Orientation.signs 24 0x82b992b8b29882b598648573b24392435362b3426532824084b9b498b39898a786a763a753a7a974a674a37493749764) = box11132_8_gram32_run0 :=
  box11132_8_gram32_run0_eq

def box11132_8_gram32 : Tree 12 := .close 24 0x82b992b8b29882b598648573b24392435362b3426532824084b9b498b39898a786a763a753a7a974a674a37493749764
private theorem box11132_8_gram32_checked : box11132_8_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram32_run (by decide +kernel)

def box11132_8_gram30 : Tree 12 := .split 14 0x9364536284b998a76384a96486a765a7a67497643240743070434031 4 7 (-140700871047602) box11132_8_gram31 box11132_8_gram32
private theorem box11132_8_gram30_checked : box11132_8_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram30_run box11132_8_gram30_left_eq box11132_8_gram30_right_eq box11132_8_gram31_checked box11132_8_gram32_checked

private def box11132_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram29_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_8_gram33_run0 : Option (Grid 12) := box11132_8_gram33_run0Rows.map Grid.ofRows
private theorem box11132_8_gram33_run0_eq : (box11132_8_gram29_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_8_gram33_run0 := by decide +kernel

private theorem box11132_8_gram33_run : box11132_8_gram29_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_8_gram33_run0 :=
  box11132_8_gram33_run0_eq

def box11132_8_gram33 : Tree 12 := .close 1 0x7043
private theorem box11132_8_gram33_checked : box11132_8_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram33_run (by decide +kernel)

def box11132_8_gram29 : Tree 12 := .split 1 0x8743 3 4 (93931909523190) box11132_8_gram30 box11132_8_gram33
private theorem box11132_8_gram29_checked : box11132_8_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram29_run box11132_8_gram29_left_eq box11132_8_gram29_right_eq box11132_8_gram30_checked box11132_8_gram33_checked

def box11132_8_gram1 : Tree 12 := .split 0 0x0 3 4 (72155369083148) box11132_8_gram2 box11132_8_gram29
private theorem box11132_8_gram1_checked : box11132_8_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram1_run box11132_8_gram1_left_eq box11132_8_gram1_right_eq box11132_8_gram2_checked box11132_8_gram29_checked

private def box11132_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_8_gram34_run0 : Option (Grid 12) := box11132_8_gram34_run0Rows.map Grid.ofRows
private theorem box11132_8_gram34_run0_eq : (box11132_8_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_8_gram34_run0 := by decide +kernel

private theorem box11132_8_gram34_run : box11132_8_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_8_gram34_run0 :=
  box11132_8_gram34_run0_eq

private def box11132_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram34_run0 0 0 3 4 (79430850332191) false).map Grid.toRows)
private def box11132_8_gram34_left : Option (Grid 12) := box11132_8_gram34_leftRows.map Grid.ofRows
private theorem box11132_8_gram34_left_eq : splitChild? row11132Orientation.signs box11132_8_gram34_run0 0 0 3 4 (79430850332191) false = box11132_8_gram34_left := by decide +kernel

private def box11132_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram34_run0 0 0 3 4 (79430850332191) true).map Grid.toRows)
private def box11132_8_gram34_right : Option (Grid 12) := box11132_8_gram34_rightRows.map Grid.ofRows
private theorem box11132_8_gram34_right_eq : splitChild? row11132Orientation.signs box11132_8_gram34_run0 0 0 3 4 (79430850332191) true = box11132_8_gram34_right := by decide +kernel

private def box11132_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram34_left.bind (run row11132Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11132_8_gram35_run0 : Option (Grid 12) := box11132_8_gram35_run0Rows.map Grid.ofRows
private theorem box11132_8_gram35_run0_eq : (box11132_8_gram34_left.bind (run row11132Orientation.signs 1 0x3210)) = box11132_8_gram35_run0 := by decide +kernel

private theorem box11132_8_gram35_run : box11132_8_gram34_left.bind (run row11132Orientation.signs 1 0x3210) = box11132_8_gram35_run0 :=
  box11132_8_gram35_run0_eq

private def box11132_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram35_run0 0 0 4 7 (-86859456768118) false).map Grid.toRows)
private def box11132_8_gram35_left : Option (Grid 12) := box11132_8_gram35_leftRows.map Grid.ofRows
private theorem box11132_8_gram35_left_eq : splitChild? row11132Orientation.signs box11132_8_gram35_run0 0 0 4 7 (-86859456768118) false = box11132_8_gram35_left := by decide +kernel

private def box11132_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram35_run0 0 0 4 7 (-86859456768118) true).map Grid.toRows)
private def box11132_8_gram35_right : Option (Grid 12) := box11132_8_gram35_rightRows.map Grid.ofRows
private theorem box11132_8_gram35_right_eq : splitChild? row11132Orientation.signs box11132_8_gram35_run0 0 0 4 7 (-86859456768118) true = box11132_8_gram35_right := by decide +kernel

private theorem box11132_8_gram36_run : box11132_8_gram35_left.bind (run row11132Orientation.signs 0 0x0) = box11132_8_gram35_left :=
  run_from_zero row11132Orientation.signs 0 box11132_8_gram35_left

private def box11132_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram35_left 0 0 3 4 (50830942365141) false).map Grid.toRows)
private def box11132_8_gram36_left : Option (Grid 12) := box11132_8_gram36_leftRows.map Grid.ofRows
private theorem box11132_8_gram36_left_eq : splitChild? row11132Orientation.signs box11132_8_gram35_left 0 0 3 4 (50830942365141) false = box11132_8_gram36_left := by decide +kernel

private def box11132_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram35_left 0 0 3 4 (50830942365141) true).map Grid.toRows)
private def box11132_8_gram36_right : Option (Grid 12) := box11132_8_gram36_rightRows.map Grid.ofRows
private theorem box11132_8_gram36_right_eq : splitChild? row11132Orientation.signs box11132_8_gram35_left 0 0 3 4 (50830942365141) true = box11132_8_gram36_right := by decide +kernel

private def box11132_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram36_left.bind (run row11132Orientation.signs 9 0x93a7a3878754324054879384987487434031))).map Grid.toRows)
private def box11132_8_gram37_run0 : Option (Grid 12) := box11132_8_gram37_run0Rows.map Grid.ofRows
private theorem box11132_8_gram37_run0_eq : (box11132_8_gram36_left.bind (run row11132Orientation.signs 9 0x93a7a3878754324054879384987487434031)) = box11132_8_gram37_run0 := by decide +kernel

private theorem box11132_8_gram37_run : box11132_8_gram36_left.bind (run row11132Orientation.signs 9 0x93a7a3878754324054879384987487434031) = box11132_8_gram37_run0 :=
  box11132_8_gram37_run0_eq

private def box11132_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram37_run0 0 0 4 7 (-106901681690250) false).map Grid.toRows)
private def box11132_8_gram37_left : Option (Grid 12) := box11132_8_gram37_leftRows.map Grid.ofRows
private theorem box11132_8_gram37_left_eq : splitChild? row11132Orientation.signs box11132_8_gram37_run0 0 0 4 7 (-106901681690250) false = box11132_8_gram37_left := by decide +kernel

private def box11132_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram37_run0 0 0 4 7 (-106901681690250) true).map Grid.toRows)
private def box11132_8_gram37_right : Option (Grid 12) := box11132_8_gram37_rightRows.map Grid.ofRows
private theorem box11132_8_gram37_right_eq : splitChild? row11132Orientation.signs box11132_8_gram37_run0 0 0 4 7 (-106901681690250) true = box11132_8_gram37_right := by decide +kernel

private def box11132_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram37_left.bind (run row11132Orientation.signs 32 0x10636032326132602130632032a863a782b585748274a364b2545473a26342636032603153a953a893a763a7a374a36461946374914363a785749374a964a364936463a7a6749764))).map Grid.toRows)
private def box11132_8_gram38_run0 : Option (Grid 12) := box11132_8_gram38_run0Rows.map Grid.ofRows
private theorem box11132_8_gram38_run0_eq : (box11132_8_gram37_left.bind (run row11132Orientation.signs 32 0x10636032326132602130632032a863a782b585748274a364b2545473a26342636032603153a953a893a763a7a374a36461946374914363a785749374a964a364936463a7a6749764)) = box11132_8_gram38_run0 := by decide +kernel

private def box11132_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram38_run0.bind (run row11132Orientation.signs 4 0x1063603232613260))).map Grid.toRows)
private def box11132_8_gram38_run32 : Option (Grid 12) := box11132_8_gram38_run32Rows.map Grid.ofRows
private theorem box11132_8_gram38_run32_eq : (box11132_8_gram38_run0.bind (run row11132Orientation.signs 4 0x1063603232613260)) = box11132_8_gram38_run32 := by decide +kernel

private theorem box11132_8_gram38_run : box11132_8_gram37_left.bind (run row11132Orientation.signs 36 0x10636032326132602130632032a863a782b585748274a364b2545473a26342636032603153a953a893a763a7a374a36461946374914363a785749374a964a364936463a7a6749764) = box11132_8_gram38_run32 :=
  run_from_eq row11132Orientation.signs 32 4 0x10636032326132602130632032a863a782b585748274a364b2545473a26342636032603153a953a893a763a7a374a36461946374914363a785749374a964a364936463a7a6749764 box11132_8_gram38_run0_eq (box11132_8_gram38_run32_eq)

def box11132_8_gram38 : Tree 12 := .close 36 0x10636032326132602130632032a863a782b585748274a364b2545473a26342636032603153a953a893a763a7a374a36461946374914363a785749374a964a364936463a7a6749764
private theorem box11132_8_gram38_checked : box11132_8_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram38_run (by decide +kernel)

private def box11132_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram37_right.bind (run row11132Orientation.signs 3 0x319493749174))).map Grid.toRows)
private def box11132_8_gram39_run0 : Option (Grid 12) := box11132_8_gram39_run0Rows.map Grid.ofRows
private theorem box11132_8_gram39_run0_eq : (box11132_8_gram37_right.bind (run row11132Orientation.signs 3 0x319493749174)) = box11132_8_gram39_run0 := by decide +kernel

private theorem box11132_8_gram39_run : box11132_8_gram37_right.bind (run row11132Orientation.signs 3 0x319493749174) = box11132_8_gram39_run0 :=
  box11132_8_gram39_run0_eq

def box11132_8_gram39 : Tree 12 := .close 3 0x319493749174
private theorem box11132_8_gram39_checked : box11132_8_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram39_run (by decide +kernel)

def box11132_8_gram37 : Tree 12 := .split 9 0x93a7a3878754324054879384987487434031 4 7 (-106901681690250) box11132_8_gram38 box11132_8_gram39
private theorem box11132_8_gram37_checked : box11132_8_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram37_run box11132_8_gram37_left_eq box11132_8_gram37_right_eq box11132_8_gram38_checked box11132_8_gram39_checked

private def box11132_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram36_right.bind (run row11132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11132_8_gram40_run0 : Option (Grid 12) := box11132_8_gram40_run0Rows.map Grid.ofRows
private theorem box11132_8_gram40_run0_eq : (box11132_8_gram36_right.bind (run row11132Orientation.signs 1 0x4031)) = box11132_8_gram40_run0 := by decide +kernel

private theorem box11132_8_gram40_run : box11132_8_gram36_right.bind (run row11132Orientation.signs 1 0x4031) = box11132_8_gram40_run0 :=
  box11132_8_gram40_run0_eq

private def box11132_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram40_run0 0 0 4 7 (-106901681690250) false).map Grid.toRows)
private def box11132_8_gram40_left : Option (Grid 12) := box11132_8_gram40_leftRows.map Grid.ofRows
private theorem box11132_8_gram40_left_eq : splitChild? row11132Orientation.signs box11132_8_gram40_run0 0 0 4 7 (-106901681690250) false = box11132_8_gram40_left := by decide +kernel

private def box11132_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram40_run0 0 0 4 7 (-106901681690250) true).map Grid.toRows)
private def box11132_8_gram40_right : Option (Grid 12) := box11132_8_gram40_rightRows.map Grid.ofRows
private theorem box11132_8_gram40_right_eq : splitChild? row11132Orientation.signs box11132_8_gram40_run0 0 0 4 7 (-106901681690250) true = box11132_8_gram40_right := by decide +kernel

private def box11132_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram40_left.bind (run row11132Orientation.signs 12 0x84b998a782a5a964b25486a754a7a296a674976472648743))).map Grid.toRows)
private def box11132_8_gram41_run0 : Option (Grid 12) := box11132_8_gram41_run0Rows.map Grid.ofRows
private theorem box11132_8_gram41_run0_eq : (box11132_8_gram40_left.bind (run row11132Orientation.signs 12 0x84b998a782a5a964b25486a754a7a296a674976472648743)) = box11132_8_gram41_run0 := by decide +kernel

private theorem box11132_8_gram41_run : box11132_8_gram40_left.bind (run row11132Orientation.signs 12 0x84b998a782a5a964b25486a754a7a296a674976472648743) = box11132_8_gram41_run0 :=
  box11132_8_gram41_run0_eq

private def box11132_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram41_run0 0 0 3 4 (65130896348666) false).map Grid.toRows)
private def box11132_8_gram41_left : Option (Grid 12) := box11132_8_gram41_leftRows.map Grid.ofRows
private theorem box11132_8_gram41_left_eq : splitChild? row11132Orientation.signs box11132_8_gram41_run0 0 0 3 4 (65130896348666) false = box11132_8_gram41_left := by decide +kernel

private def box11132_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram41_run0 0 0 3 4 (65130896348666) true).map Grid.toRows)
private def box11132_8_gram41_right : Option (Grid 12) := box11132_8_gram41_rightRows.map Grid.ofRows
private theorem box11132_8_gram41_right_eq : splitChild? row11132Orientation.signs box11132_8_gram41_run0 0 0 3 4 (65130896348666) true = box11132_8_gram41_right := by decide +kernel

private def box11132_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram41_left.bind (run row11132Orientation.signs 23 0x43b993b8b39898a7b39493648743b4828740824084b993b898a782a5638470848674a27487437243804340313240))).map Grid.toRows)
private def box11132_8_gram42_run0 : Option (Grid 12) := box11132_8_gram42_run0Rows.map Grid.ofRows
private theorem box11132_8_gram42_run0_eq : (box11132_8_gram41_left.bind (run row11132Orientation.signs 23 0x43b993b8b39898a7b39493648743b4828740824084b993b898a782a5638470848674a27487437243804340313240)) = box11132_8_gram42_run0 := by decide +kernel

private theorem box11132_8_gram42_run : box11132_8_gram41_left.bind (run row11132Orientation.signs 23 0x43b993b8b39898a7b39493648743b4828740824084b993b898a782a5638470848674a27487437243804340313240) = box11132_8_gram42_run0 :=
  box11132_8_gram42_run0_eq

def box11132_8_gram42 : Tree 12 := .close 23 0x43b993b8b39898a7b39493648743b4828740824084b993b898a782a5638470848674a27487437243804340313240
private theorem box11132_8_gram42_checked : box11132_8_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram42_run (by decide +kernel)

private def box11132_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram41_right.bind (run row11132Orientation.signs 15 0x84b9b4828240b2438043324084b9b498b39898a7b3849384936487434031))).map Grid.toRows)
private def box11132_8_gram43_run0 : Option (Grid 12) := box11132_8_gram43_run0Rows.map Grid.ofRows
private theorem box11132_8_gram43_run0_eq : (box11132_8_gram41_right.bind (run row11132Orientation.signs 15 0x84b9b4828240b2438043324084b9b498b39898a7b3849384936487434031)) = box11132_8_gram43_run0 := by decide +kernel

private theorem box11132_8_gram43_run : box11132_8_gram41_right.bind (run row11132Orientation.signs 15 0x84b9b4828240b2438043324084b9b498b39898a7b3849384936487434031) = box11132_8_gram43_run0 :=
  box11132_8_gram43_run0_eq

def box11132_8_gram43 : Tree 12 := .close 15 0x84b9b4828240b2438043324084b9b498b39898a7b3849384936487434031
private theorem box11132_8_gram43_checked : box11132_8_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram43_run (by decide +kernel)

def box11132_8_gram41 : Tree 12 := .split 12 0x84b998a782a5a964b25486a754a7a296a674976472648743 3 4 (65130896348666) box11132_8_gram42 box11132_8_gram43
private theorem box11132_8_gram41_checked : box11132_8_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram41_run box11132_8_gram41_left_eq box11132_8_gram41_right_eq box11132_8_gram42_checked box11132_8_gram43_checked

private def box11132_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram40_right.bind (run row11132Orientation.signs 4 0x3074704370848743))).map Grid.toRows)
private def box11132_8_gram44_run0 : Option (Grid 12) := box11132_8_gram44_run0Rows.map Grid.ofRows
private theorem box11132_8_gram44_run0_eq : (box11132_8_gram40_right.bind (run row11132Orientation.signs 4 0x3074704370848743)) = box11132_8_gram44_run0 := by decide +kernel

private theorem box11132_8_gram44_run : box11132_8_gram40_right.bind (run row11132Orientation.signs 4 0x3074704370848743) = box11132_8_gram44_run0 :=
  box11132_8_gram44_run0_eq

def box11132_8_gram44 : Tree 12 := .close 4 0x3074704370848743
private theorem box11132_8_gram44_checked : box11132_8_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram44_run (by decide +kernel)

def box11132_8_gram40 : Tree 12 := .split 1 0x4031 4 7 (-106901681690250) box11132_8_gram41 box11132_8_gram44
private theorem box11132_8_gram40_checked : box11132_8_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram40_run box11132_8_gram40_left_eq box11132_8_gram40_right_eq box11132_8_gram41_checked box11132_8_gram44_checked

def box11132_8_gram36 : Tree 12 := .split 0 0x0 3 4 (50830942365141) box11132_8_gram37 box11132_8_gram40
private theorem box11132_8_gram36_checked : box11132_8_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram36_run box11132_8_gram36_left_eq box11132_8_gram36_right_eq box11132_8_gram37_checked box11132_8_gram40_checked

private def box11132_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram35_right.bind (run row11132Orientation.signs 10 0x9871984197a48194918498749174817487548743))).map Grid.toRows)
private def box11132_8_gram45_run0 : Option (Grid 12) := box11132_8_gram45_run0Rows.map Grid.ofRows
private theorem box11132_8_gram45_run0_eq : (box11132_8_gram35_right.bind (run row11132Orientation.signs 10 0x9871984197a48194918498749174817487548743)) = box11132_8_gram45_run0 := by decide +kernel

private theorem box11132_8_gram45_run : box11132_8_gram35_right.bind (run row11132Orientation.signs 10 0x9871984197a48194918498749174817487548743) = box11132_8_gram45_run0 :=
  box11132_8_gram45_run0_eq

def box11132_8_gram45 : Tree 12 := .close 10 0x9871984197a48194918498749174817487548743
private theorem box11132_8_gram45_checked : box11132_8_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram45_run (by decide +kernel)

def box11132_8_gram35 : Tree 12 := .split 1 0x3210 4 7 (-86859456768118) box11132_8_gram36 box11132_8_gram45
private theorem box11132_8_gram35_checked : box11132_8_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram35_run box11132_8_gram35_left_eq box11132_8_gram35_right_eq box11132_8_gram36_checked box11132_8_gram45_checked

private def box11132_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram34_right.bind (run row11132Orientation.signs 11 0x81438043403143104031431070844031431084314031))).map Grid.toRows)
private def box11132_8_gram46_run0 : Option (Grid 12) := box11132_8_gram46_run0Rows.map Grid.ofRows
private theorem box11132_8_gram46_run0_eq : (box11132_8_gram34_right.bind (run row11132Orientation.signs 11 0x81438043403143104031431070844031431084314031)) = box11132_8_gram46_run0 := by decide +kernel

private theorem box11132_8_gram46_run : box11132_8_gram34_right.bind (run row11132Orientation.signs 11 0x81438043403143104031431070844031431084314031) = box11132_8_gram46_run0 :=
  box11132_8_gram46_run0_eq

private def box11132_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram46_run0 0 0 4 7 (-88339127940571) false).map Grid.toRows)
private def box11132_8_gram46_left : Option (Grid 12) := box11132_8_gram46_leftRows.map Grid.ofRows
private theorem box11132_8_gram46_left_eq : splitChild? row11132Orientation.signs box11132_8_gram46_run0 0 0 4 7 (-88339127940571) false = box11132_8_gram46_left := by decide +kernel

private def box11132_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram46_run0 0 0 4 7 (-88339127940571) true).map Grid.toRows)
private def box11132_8_gram46_right : Option (Grid 12) := box11132_8_gram46_rightRows.map Grid.ofRows
private theorem box11132_8_gram46_right_eq : splitChild? row11132Orientation.signs box11132_8_gram46_run0 0 0 4 7 (-88339127940571) true = box11132_8_gram46_right := by decide +kernel

private def box11132_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram46_left.bind (run row11132Orientation.signs 4 0x4031431070848743))).map Grid.toRows)
private def box11132_8_gram47_run0 : Option (Grid 12) := box11132_8_gram47_run0Rows.map Grid.ofRows
private theorem box11132_8_gram47_run0_eq : (box11132_8_gram46_left.bind (run row11132Orientation.signs 4 0x4031431070848743)) = box11132_8_gram47_run0 := by decide +kernel

private theorem box11132_8_gram47_run : box11132_8_gram46_left.bind (run row11132Orientation.signs 4 0x4031431070848743) = box11132_8_gram47_run0 :=
  box11132_8_gram47_run0_eq

private def box11132_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram47_run0 0 0 4 7 (-107641517276476) false).map Grid.toRows)
private def box11132_8_gram47_left : Option (Grid 12) := box11132_8_gram47_leftRows.map Grid.ofRows
private theorem box11132_8_gram47_left_eq : splitChild? row11132Orientation.signs box11132_8_gram47_run0 0 0 4 7 (-107641517276476) false = box11132_8_gram47_left := by decide +kernel

private def box11132_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_8_gram47_run0 0 0 4 7 (-107641517276476) true).map Grid.toRows)
private def box11132_8_gram47_right : Option (Grid 12) := box11132_8_gram47_rightRows.map Grid.ofRows
private theorem box11132_8_gram47_right_eq : splitChild? row11132Orientation.signs box11132_8_gram47_run0 0 0 4 7 (-107641517276476) true = box11132_8_gram47_right := by decide +kernel

private def box11132_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram47_left.bind (run row11132Orientation.signs 13 0x84b9b482824084b998a782a5a964b25454a7a296a67497648743))).map Grid.toRows)
private def box11132_8_gram48_run0 : Option (Grid 12) := box11132_8_gram48_run0Rows.map Grid.ofRows
private theorem box11132_8_gram48_run0_eq : (box11132_8_gram47_left.bind (run row11132Orientation.signs 13 0x84b9b482824084b998a782a5a964b25454a7a296a67497648743)) = box11132_8_gram48_run0 := by decide +kernel

private theorem box11132_8_gram48_run : box11132_8_gram47_left.bind (run row11132Orientation.signs 13 0x84b9b482824084b998a782a5a964b25454a7a296a67497648743) = box11132_8_gram48_run0 :=
  box11132_8_gram48_run0_eq

def box11132_8_gram48 : Tree 12 := .close 13 0x84b9b482824084b998a782a5a964b25454a7a296a67497648743
private theorem box11132_8_gram48_checked : box11132_8_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box11132_8_gram48_run (by decide +kernel)

private def box11132_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram47_right.bind (run row11132Orientation.signs 15 0x84b9b482824084b998a782b58574a964b25454a74276a674976487407240))).map Grid.toRows)
private def box11132_8_gram49_run0 : Option (Grid 12) := box11132_8_gram49_run0Rows.map Grid.ofRows
private theorem box11132_8_gram49_run0_eq : (box11132_8_gram47_right.bind (run row11132Orientation.signs 15 0x84b9b482824084b998a782b58574a964b25454a74276a674976487407240)) = box11132_8_gram49_run0 := by decide +kernel

private theorem box11132_8_gram49_run : box11132_8_gram47_right.bind (run row11132Orientation.signs 15 0x84b9b482824084b998a782b58574a964b25454a74276a674976487407240) = box11132_8_gram49_run0 :=
  box11132_8_gram49_run0_eq

def box11132_8_gram49 : Tree 12 := .close 15 0x84b9b482824084b998a782b58574a964b25454a74276a674976487407240
private theorem box11132_8_gram49_checked : box11132_8_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram49_run (by decide +kernel)

def box11132_8_gram47 : Tree 12 := .split 4 0x4031431070848743 4 7 (-107641517276476) box11132_8_gram48 box11132_8_gram49
private theorem box11132_8_gram47_checked : box11132_8_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box11132_8_gram47_run box11132_8_gram47_left_eq box11132_8_gram47_right_eq box11132_8_gram48_checked box11132_8_gram49_checked

private def box11132_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_8_gram46_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310))).map Grid.toRows)
private def box11132_8_gram50_run0 : Option (Grid 12) := box11132_8_gram50_run0Rows.map Grid.ofRows
private theorem box11132_8_gram50_run0_eq : (box11132_8_gram46_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310)) = box11132_8_gram50_run0 := by decide +kernel

private theorem box11132_8_gram50_run : box11132_8_gram46_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310) = box11132_8_gram50_run0 :=
  box11132_8_gram50_run0_eq

def box11132_8_gram50 : Tree 12 := .close 6 0x817481437481847187404310
private theorem box11132_8_gram50_checked : box11132_8_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box11132_8_gram50_run (by decide +kernel)

def box11132_8_gram46 : Tree 12 := .split 11 0x81438043403143104031431070844031431084314031 4 7 (-88339127940571) box11132_8_gram47 box11132_8_gram50
private theorem box11132_8_gram46_checked : box11132_8_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram46_run box11132_8_gram46_left_eq box11132_8_gram46_right_eq box11132_8_gram47_checked box11132_8_gram50_checked

def box11132_8_gram34 : Tree 12 := .split 2 0x547672a4 3 4 (79430850332191) box11132_8_gram35 box11132_8_gram46
private theorem box11132_8_gram34_checked : box11132_8_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_8_gram34_run box11132_8_gram34_left_eq box11132_8_gram34_right_eq box11132_8_gram35_checked box11132_8_gram46_checked

def box11132_8_gram0 : Tree 12 := .split 3 0x74a982a4a342 4 7 (-126943906612381) box11132_8_gram1 box11132_8_gram34
private theorem box11132_8_gram0_checked : box11132_8_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_8_start = true :=
  Tree.checkToFrom_split_eq box11132_8_gram0_run box11132_8_gram0_left_eq box11132_8_gram0_right_eq box11132_8_gram1_checked box11132_8_gram34_checked

def box11132_8 : CoherenceTree 12 := .box box11132_8_gram0

theorem box11132_8_checked : box11132_8.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11132_8_gram0)
    box11132_8_start_eq box11132_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
