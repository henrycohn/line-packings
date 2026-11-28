module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11138_3_start : Option (Grid 12) := box11138_3_startRows.map Grid.ofRows
private theorem box11138_3_start_eq : (some (angleStart row11138Pattern row11138Cuts (204896190859312, 205265626766245))) = box11138_3_start := by decide +kernel

private theorem box11138_3_gram0_run : box11138_3_start.bind (run row11138Orientation.signs 0 0x0) = box11138_3_start :=
  run_from_zero row11138Orientation.signs 0 box11138_3_start

private def box11138_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_start 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11138_3_gram0_left : Option (Grid 12) := box11138_3_gram0_leftRows.map Grid.ofRows
private theorem box11138_3_gram0_left_eq : splitChild? row11138Orientation.signs box11138_3_start 0 0 3 4 (100172743658291) false = box11138_3_gram0_left := by decide +kernel

private def box11138_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_start 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11138_3_gram0_right : Option (Grid 12) := box11138_3_gram0_rightRows.map Grid.ofRows
private theorem box11138_3_gram0_right_eq : splitChild? row11138Orientation.signs box11138_3_start 0 0 3 4 (100172743658291) true = box11138_3_gram0_right := by decide +kernel

private def box11138_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_3_gram1_run0 : Option (Grid 12) := box11138_3_gram1_run0Rows.map Grid.ofRows
private theorem box11138_3_gram1_run0_eq : (box11138_3_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_3_gram1_run0 := by decide +kernel

private theorem box11138_3_gram1_run : box11138_3_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_3_gram1_run0 :=
  box11138_3_gram1_run0_eq

private def box11138_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram1_run0 0 0 4 7 (-124132867808171) false).map Grid.toRows)
private def box11138_3_gram1_left : Option (Grid 12) := box11138_3_gram1_leftRows.map Grid.ofRows
private theorem box11138_3_gram1_left_eq : splitChild? row11138Orientation.signs box11138_3_gram1_run0 0 0 4 7 (-124132867808171) false = box11138_3_gram1_left := by decide +kernel

private def box11138_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram1_run0 0 0 4 7 (-124132867808171) true).map Grid.toRows)
private def box11138_3_gram1_right : Option (Grid 12) := box11138_3_gram1_rightRows.map Grid.ofRows
private theorem box11138_3_gram1_right_eq : splitChild? row11138Orientation.signs box11138_3_gram1_run0 0 0 4 7 (-124132867808171) true = box11138_3_gram1_right := by decide +kernel

private theorem box11138_3_gram2_run : box11138_3_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_3_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_3_gram1_left

private def box11138_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram1_left 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11138_3_gram2_left : Option (Grid 12) := box11138_3_gram2_leftRows.map Grid.ofRows
private theorem box11138_3_gram2_left_eq : splitChild? row11138Orientation.signs box11138_3_gram1_left 0 0 3 4 (58500504407466) false = box11138_3_gram2_left := by decide +kernel

private def box11138_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram1_left 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11138_3_gram2_right : Option (Grid 12) := box11138_3_gram2_rightRows.map Grid.ofRows
private theorem box11138_3_gram2_right_eq : splitChild? row11138Orientation.signs box11138_3_gram1_left 0 0 3 4 (58500504407466) true = box11138_3_gram2_right := by decide +kernel

private def box11138_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031))).map Grid.toRows)
private def box11138_3_gram3_run0 : Option (Grid 12) := box11138_3_gram3_run0Rows.map Grid.ofRows
private theorem box11138_3_gram3_run0_eq : (box11138_3_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031)) = box11138_3_gram3_run0 := by decide +kernel

private theorem box11138_3_gram3_run : box11138_3_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031) = box11138_3_gram3_run0 :=
  box11138_3_gram3_run0_eq

private def box11138_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram3_run0 0 0 4 7 (-164699247287208) false).map Grid.toRows)
private def box11138_3_gram3_left : Option (Grid 12) := box11138_3_gram3_leftRows.map Grid.ofRows
private theorem box11138_3_gram3_left_eq : splitChild? row11138Orientation.signs box11138_3_gram3_run0 0 0 4 7 (-164699247287208) false = box11138_3_gram3_left := by decide +kernel

private def box11138_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram3_run0 0 0 4 7 (-164699247287208) true).map Grid.toRows)
private def box11138_3_gram3_right : Option (Grid 12) := box11138_3_gram3_rightRows.map Grid.ofRows
private theorem box11138_3_gram3_right_eq : splitChild? row11138Orientation.signs box11138_3_gram3_run0 0 0 4 7 (-164699247287208) true = box11138_3_gram3_right := by decide +kernel

private theorem box11138_3_gram4_run : box11138_3_gram3_left.bind (run row11138Orientation.signs 0 0x0) = box11138_3_gram3_left :=
  run_from_zero row11138Orientation.signs 0 box11138_3_gram3_left

private def box11138_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram3_left 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11138_3_gram4_left : Option (Grid 12) := box11138_3_gram4_leftRows.map Grid.ofRows
private theorem box11138_3_gram4_left_eq : splitChild? row11138Orientation.signs box11138_3_gram3_left 0 0 3 4 (37664384782054) false = box11138_3_gram4_left := by decide +kernel

private def box11138_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram3_left 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11138_3_gram4_right : Option (Grid 12) := box11138_3_gram4_rightRows.map Grid.ofRows
private theorem box11138_3_gram4_right_eq : splitChild? row11138Orientation.signs box11138_3_gram3_left 0 0 3 4 (37664384782054) true = box11138_3_gram4_right := by decide +kernel

private def box11138_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram4_left.bind (run row11138Orientation.signs 3 0x827384734031))).map Grid.toRows)
private def box11138_3_gram5_run0 : Option (Grid 12) := box11138_3_gram5_run0Rows.map Grid.ofRows
private theorem box11138_3_gram5_run0_eq : (box11138_3_gram4_left.bind (run row11138Orientation.signs 3 0x827384734031)) = box11138_3_gram5_run0 := by decide +kernel

private theorem box11138_3_gram5_run : box11138_3_gram4_left.bind (run row11138Orientation.signs 3 0x827384734031) = box11138_3_gram5_run0 :=
  box11138_3_gram5_run0_eq

private def box11138_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram5_run0 0 0 4 7 (-184982437026727) false).map Grid.toRows)
private def box11138_3_gram5_left : Option (Grid 12) := box11138_3_gram5_leftRows.map Grid.ofRows
private theorem box11138_3_gram5_left_eq : splitChild? row11138Orientation.signs box11138_3_gram5_run0 0 0 4 7 (-184982437026727) false = box11138_3_gram5_left := by decide +kernel

private def box11138_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram5_run0 0 0 4 7 (-184982437026727) true).map Grid.toRows)
private def box11138_3_gram5_right : Option (Grid 12) := box11138_3_gram5_rightRows.map Grid.ofRows
private theorem box11138_3_gram5_right_eq : splitChild? row11138Orientation.signs box11138_3_gram5_run0 0 0 4 7 (-184982437026727) true = box11138_3_gram5_right := by decide +kernel

private def box11138_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_3_gram6_run0 : Option (Grid 12) := box11138_3_gram6_run0Rows.map Grid.ofRows
private theorem box11138_3_gram6_run0_eq : (box11138_3_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_3_gram6_run0 := by decide +kernel

private theorem box11138_3_gram6_run : box11138_3_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_3_gram6_run0 :=
  box11138_3_gram6_run0_eq

def box11138_3_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_3_gram6_checked : box11138_3_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram6_run (by decide +kernel)

private def box11138_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram5_right.bind (run row11138Orientation.signs 15 0xb493b3989364638484b998a7a964a84384a7a697a876a674937491749764))).map Grid.toRows)
private def box11138_3_gram7_run0 : Option (Grid 12) := box11138_3_gram7_run0Rows.map Grid.ofRows
private theorem box11138_3_gram7_run0_eq : (box11138_3_gram5_right.bind (run row11138Orientation.signs 15 0xb493b3989364638484b998a7a964a84384a7a697a876a674937491749764)) = box11138_3_gram7_run0 := by decide +kernel

private theorem box11138_3_gram7_run : box11138_3_gram5_right.bind (run row11138Orientation.signs 15 0xb493b3989364638484b998a7a964a84384a7a697a876a674937491749764) = box11138_3_gram7_run0 :=
  box11138_3_gram7_run0_eq

private def box11138_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram7_run0 0 0 3 4 (27246324969348) false).map Grid.toRows)
private def box11138_3_gram7_left : Option (Grid 12) := box11138_3_gram7_leftRows.map Grid.ofRows
private theorem box11138_3_gram7_left_eq : splitChild? row11138Orientation.signs box11138_3_gram7_run0 0 0 3 4 (27246324969348) false = box11138_3_gram7_left := by decide +kernel

private def box11138_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram7_run0 0 0 3 4 (27246324969348) true).map Grid.toRows)
private def box11138_3_gram7_right : Option (Grid 12) := box11138_3_gram7_rightRows.map Grid.ofRows
private theorem box11138_3_gram7_right_eq : splitChild? row11138Orientation.signs box11138_3_gram7_run0 0 0 3 4 (27246324969348) true = box11138_3_gram7_right := by decide +kernel

private def box11138_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram7_left.bind (run row11138Orientation.signs 18 0x42b882b5b2a5b284ba93b493b243a2438243b3423240b38493648264b4938473b2434031))).map Grid.toRows)
private def box11138_3_gram8_run0 : Option (Grid 12) := box11138_3_gram8_run0Rows.map Grid.ofRows
private theorem box11138_3_gram8_run0_eq : (box11138_3_gram7_left.bind (run row11138Orientation.signs 18 0x42b882b5b2a5b284ba93b493b243a2438243b3423240b38493648264b4938473b2434031)) = box11138_3_gram8_run0 := by decide +kernel

private theorem box11138_3_gram8_run : box11138_3_gram7_left.bind (run row11138Orientation.signs 18 0x42b882b5b2a5b284ba93b493b243a2438243b3423240b38493648264b4938473b2434031) = box11138_3_gram8_run0 :=
  box11138_3_gram8_run0_eq

def box11138_3_gram8 : Tree 12 := .close 18 0x42b882b5b2a5b284ba93b493b243a2438243b3423240b38493648264b4938473b2434031
private theorem box11138_3_gram8_checked : box11138_3_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram8_run (by decide +kernel)

private def box11138_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram7_right.bind (run row11138Orientation.signs 12 0xb4323240b2a5b384ba93b4938473b243a243934140313240))).map Grid.toRows)
private def box11138_3_gram9_run0 : Option (Grid 12) := box11138_3_gram9_run0Rows.map Grid.ofRows
private theorem box11138_3_gram9_run0_eq : (box11138_3_gram7_right.bind (run row11138Orientation.signs 12 0xb4323240b2a5b384ba93b4938473b243a243934140313240)) = box11138_3_gram9_run0 := by decide +kernel

private theorem box11138_3_gram9_run : box11138_3_gram7_right.bind (run row11138Orientation.signs 12 0xb4323240b2a5b384ba93b4938473b243a243934140313240) = box11138_3_gram9_run0 :=
  box11138_3_gram9_run0_eq

def box11138_3_gram9 : Tree 12 := .close 12 0xb4323240b2a5b384ba93b4938473b243a243934140313240
private theorem box11138_3_gram9_checked : box11138_3_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram9_run (by decide +kernel)

def box11138_3_gram7 : Tree 12 := .split 15 0xb493b3989364638484b998a7a964a84384a7a697a876a674937491749764 3 4 (27246324969348) box11138_3_gram8 box11138_3_gram9
private theorem box11138_3_gram7_checked : box11138_3_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram7_run box11138_3_gram7_left_eq box11138_3_gram7_right_eq box11138_3_gram8_checked box11138_3_gram9_checked

def box11138_3_gram5 : Tree 12 := .split 3 0x827384734031 4 7 (-184982437026727) box11138_3_gram6 box11138_3_gram7
private theorem box11138_3_gram5_checked : box11138_3_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram5_run box11138_3_gram5_left_eq box11138_3_gram5_right_eq box11138_3_gram6_checked box11138_3_gram7_checked

private def box11138_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram4_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_3_gram10_run0 : Option (Grid 12) := box11138_3_gram10_run0Rows.map Grid.ofRows
private theorem box11138_3_gram10_run0_eq : (box11138_3_gram4_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_3_gram10_run0 := by decide +kernel

private theorem box11138_3_gram10_run : box11138_3_gram4_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_3_gram10_run0 :=
  box11138_3_gram10_run0_eq

def box11138_3_gram10 : Tree 12 := .close 1 0x7043
private theorem box11138_3_gram10_checked : box11138_3_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram10_run (by decide +kernel)

def box11138_3_gram4 : Tree 12 := .split 0 0x0 3 4 (37664384782054) box11138_3_gram5 box11138_3_gram10
private theorem box11138_3_gram4_checked : box11138_3_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram4_run box11138_3_gram4_left_eq box11138_3_gram4_right_eq box11138_3_gram5_checked box11138_3_gram10_checked

private theorem box11138_3_gram11_run : box11138_3_gram3_right.bind (run row11138Orientation.signs 0 0x0) = box11138_3_gram3_right :=
  run_from_zero row11138Orientation.signs 0 box11138_3_gram3_right

private def box11138_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram3_right 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11138_3_gram11_left : Option (Grid 12) := box11138_3_gram11_leftRows.map Grid.ofRows
private theorem box11138_3_gram11_left_eq : splitChild? row11138Orientation.signs box11138_3_gram3_right 0 0 3 4 (37664384782054) false = box11138_3_gram11_left := by decide +kernel

private def box11138_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram3_right 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11138_3_gram11_right : Option (Grid 12) := box11138_3_gram11_rightRows.map Grid.ofRows
private theorem box11138_3_gram11_right_eq : splitChild? row11138Orientation.signs box11138_3_gram3_right 0 0 3 4 (37664384782054) true = box11138_3_gram11_right := by decide +kernel

private def box11138_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram11_left.bind (run row11138Orientation.signs 4 0x827372a332404031))).map Grid.toRows)
private def box11138_3_gram12_run0 : Option (Grid 12) := box11138_3_gram12_run0Rows.map Grid.ofRows
private theorem box11138_3_gram12_run0_eq : (box11138_3_gram11_left.bind (run row11138Orientation.signs 4 0x827372a332404031)) = box11138_3_gram12_run0 := by decide +kernel

private theorem box11138_3_gram12_run : box11138_3_gram11_left.bind (run row11138Orientation.signs 4 0x827372a332404031) = box11138_3_gram12_run0 :=
  box11138_3_gram12_run0_eq

private def box11138_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram12_run0 0 0 4 7 (-144416057547690) false).map Grid.toRows)
private def box11138_3_gram12_left : Option (Grid 12) := box11138_3_gram12_leftRows.map Grid.ofRows
private theorem box11138_3_gram12_left_eq : splitChild? row11138Orientation.signs box11138_3_gram12_run0 0 0 4 7 (-144416057547690) false = box11138_3_gram12_left := by decide +kernel

private def box11138_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram12_run0 0 0 4 7 (-144416057547690) true).map Grid.toRows)
private def box11138_3_gram12_right : Option (Grid 12) := box11138_3_gram12_rightRows.map Grid.ofRows
private theorem box11138_3_gram12_right_eq : splitChild? row11138Orientation.signs box11138_3_gram12_run0 0 0 4 7 (-144416057547690) true = box11138_3_gram12_right := by decide +kernel

private def box11138_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram12_left.bind (run row11138Orientation.signs 6 0xb4a984a7a964a876a6749764))).map Grid.toRows)
private def box11138_3_gram13_run0 : Option (Grid 12) := box11138_3_gram13_run0Rows.map Grid.ofRows
private theorem box11138_3_gram13_run0_eq : (box11138_3_gram12_left.bind (run row11138Orientation.signs 6 0xb4a984a7a964a876a6749764)) = box11138_3_gram13_run0 := by decide +kernel

private theorem box11138_3_gram13_run : box11138_3_gram12_left.bind (run row11138Orientation.signs 6 0xb4a984a7a964a876a6749764) = box11138_3_gram13_run0 :=
  box11138_3_gram13_run0_eq

private def box11138_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram13_run0 0 0 3 4 (27246324969348) false).map Grid.toRows)
private def box11138_3_gram13_left : Option (Grid 12) := box11138_3_gram13_leftRows.map Grid.ofRows
private theorem box11138_3_gram13_left_eq : splitChild? row11138Orientation.signs box11138_3_gram13_run0 0 0 3 4 (27246324969348) false = box11138_3_gram13_left := by decide +kernel

private def box11138_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram13_run0 0 0 3 4 (27246324969348) true).map Grid.toRows)
private def box11138_3_gram13_right : Option (Grid 12) := box11138_3_gram13_rightRows.map Grid.ofRows
private theorem box11138_3_gram13_right_eq : splitChild? row11138Orientation.signs box11138_3_gram13_run0 0 0 3 4 (27246324969348) true = box11138_3_gram13_right := by decide +kernel

private def box11138_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram13_left.bind (run row11138Orientation.signs 15 0xb243b39898a7a84382439364847384a76374a872324063a4a24382434031))).map Grid.toRows)
private def box11138_3_gram14_run0 : Option (Grid 12) := box11138_3_gram14_run0Rows.map Grid.ofRows
private theorem box11138_3_gram14_run0_eq : (box11138_3_gram13_left.bind (run row11138Orientation.signs 15 0xb243b39898a7a84382439364847384a76374a872324063a4a24382434031)) = box11138_3_gram14_run0 := by decide +kernel

private theorem box11138_3_gram14_run : box11138_3_gram13_left.bind (run row11138Orientation.signs 15 0xb243b39898a7a84382439364847384a76374a872324063a4a24382434031) = box11138_3_gram14_run0 :=
  box11138_3_gram14_run0_eq

private def box11138_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram14_run0 0 0 4 7 (-154557652417449) false).map Grid.toRows)
private def box11138_3_gram14_left : Option (Grid 12) := box11138_3_gram14_leftRows.map Grid.ofRows
private theorem box11138_3_gram14_left_eq : splitChild? row11138Orientation.signs box11138_3_gram14_run0 0 0 4 7 (-154557652417449) false = box11138_3_gram14_left := by decide +kernel

private def box11138_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram14_run0 0 0 4 7 (-154557652417449) true).map Grid.toRows)
private def box11138_3_gram14_right : Option (Grid 12) := box11138_3_gram14_rightRows.map Grid.ofRows
private theorem box11138_3_gram14_right_eq : splitChild? row11138Orientation.signs box11138_3_gram14_run0 0 0 4 7 (-154557652417449) true = box11138_3_gram14_right := by decide +kernel

private def box11138_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram14_left.bind (run row11138Orientation.signs 12 0xb394b384b493b48284b9b39898a7a9749374976482648473))).map Grid.toRows)
private def box11138_3_gram15_run0 : Option (Grid 12) := box11138_3_gram15_run0Rows.map Grid.ofRows
private theorem box11138_3_gram15_run0_eq : (box11138_3_gram14_left.bind (run row11138Orientation.signs 12 0xb394b384b493b48284b9b39898a7a9749374976482648473)) = box11138_3_gram15_run0 := by decide +kernel

private theorem box11138_3_gram15_run : box11138_3_gram14_left.bind (run row11138Orientation.signs 12 0xb394b384b493b48284b9b39898a7a9749374976482648473) = box11138_3_gram15_run0 :=
  box11138_3_gram15_run0_eq

def box11138_3_gram15 : Tree 12 := .close 12 0xb394b384b493b48284b9b39898a7a9749374976482648473
private theorem box11138_3_gram15_checked : box11138_3_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram15_run (by decide +kernel)

private def box11138_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram14_right.bind (run row11138Orientation.signs 9 0xb493b483b342b498b39898a7937497648473))).map Grid.toRows)
private def box11138_3_gram16_run0 : Option (Grid 12) := box11138_3_gram16_run0Rows.map Grid.ofRows
private theorem box11138_3_gram16_run0_eq : (box11138_3_gram14_right.bind (run row11138Orientation.signs 9 0xb493b483b342b498b39898a7937497648473)) = box11138_3_gram16_run0 := by decide +kernel

private theorem box11138_3_gram16_run : box11138_3_gram14_right.bind (run row11138Orientation.signs 9 0xb493b483b342b498b39898a7937497648473) = box11138_3_gram16_run0 :=
  box11138_3_gram16_run0_eq

def box11138_3_gram16 : Tree 12 := .close 9 0xb493b483b342b498b39898a7937497648473
private theorem box11138_3_gram16_checked : box11138_3_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram16_run (by decide +kernel)

def box11138_3_gram14 : Tree 12 := .split 15 0xb243b39898a7a84382439364847384a76374a872324063a4a24382434031 4 7 (-154557652417449) box11138_3_gram15 box11138_3_gram16
private theorem box11138_3_gram14_checked : box11138_3_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram14_run box11138_3_gram14_left_eq box11138_3_gram14_right_eq box11138_3_gram15_checked box11138_3_gram16_checked

private def box11138_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram13_right.bind (run row11138Orientation.signs 23 0xb2a5b2848264ba93b493b2438243937284b9b39898a784a79276936472a3a863a24363427261324063a493744031))).map Grid.toRows)
private def box11138_3_gram17_run0 : Option (Grid 12) := box11138_3_gram17_run0Rows.map Grid.ofRows
private theorem box11138_3_gram17_run0_eq : (box11138_3_gram13_right.bind (run row11138Orientation.signs 23 0xb2a5b2848264ba93b493b2438243937284b9b39898a784a79276936472a3a863a24363427261324063a493744031)) = box11138_3_gram17_run0 := by decide +kernel

private theorem box11138_3_gram17_run : box11138_3_gram13_right.bind (run row11138Orientation.signs 23 0xb2a5b2848264ba93b493b2438243937284b9b39898a784a79276936472a3a863a24363427261324063a493744031) = box11138_3_gram17_run0 :=
  box11138_3_gram17_run0_eq

def box11138_3_gram17 : Tree 12 := .close 23 0xb2a5b2848264ba93b493b2438243937284b9b39898a784a79276936472a3a863a24363427261324063a493744031
private theorem box11138_3_gram17_checked : box11138_3_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram17_run (by decide +kernel)

def box11138_3_gram13 : Tree 12 := .split 6 0xb4a984a7a964a876a6749764 3 4 (27246324969348) box11138_3_gram14 box11138_3_gram17
private theorem box11138_3_gram13_checked : box11138_3_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram13_run box11138_3_gram13_left_eq box11138_3_gram13_right_eq box11138_3_gram14_checked box11138_3_gram17_checked

private def box11138_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram12_right.bind (run row11138Orientation.signs 10 0xb4a96374a96472a3a24384a763a4a67497647264))).map Grid.toRows)
private def box11138_3_gram18_run0 : Option (Grid 12) := box11138_3_gram18_run0Rows.map Grid.ofRows
private theorem box11138_3_gram18_run0_eq : (box11138_3_gram12_right.bind (run row11138Orientation.signs 10 0xb4a96374a96472a3a24384a763a4a67497647264)) = box11138_3_gram18_run0 := by decide +kernel

private theorem box11138_3_gram18_run : box11138_3_gram12_right.bind (run row11138Orientation.signs 10 0xb4a96374a96472a3a24384a763a4a67497647264) = box11138_3_gram18_run0 :=
  box11138_3_gram18_run0_eq

private def box11138_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram18_run0 0 0 3 4 (27246324969348) false).map Grid.toRows)
private def box11138_3_gram18_left : Option (Grid 12) := box11138_3_gram18_leftRows.map Grid.ofRows
private theorem box11138_3_gram18_left_eq : splitChild? row11138Orientation.signs box11138_3_gram18_run0 0 0 3 4 (27246324969348) false = box11138_3_gram18_left := by decide +kernel

private def box11138_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram18_run0 0 0 3 4 (27246324969348) true).map Grid.toRows)
private def box11138_3_gram18_right : Option (Grid 12) := box11138_3_gram18_rightRows.map Grid.ofRows
private theorem box11138_3_gram18_right_eq : splitChild? row11138Orientation.signs box11138_3_gram18_run0 0 0 3 4 (27246324969348) true = box11138_3_gram18_right := by decide +kernel

private def box11138_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram18_left.bind (run row11138Orientation.signs 21 0xb25454a3b493b2939273b2439372726132402130532053b8a397b3843284937493648264847350424031))).map Grid.toRows)
private def box11138_3_gram19_run0 : Option (Grid 12) := box11138_3_gram19_run0Rows.map Grid.ofRows
private theorem box11138_3_gram19_run0_eq : (box11138_3_gram18_left.bind (run row11138Orientation.signs 21 0xb25454a3b493b2939273b2439372726132402130532053b8a397b3843284937493648264847350424031)) = box11138_3_gram19_run0 := by decide +kernel

private theorem box11138_3_gram19_run : box11138_3_gram18_left.bind (run row11138Orientation.signs 21 0xb25454a3b493b2939273b2439372726132402130532053b8a397b3843284937493648264847350424031) = box11138_3_gram19_run0 :=
  box11138_3_gram19_run0_eq

def box11138_3_gram19 : Tree 12 := .close 21 0xb25454a3b493b2939273b2439372726132402130532053b8a397b3843284937493648264847350424031
private theorem box11138_3_gram19_checked : box11138_3_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram19_run (by decide +kernel)

private def box11138_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram18_right.bind (run row11138Orientation.signs 17 0x70434362704272403240423070a4639493749364326472a3a243a043704240313240))).map Grid.toRows)
private def box11138_3_gram20_run0 : Option (Grid 12) := box11138_3_gram20_run0Rows.map Grid.ofRows
private theorem box11138_3_gram20_run0_eq : (box11138_3_gram18_right.bind (run row11138Orientation.signs 17 0x70434362704272403240423070a4639493749364326472a3a243a043704240313240)) = box11138_3_gram20_run0 := by decide +kernel

private theorem box11138_3_gram20_run : box11138_3_gram18_right.bind (run row11138Orientation.signs 17 0x70434362704272403240423070a4639493749364326472a3a243a043704240313240) = box11138_3_gram20_run0 :=
  box11138_3_gram20_run0_eq

def box11138_3_gram20 : Tree 12 := .close 17 0x70434362704272403240423070a4639493749364326472a3a243a043704240313240
private theorem box11138_3_gram20_checked : box11138_3_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram20_run (by decide +kernel)

def box11138_3_gram18 : Tree 12 := .split 10 0xb4a96374a96472a3a24384a763a4a67497647264 3 4 (27246324969348) box11138_3_gram19 box11138_3_gram20
private theorem box11138_3_gram18_checked : box11138_3_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram18_run box11138_3_gram18_left_eq box11138_3_gram18_right_eq box11138_3_gram19_checked box11138_3_gram20_checked

def box11138_3_gram12 : Tree 12 := .split 4 0x827372a332404031 4 7 (-144416057547690) box11138_3_gram13 box11138_3_gram18
private theorem box11138_3_gram12_checked : box11138_3_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram12_run box11138_3_gram12_left_eq box11138_3_gram12_right_eq box11138_3_gram13_checked box11138_3_gram18_checked

private def box11138_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram11_right.bind (run row11138Orientation.signs 21 0x84628243804384a7a872824384a750a2a872a27382735432726172a3a2432143536263423240a0434031))).map Grid.toRows)
private def box11138_3_gram21_run0 : Option (Grid 12) := box11138_3_gram21_run0Rows.map Grid.ofRows
private theorem box11138_3_gram21_run0_eq : (box11138_3_gram11_right.bind (run row11138Orientation.signs 21 0x84628243804384a7a872824384a750a2a872a27382735432726172a3a2432143536263423240a0434031)) = box11138_3_gram21_run0 := by decide +kernel

private theorem box11138_3_gram21_run : box11138_3_gram11_right.bind (run row11138Orientation.signs 21 0x84628243804384a7a872824384a750a2a872a27382735432726172a3a2432143536263423240a0434031) = box11138_3_gram21_run0 :=
  box11138_3_gram21_run0_eq

private def box11138_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram21_run0 0 0 4 7 (-144416057547690) false).map Grid.toRows)
private def box11138_3_gram21_left : Option (Grid 12) := box11138_3_gram21_leftRows.map Grid.ofRows
private theorem box11138_3_gram21_left_eq : splitChild? row11138Orientation.signs box11138_3_gram21_run0 0 0 4 7 (-144416057547690) false = box11138_3_gram21_left := by decide +kernel

private def box11138_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram21_run0 0 0 4 7 (-144416057547690) true).map Grid.toRows)
private def box11138_3_gram21_right : Option (Grid 12) := box11138_3_gram21_rightRows.map Grid.ofRows
private theorem box11138_3_gram21_right_eq : splitChild? row11138Orientation.signs box11138_3_gram21_run0 0 0 4 7 (-144416057547690) true = box11138_3_gram21_right := by decide +kernel

private def box11138_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram21_left.bind (run row11138Orientation.signs 19 0x42a5548284628540824084b998a782a5a964a8638043854084b998a763a7a974a67497648473))).map Grid.toRows)
private def box11138_3_gram22_run0 : Option (Grid 12) := box11138_3_gram22_run0Rows.map Grid.ofRows
private theorem box11138_3_gram22_run0_eq : (box11138_3_gram21_left.bind (run row11138Orientation.signs 19 0x42a5548284628540824084b998a782a5a964a8638043854084b998a763a7a974a67497648473)) = box11138_3_gram22_run0 := by decide +kernel

private theorem box11138_3_gram22_run : box11138_3_gram21_left.bind (run row11138Orientation.signs 19 0x42a5548284628540824084b998a782a5a964a8638043854084b998a763a7a974a67497648473) = box11138_3_gram22_run0 :=
  box11138_3_gram22_run0_eq

def box11138_3_gram22 : Tree 12 := .close 19 0x42a5548284628540824084b998a782a5a964a8638043854084b998a763a7a974a67497648473
private theorem box11138_3_gram22_checked : box11138_3_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram22_run (by decide +kernel)

private def box11138_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram21_right.bind (run row11138Orientation.signs 20 0x43b993b8b39898a7b394a9649364b482a87293729362824084b998a7427663a4a974a67492749764))).map Grid.toRows)
private def box11138_3_gram23_run0 : Option (Grid 12) := box11138_3_gram23_run0Rows.map Grid.ofRows
private theorem box11138_3_gram23_run0_eq : (box11138_3_gram21_right.bind (run row11138Orientation.signs 20 0x43b993b8b39898a7b394a9649364b482a87293729362824084b998a7427663a4a974a67492749764)) = box11138_3_gram23_run0 := by decide +kernel

private theorem box11138_3_gram23_run : box11138_3_gram21_right.bind (run row11138Orientation.signs 20 0x43b993b8b39898a7b394a9649364b482a87293729362824084b998a7427663a4a974a67492749764) = box11138_3_gram23_run0 :=
  box11138_3_gram23_run0_eq

def box11138_3_gram23 : Tree 12 := .close 20 0x43b993b8b39898a7b394a9649364b482a87293729362824084b998a7427663a4a974a67492749764
private theorem box11138_3_gram23_checked : box11138_3_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram23_run (by decide +kernel)

def box11138_3_gram21 : Tree 12 := .split 21 0x84628243804384a7a872824384a750a2a872a27382735432726172a3a2432143536263423240a0434031 4 7 (-144416057547690) box11138_3_gram22 box11138_3_gram23
private theorem box11138_3_gram21_checked : box11138_3_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram21_run box11138_3_gram21_left_eq box11138_3_gram21_right_eq box11138_3_gram22_checked box11138_3_gram23_checked

def box11138_3_gram11 : Tree 12 := .split 0 0x0 3 4 (37664384782054) box11138_3_gram12 box11138_3_gram21
private theorem box11138_3_gram11_checked : box11138_3_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram11_run box11138_3_gram11_left_eq box11138_3_gram11_right_eq box11138_3_gram12_checked box11138_3_gram21_checked

def box11138_3_gram3 : Tree 12 := .split 4 0xa042a24332404031 4 7 (-164699247287208) box11138_3_gram4 box11138_3_gram11
private theorem box11138_3_gram3_checked : box11138_3_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram3_run box11138_3_gram3_left_eq box11138_3_gram3_right_eq box11138_3_gram4_checked box11138_3_gram11_checked

private def box11138_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram2_right.bind (run row11138Orientation.signs 9 0x8273a863634272613240a67474a384734031))).map Grid.toRows)
private def box11138_3_gram24_run0 : Option (Grid 12) := box11138_3_gram24_run0Rows.map Grid.ofRows
private theorem box11138_3_gram24_run0_eq : (box11138_3_gram2_right.bind (run row11138Orientation.signs 9 0x8273a863634272613240a67474a384734031)) = box11138_3_gram24_run0 := by decide +kernel

private theorem box11138_3_gram24_run : box11138_3_gram2_right.bind (run row11138Orientation.signs 9 0x8273a863634272613240a67474a384734031) = box11138_3_gram24_run0 :=
  box11138_3_gram24_run0_eq

private def box11138_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram24_run0 0 0 4 7 (-148837343027512) false).map Grid.toRows)
private def box11138_3_gram24_left : Option (Grid 12) := box11138_3_gram24_leftRows.map Grid.ofRows
private theorem box11138_3_gram24_left_eq : splitChild? row11138Orientation.signs box11138_3_gram24_run0 0 0 4 7 (-148837343027512) false = box11138_3_gram24_left := by decide +kernel

private def box11138_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram24_run0 0 0 4 7 (-148837343027512) true).map Grid.toRows)
private def box11138_3_gram24_right : Option (Grid 12) := box11138_3_gram24_rightRows.map Grid.ofRows
private theorem box11138_3_gram24_right_eq : splitChild? row11138Orientation.signs box11138_3_gram24_run0 0 0 4 7 (-148837343027512) true = box11138_3_gram24_right := by decide +kernel

private def box11138_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram24_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_3_gram25_run0 : Option (Grid 12) := box11138_3_gram25_run0Rows.map Grid.ofRows
private theorem box11138_3_gram25_run0_eq : (box11138_3_gram24_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_3_gram25_run0 := by decide +kernel

private theorem box11138_3_gram25_run : box11138_3_gram24_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_3_gram25_run0 :=
  box11138_3_gram25_run0_eq

def box11138_3_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_3_gram25_checked : box11138_3_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram25_run (by decide +kernel)

private def box11138_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram24_right.bind (run row11138Orientation.signs 24 0x84b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084a763a7a67493749764))).map Grid.toRows)
private def box11138_3_gram26_run0 : Option (Grid 12) := box11138_3_gram26_run0Rows.map Grid.ofRows
private theorem box11138_3_gram26_run0_eq : (box11138_3_gram24_right.bind (run row11138Orientation.signs 24 0x84b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084a763a7a67493749764)) = box11138_3_gram26_run0 := by decide +kernel

private theorem box11138_3_gram26_run : box11138_3_gram24_right.bind (run row11138Orientation.signs 24 0x84b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084a763a7a67493749764) = box11138_3_gram26_run0 :=
  box11138_3_gram26_run0_eq

def box11138_3_gram26 : Tree 12 := .close 24 0x84b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084a763a7a67493749764
private theorem box11138_3_gram26_checked : box11138_3_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram26_run (by decide +kernel)

def box11138_3_gram24 : Tree 12 := .split 9 0x8273a863634272613240a67474a384734031 4 7 (-148837343027512) box11138_3_gram25 box11138_3_gram26
private theorem box11138_3_gram24_checked : box11138_3_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram24_run box11138_3_gram24_left_eq box11138_3_gram24_right_eq box11138_3_gram25_checked box11138_3_gram26_checked

def box11138_3_gram2 : Tree 12 := .split 0 0x0 3 4 (58500504407466) box11138_3_gram3 box11138_3_gram24
private theorem box11138_3_gram2_checked : box11138_3_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram2_run box11138_3_gram2_left_eq box11138_3_gram2_right_eq box11138_3_gram3_checked box11138_3_gram24_checked

private theorem box11138_3_gram27_run : box11138_3_gram1_right.bind (run row11138Orientation.signs 0 0x0) = box11138_3_gram1_right :=
  run_from_zero row11138Orientation.signs 0 box11138_3_gram1_right

private def box11138_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram1_right 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11138_3_gram27_left : Option (Grid 12) := box11138_3_gram27_leftRows.map Grid.ofRows
private theorem box11138_3_gram27_left_eq : splitChild? row11138Orientation.signs box11138_3_gram1_right 0 0 3 4 (58500504407466) false = box11138_3_gram27_left := by decide +kernel

private def box11138_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram1_right 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11138_3_gram27_right : Option (Grid 12) := box11138_3_gram27_rightRows.map Grid.ofRows
private theorem box11138_3_gram27_right_eq : splitChild? row11138Orientation.signs box11138_3_gram1_right 0 0 3 4 (58500504407466) true = box11138_3_gram27_right := by decide +kernel

private def box11138_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram27_left.bind (run row11138Orientation.signs 3 0xa24332404031))).map Grid.toRows)
private def box11138_3_gram28_run0 : Option (Grid 12) := box11138_3_gram28_run0Rows.map Grid.ofRows
private theorem box11138_3_gram28_run0_eq : (box11138_3_gram27_left.bind (run row11138Orientation.signs 3 0xa24332404031)) = box11138_3_gram28_run0 := by decide +kernel

private theorem box11138_3_gram28_run : box11138_3_gram27_left.bind (run row11138Orientation.signs 3 0xa24332404031) = box11138_3_gram28_run0 :=
  box11138_3_gram28_run0_eq

private def box11138_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram28_run0 0 0 4 7 (-83566488329134) false).map Grid.toRows)
private def box11138_3_gram28_left : Option (Grid 12) := box11138_3_gram28_leftRows.map Grid.ofRows
private theorem box11138_3_gram28_left_eq : splitChild? row11138Orientation.signs box11138_3_gram28_run0 0 0 4 7 (-83566488329134) false = box11138_3_gram28_left := by decide +kernel

private def box11138_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram28_run0 0 0 4 7 (-83566488329134) true).map Grid.toRows)
private def box11138_3_gram28_right : Option (Grid 12) := box11138_3_gram28_rightRows.map Grid.ofRows
private theorem box11138_3_gram28_right_eq : splitChild? row11138Orientation.signs box11138_3_gram28_run0 0 0 4 7 (-83566488329134) true = box11138_3_gram28_right := by decide +kernel

private def box11138_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram28_left.bind (run row11138Orientation.signs 2 0xa6747264))).map Grid.toRows)
private def box11138_3_gram29_run0 : Option (Grid 12) := box11138_3_gram29_run0Rows.map Grid.ofRows
private theorem box11138_3_gram29_run0_eq : (box11138_3_gram28_left.bind (run row11138Orientation.signs 2 0xa6747264)) = box11138_3_gram29_run0 := by decide +kernel

private theorem box11138_3_gram29_run : box11138_3_gram28_left.bind (run row11138Orientation.signs 2 0xa6747264) = box11138_3_gram29_run0 :=
  box11138_3_gram29_run0_eq

private def box11138_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram29_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11138_3_gram29_left : Option (Grid 12) := box11138_3_gram29_leftRows.map Grid.ofRows
private theorem box11138_3_gram29_left_eq : splitChild? row11138Orientation.signs box11138_3_gram29_run0 0 0 3 4 (37664384782054) false = box11138_3_gram29_left := by decide +kernel

private def box11138_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram29_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11138_3_gram29_right : Option (Grid 12) := box11138_3_gram29_rightRows.map Grid.ofRows
private theorem box11138_3_gram29_right_eq : splitChild? row11138Orientation.signs box11138_3_gram29_run0 0 0 3 4 (37664384782054) true = box11138_3_gram29_right := by decide +kernel

private def box11138_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram29_left.bind (run row11138Orientation.signs 3 0x327663a47243))).map Grid.toRows)
private def box11138_3_gram30_run0 : Option (Grid 12) := box11138_3_gram30_run0Rows.map Grid.ofRows
private theorem box11138_3_gram30_run0_eq : (box11138_3_gram29_left.bind (run row11138Orientation.signs 3 0x327663a47243)) = box11138_3_gram30_run0 := by decide +kernel

private theorem box11138_3_gram30_run : box11138_3_gram29_left.bind (run row11138Orientation.signs 3 0x327663a47243) = box11138_3_gram30_run0 :=
  box11138_3_gram30_run0_eq

def box11138_3_gram30 : Tree 12 := .close 3 0x327663a47243
private theorem box11138_3_gram30_checked : box11138_3_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram30_run (by decide +kernel)

private def box11138_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram29_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031))).map Grid.toRows)
private def box11138_3_gram31_run0 : Option (Grid 12) := box11138_3_gram31_run0Rows.map Grid.ofRows
private theorem box11138_3_gram31_run0_eq : (box11138_3_gram29_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031)) = box11138_3_gram31_run0 := by decide +kernel

private theorem box11138_3_gram31_run : box11138_3_gram29_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031) = box11138_3_gram31_run0 :=
  box11138_3_gram31_run0_eq

def box11138_3_gram31 : Tree 12 := .close 8 0x207372437043324070a4a043a0424031
private theorem box11138_3_gram31_checked : box11138_3_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram31_run (by decide +kernel)

def box11138_3_gram29 : Tree 12 := .split 2 0xa6747264 3 4 (37664384782054) box11138_3_gram30 box11138_3_gram31
private theorem box11138_3_gram29_checked : box11138_3_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram29_run box11138_3_gram29_left_eq box11138_3_gram29_right_eq box11138_3_gram30_checked box11138_3_gram31_checked

private def box11138_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram28_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243))).map Grid.toRows)
private def box11138_3_gram32_run0 : Option (Grid 12) := box11138_3_gram32_run0Rows.map Grid.ofRows
private theorem box11138_3_gram32_run0_eq : (box11138_3_gram28_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243)) = box11138_3_gram32_run0 := by decide +kernel

private theorem box11138_3_gram32_run : box11138_3_gram28_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243) = box11138_3_gram32_run0 :=
  box11138_3_gram32_run0_eq

def box11138_3_gram32 : Tree 12 := .close 4 0x32a4a27432747243
private theorem box11138_3_gram32_checked : box11138_3_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram32_run (by decide +kernel)

def box11138_3_gram28 : Tree 12 := .split 3 0xa24332404031 4 7 (-83566488329134) box11138_3_gram29 box11138_3_gram32
private theorem box11138_3_gram28_checked : box11138_3_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram28_run box11138_3_gram28_left_eq box11138_3_gram28_right_eq box11138_3_gram29_checked box11138_3_gram32_checked

private def box11138_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram27_right.bind (run row11138Orientation.signs 7 0xa04270422130427672a332404031))).map Grid.toRows)
private def box11138_3_gram33_run0 : Option (Grid 12) := box11138_3_gram33_run0Rows.map Grid.ofRows
private theorem box11138_3_gram33_run0_eq : (box11138_3_gram27_right.bind (run row11138Orientation.signs 7 0xa04270422130427672a332404031)) = box11138_3_gram33_run0 := by decide +kernel

private theorem box11138_3_gram33_run : box11138_3_gram27_right.bind (run row11138Orientation.signs 7 0xa04270422130427672a332404031) = box11138_3_gram33_run0 :=
  box11138_3_gram33_run0_eq

private def box11138_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram33_run0 0 0 4 7 (-86865344566270) false).map Grid.toRows)
private def box11138_3_gram33_left : Option (Grid 12) := box11138_3_gram33_leftRows.map Grid.ofRows
private theorem box11138_3_gram33_left_eq : splitChild? row11138Orientation.signs box11138_3_gram33_run0 0 0 4 7 (-86865344566270) false = box11138_3_gram33_left := by decide +kernel

private def box11138_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram33_run0 0 0 4 7 (-86865344566270) true).map Grid.toRows)
private def box11138_3_gram33_right : Option (Grid 12) := box11138_3_gram33_rightRows.map Grid.ofRows
private theorem box11138_3_gram33_right_eq : splitChild? row11138Orientation.signs box11138_3_gram33_run0 0 0 4 7 (-86865344566270) true = box11138_3_gram33_right := by decide +kernel

private def box11138_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram33_left.bind (run row11138Orientation.signs 12 0x84a7a8728462824084a7a8728462a9648273a67497647264))).map Grid.toRows)
private def box11138_3_gram34_run0 : Option (Grid 12) := box11138_3_gram34_run0Rows.map Grid.ofRows
private theorem box11138_3_gram34_run0_eq : (box11138_3_gram33_left.bind (run row11138Orientation.signs 12 0x84a7a8728462824084a7a8728462a9648273a67497647264)) = box11138_3_gram34_run0 := by decide +kernel

private theorem box11138_3_gram34_run : box11138_3_gram33_left.bind (run row11138Orientation.signs 12 0x84a7a8728462824084a7a8728462a9648273a67497647264) = box11138_3_gram34_run0 :=
  box11138_3_gram34_run0_eq

private def box11138_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram34_run0 0 0 3 4 (79336624032878) false).map Grid.toRows)
private def box11138_3_gram34_left : Option (Grid 12) := box11138_3_gram34_leftRows.map Grid.ofRows
private theorem box11138_3_gram34_left_eq : splitChild? row11138Orientation.signs box11138_3_gram34_run0 0 0 3 4 (79336624032878) false = box11138_3_gram34_left := by decide +kernel

private def box11138_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_3_gram34_run0 0 0 3 4 (79336624032878) true).map Grid.toRows)
private def box11138_3_gram34_right : Option (Grid 12) := box11138_3_gram34_rightRows.map Grid.ofRows
private theorem box11138_3_gram34_right_eq : splitChild? row11138Orientation.signs box11138_3_gram34_run0 0 0 3 4 (79336624032878) true = box11138_3_gram34_right := by decide +kernel

private def box11138_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram34_left.bind (run row11138Orientation.signs 32 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a250a2a8725362906263427042a6328432743260328240324084a7a097427663a470a49274a96472a3a263a643a243a043a8728462634270429041403182403240))).map Grid.toRows)
private def box11138_3_gram35_run0 : Option (Grid 12) := box11138_3_gram35_run0Rows.map Grid.ofRows
private theorem box11138_3_gram35_run0_eq : (box11138_3_gram34_left.bind (run row11138Orientation.signs 32 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a250a2a8725362906263427042a6328432743260328240324084a7a097427663a470a49274a96472a3a263a643a243a043a8728462634270429041403182403240)) = box11138_3_gram35_run0 := by decide +kernel

private def box11138_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram35_run0.bind (run row11138Orientation.signs 29 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a2))).map Grid.toRows)
private def box11138_3_gram35_run32 : Option (Grid 12) := box11138_3_gram35_run32Rows.map Grid.ofRows
private theorem box11138_3_gram35_run32_eq : (box11138_3_gram35_run0.bind (run row11138Orientation.signs 29 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a2)) = box11138_3_gram35_run32 := by decide +kernel

private theorem box11138_3_gram35_run : box11138_3_gram34_left.bind (run row11138Orientation.signs 61 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a250a2a8725362906263427042a6328432743260328240324084a7a097427663a470a49274a96472a3a263a643a243a043a8728462634270429041403182403240) = box11138_3_gram35_run32 :=
  run_from_eq row11138Orientation.signs 32 29 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a250a2a8725362906263427042a6328432743260328240324084a7a097427663a470a49274a96472a3a263a643a243a043a8728462634270429041403182403240 box11138_3_gram35_run0_eq (box11138_3_gram35_run32_eq)

def box11138_3_gram35 : Tree 12 := .close 61 0x42a554838473a24353a2a372846285425342743254a085408240324084b998a7a09742769074a9649764726472a3827380738463a263a24354a250a2a8725362906263427042a6328432743260328240324084a7a097427663a470a49274a96472a3a263a643a243a043a8728462634270429041403182403240
private theorem box11138_3_gram35_checked : box11138_3_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box11138_3_gram35_run (by decide +kernel)

private def box11138_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram34_right.bind (run row11138Orientation.signs 32 0x2084826480438462824084b998a7a9648273b4828462a632423182403240213084b998a7b25482738073a863a263a2438462634270424231824032402130321084b998a77264a8632143846263424231403182403240))).map Grid.toRows)
private def box11138_3_gram36_run0 : Option (Grid 12) := box11138_3_gram36_run0Rows.map Grid.ofRows
private theorem box11138_3_gram36_run0_eq : (box11138_3_gram34_right.bind (run row11138Orientation.signs 32 0x2084826480438462824084b998a7a9648273b4828462a632423182403240213084b998a7b25482738073a863a263a2438462634270424231824032402130321084b998a77264a8632143846263424231403182403240)) = box11138_3_gram36_run0 := by decide +kernel

private def box11138_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram36_run0.bind (run row11138Orientation.signs 11 0x2084826480438462824084b998a7a9648273b4828462))).map Grid.toRows)
private def box11138_3_gram36_run32 : Option (Grid 12) := box11138_3_gram36_run32Rows.map Grid.ofRows
private theorem box11138_3_gram36_run32_eq : (box11138_3_gram36_run0.bind (run row11138Orientation.signs 11 0x2084826480438462824084b998a7a9648273b4828462)) = box11138_3_gram36_run32 := by decide +kernel

private theorem box11138_3_gram36_run : box11138_3_gram34_right.bind (run row11138Orientation.signs 43 0x2084826480438462824084b998a7a9648273b4828462a632423182403240213084b998a7b25482738073a863a263a2438462634270424231824032402130321084b998a77264a8632143846263424231403182403240) = box11138_3_gram36_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x2084826480438462824084b998a7a9648273b4828462a632423182403240213084b998a7b25482738073a863a263a2438462634270424231824032402130321084b998a77264a8632143846263424231403182403240 box11138_3_gram36_run0_eq (box11138_3_gram36_run32_eq)

def box11138_3_gram36 : Tree 12 := .close 43 0x2084826480438462824084b998a7a9648273b4828462a632423182403240213084b998a7b25482738073a863a263a2438462634270424231824032402130321084b998a77264a8632143846263424231403182403240
private theorem box11138_3_gram36_checked : box11138_3_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram36_run (by decide +kernel)

def box11138_3_gram34 : Tree 12 := .split 12 0x84a7a8728462824084a7a8728462a9648273a67497647264 3 4 (79336624032878) box11138_3_gram35 box11138_3_gram36
private theorem box11138_3_gram34_checked : box11138_3_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram34_run box11138_3_gram34_left_eq box11138_3_gram34_right_eq box11138_3_gram35_checked box11138_3_gram36_checked

private def box11138_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram33_right.bind (run row11138Orientation.signs 3 0x746272417240))).map Grid.toRows)
private def box11138_3_gram37_run0 : Option (Grid 12) := box11138_3_gram37_run0Rows.map Grid.ofRows
private theorem box11138_3_gram37_run0_eq : (box11138_3_gram33_right.bind (run row11138Orientation.signs 3 0x746272417240)) = box11138_3_gram37_run0 := by decide +kernel

private theorem box11138_3_gram37_run : box11138_3_gram33_right.bind (run row11138Orientation.signs 3 0x746272417240) = box11138_3_gram37_run0 :=
  box11138_3_gram37_run0_eq

def box11138_3_gram37 : Tree 12 := .close 3 0x746272417240
private theorem box11138_3_gram37_checked : box11138_3_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram37_run (by decide +kernel)

def box11138_3_gram33 : Tree 12 := .split 7 0xa04270422130427672a332404031 4 7 (-86865344566270) box11138_3_gram34 box11138_3_gram37
private theorem box11138_3_gram33_checked : box11138_3_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram33_run box11138_3_gram33_left_eq box11138_3_gram33_right_eq box11138_3_gram34_checked box11138_3_gram37_checked

def box11138_3_gram27 : Tree 12 := .split 0 0x0 3 4 (58500504407466) box11138_3_gram28 box11138_3_gram33
private theorem box11138_3_gram27_checked : box11138_3_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_3_gram27_run box11138_3_gram27_left_eq box11138_3_gram27_right_eq box11138_3_gram28_checked box11138_3_gram33_checked

def box11138_3_gram1 : Tree 12 := .split 1 0x3210 4 7 (-124132867808171) box11138_3_gram2 box11138_3_gram27
private theorem box11138_3_gram1_checked : box11138_3_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_3_gram1_run box11138_3_gram1_left_eq box11138_3_gram1_right_eq box11138_3_gram2_checked box11138_3_gram27_checked

private def box11138_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_3_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_3_gram38_run0 : Option (Grid 12) := box11138_3_gram38_run0Rows.map Grid.ofRows
private theorem box11138_3_gram38_run0_eq : (box11138_3_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_3_gram38_run0 := by decide +kernel

private theorem box11138_3_gram38_run : box11138_3_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_3_gram38_run0 :=
  box11138_3_gram38_run0_eq

def box11138_3_gram38 : Tree 12 := .close 1 0x3041
private theorem box11138_3_gram38_checked : box11138_3_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_3_gram38_run (by decide +kernel)

def box11138_3_gram0 : Tree 12 := .split 0 0x0 3 4 (100172743658291) box11138_3_gram1 box11138_3_gram38
private theorem box11138_3_gram0_checked : box11138_3_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_3_start = true :=
  Tree.checkToFrom_split_eq box11138_3_gram0_run box11138_3_gram0_left_eq box11138_3_gram0_right_eq box11138_3_gram1_checked box11138_3_gram38_checked

def box11138_3 : CoherenceTree 12 := .box box11138_3_gram0

theorem box11138_3_checked : box11138_3.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11138_3_gram0)
    box11138_3_start_eq box11138_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
