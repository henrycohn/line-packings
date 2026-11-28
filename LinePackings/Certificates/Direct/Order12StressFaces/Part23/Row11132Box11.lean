module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11132_11_start : Option (Grid 12) := box11132_11_startRows.map Grid.ofRows
private theorem box11132_11_start_eq : (some (angleStart row11132Pattern row11132Cuts (207851678114774, 208221114021707))) = box11132_11_start := by decide +kernel

private def box11132_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_start.bind (run row11132Orientation.signs 6 0x82a4b38474a2a34272613210))).map Grid.toRows)
private def box11132_11_gram0_run0 : Option (Grid 12) := box11132_11_gram0_run0Rows.map Grid.ofRows
private theorem box11132_11_gram0_run0_eq : (box11132_11_start.bind (run row11132Orientation.signs 6 0x82a4b38474a2a34272613210)) = box11132_11_gram0_run0 := by decide +kernel

private theorem box11132_11_gram0_run : box11132_11_start.bind (run row11132Orientation.signs 6 0x82a4b38474a2a34272613210) = box11132_11_gram0_run0 :=
  box11132_11_gram0_run0_eq

private def box11132_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram0_run0 0 0 4 7 (-128646254042440) false).map Grid.toRows)
private def box11132_11_gram0_left : Option (Grid 12) := box11132_11_gram0_leftRows.map Grid.ofRows
private theorem box11132_11_gram0_left_eq : splitChild? row11132Orientation.signs box11132_11_gram0_run0 0 0 4 7 (-128646254042440) false = box11132_11_gram0_left := by decide +kernel

private def box11132_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram0_run0 0 0 4 7 (-128646254042440) true).map Grid.toRows)
private def box11132_11_gram0_right : Option (Grid 12) := box11132_11_gram0_rightRows.map Grid.ofRows
private theorem box11132_11_gram0_right_eq : splitChild? row11132Orientation.signs box11132_11_gram0_run0 0 0 4 7 (-128646254042440) true = box11132_11_gram0_right := by decide +kernel

private def box11132_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram0_left.bind (run row11132Orientation.signs 1 0x4371))).map Grid.toRows)
private def box11132_11_gram1_run0 : Option (Grid 12) := box11132_11_gram1_run0Rows.map Grid.ofRows
private theorem box11132_11_gram1_run0_eq : (box11132_11_gram0_left.bind (run row11132Orientation.signs 1 0x4371)) = box11132_11_gram1_run0 := by decide +kernel

private theorem box11132_11_gram1_run : box11132_11_gram0_left.bind (run row11132Orientation.signs 1 0x4371) = box11132_11_gram1_run0 :=
  box11132_11_gram1_run0_eq

private def box11132_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram1_run0 0 0 3 4 (72248525152756) false).map Grid.toRows)
private def box11132_11_gram1_left : Option (Grid 12) := box11132_11_gram1_leftRows.map Grid.ofRows
private theorem box11132_11_gram1_left_eq : splitChild? row11132Orientation.signs box11132_11_gram1_run0 0 0 3 4 (72248525152756) false = box11132_11_gram1_left := by decide +kernel

private def box11132_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram1_run0 0 0 3 4 (72248525152756) true).map Grid.toRows)
private def box11132_11_gram1_right : Option (Grid 12) := box11132_11_gram1_rightRows.map Grid.ofRows
private theorem box11132_11_gram1_right_eq : splitChild? row11132Orientation.signs box11132_11_gram1_run0 0 0 3 4 (72248525152756) true = box11132_11_gram1_right := by decide +kernel

private theorem box11132_11_gram2_run : box11132_11_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_11_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_11_gram1_left

private def box11132_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram1_left 0 0 4 7 (-168433684032074) false).map Grid.toRows)
private def box11132_11_gram2_left : Option (Grid 12) := box11132_11_gram2_leftRows.map Grid.ofRows
private theorem box11132_11_gram2_left_eq : splitChild? row11132Orientation.signs box11132_11_gram1_left 0 0 4 7 (-168433684032074) false = box11132_11_gram2_left := by decide +kernel

private def box11132_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram1_left 0 0 4 7 (-168433684032074) true).map Grid.toRows)
private def box11132_11_gram2_right : Option (Grid 12) := box11132_11_gram2_rightRows.map Grid.ofRows
private theorem box11132_11_gram2_right_eq : splitChild? row11132Orientation.signs box11132_11_gram1_left 0 0 4 7 (-168433684032074) true = box11132_11_gram2_right := by decide +kernel

private def box11132_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram2_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_11_gram3_run0 : Option (Grid 12) := box11132_11_gram3_run0Rows.map Grid.ofRows
private theorem box11132_11_gram3_run0_eq : (box11132_11_gram2_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_11_gram3_run0 := by decide +kernel

private theorem box11132_11_gram3_run : box11132_11_gram2_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_11_gram3_run0 :=
  box11132_11_gram3_run0_eq

private def box11132_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram3_run0 0 0 4 7 (-182468184823389) false).map Grid.toRows)
private def box11132_11_gram3_left : Option (Grid 12) := box11132_11_gram3_leftRows.map Grid.ofRows
private theorem box11132_11_gram3_left_eq : splitChild? row11132Orientation.signs box11132_11_gram3_run0 0 0 4 7 (-182468184823389) false = box11132_11_gram3_left := by decide +kernel

private def box11132_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram3_run0 0 0 4 7 (-182468184823389) true).map Grid.toRows)
private def box11132_11_gram3_right : Option (Grid 12) := box11132_11_gram3_rightRows.map Grid.ofRows
private theorem box11132_11_gram3_right_eq : splitChild? row11132Orientation.signs box11132_11_gram3_run0 0 0 4 7 (-182468184823389) true = box11132_11_gram3_right := by decide +kernel

private def box11132_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram3_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_11_gram4_run0 : Option (Grid 12) := box11132_11_gram4_run0Rows.map Grid.ofRows
private theorem box11132_11_gram4_run0_eq : (box11132_11_gram3_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_11_gram4_run0 := by decide +kernel

private theorem box11132_11_gram4_run : box11132_11_gram3_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_11_gram4_run0 :=
  box11132_11_gram4_run0_eq

def box11132_11_gram4 : Tree 12 := .close 1 0x7041
private theorem box11132_11_gram4_checked : box11132_11_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram4_run (by decide +kernel)

private def box11132_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram3_right.bind (run row11132Orientation.signs 13 0x84b9b39898a7a964a6719371a16471646194a674937491749764))).map Grid.toRows)
private def box11132_11_gram5_run0 : Option (Grid 12) := box11132_11_gram5_run0Rows.map Grid.ofRows
private theorem box11132_11_gram5_run0_eq : (box11132_11_gram3_right.bind (run row11132Orientation.signs 13 0x84b9b39898a7a964a6719371a16471646194a674937491749764)) = box11132_11_gram5_run0 := by decide +kernel

private theorem box11132_11_gram5_run : box11132_11_gram3_right.bind (run row11132Orientation.signs 13 0x84b9b39898a7a964a6719371a16471646194a674937491749764) = box11132_11_gram5_run0 :=
  box11132_11_gram5_run0_eq

private def box11132_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram5_run0 0 0 3 4 (32735645612100) false).map Grid.toRows)
private def box11132_11_gram5_left : Option (Grid 12) := box11132_11_gram5_leftRows.map Grid.ofRows
private theorem box11132_11_gram5_left_eq : splitChild? row11132Orientation.signs box11132_11_gram5_run0 0 0 3 4 (32735645612100) false = box11132_11_gram5_left := by decide +kernel

private def box11132_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram5_run0 0 0 3 4 (32735645612100) true).map Grid.toRows)
private def box11132_11_gram5_right : Option (Grid 12) := box11132_11_gram5_rightRows.map Grid.ofRows
private theorem box11132_11_gram5_right_eq : splitChild? row11132Orientation.signs box11132_11_gram5_run0 0 0 3 4 (32735645612100) true = box11132_11_gram5_right := by decide +kernel

private def box11132_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram5_left.bind (run row11132Orientation.signs 9 0xb394b384b483b394b493b394b384b4939341))).map Grid.toRows)
private def box11132_11_gram6_run0 : Option (Grid 12) := box11132_11_gram6_run0Rows.map Grid.ofRows
private theorem box11132_11_gram6_run0_eq : (box11132_11_gram5_left.bind (run row11132Orientation.signs 9 0xb394b384b483b394b493b394b384b4939341)) = box11132_11_gram6_run0 := by decide +kernel

private theorem box11132_11_gram6_run : box11132_11_gram5_left.bind (run row11132Orientation.signs 9 0xb394b384b483b394b493b394b384b4939341) = box11132_11_gram6_run0 :=
  box11132_11_gram6_run0_eq

def box11132_11_gram6 : Tree 12 := .close 9 0xb394b384b483b394b493b394b384b4939341
private theorem box11132_11_gram6_checked : box11132_11_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram6_run (by decide +kernel)

private def box11132_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram5_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_11_gram7_run0 : Option (Grid 12) := box11132_11_gram7_run0Rows.map Grid.ofRows
private theorem box11132_11_gram7_run0_eq : (box11132_11_gram5_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_11_gram7_run0 := by decide +kernel

private theorem box11132_11_gram7_run : box11132_11_gram5_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_11_gram7_run0 :=
  box11132_11_gram7_run0_eq

def box11132_11_gram7 : Tree 12 := .close 1 0x7043
private theorem box11132_11_gram7_checked : box11132_11_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram7_run (by decide +kernel)

def box11132_11_gram5 : Tree 12 := .split 13 0x84b9b39898a7a964a6719371a16471646194a674937491749764 3 4 (32735645612100) box11132_11_gram6 box11132_11_gram7
private theorem box11132_11_gram5_checked : box11132_11_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram5_run box11132_11_gram5_left_eq box11132_11_gram5_right_eq box11132_11_gram6_checked box11132_11_gram7_checked

def box11132_11_gram3 : Tree 12 := .split 1 0x8743 4 7 (-182468184823389) box11132_11_gram4 box11132_11_gram5
private theorem box11132_11_gram3_checked : box11132_11_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram3_run box11132_11_gram3_left_eq box11132_11_gram3_right_eq box11132_11_gram4_checked box11132_11_gram5_checked

private theorem box11132_11_gram8_run : box11132_11_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_11_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_11_gram2_right

private def box11132_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram2_right 0 0 3 4 (48872247778927) false).map Grid.toRows)
private def box11132_11_gram8_left : Option (Grid 12) := box11132_11_gram8_leftRows.map Grid.ofRows
private theorem box11132_11_gram8_left_eq : splitChild? row11132Orientation.signs box11132_11_gram2_right 0 0 3 4 (48872247778927) false = box11132_11_gram8_left := by decide +kernel

private def box11132_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram2_right 0 0 3 4 (48872247778927) true).map Grid.toRows)
private def box11132_11_gram8_right : Option (Grid 12) := box11132_11_gram8_rightRows.map Grid.ofRows
private theorem box11132_11_gram8_right_eq : splitChild? row11132Orientation.signs box11132_11_gram2_right 0 0 3 4 (48872247778927) true = box11132_11_gram8_right := by decide +kernel

private def box11132_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram8_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_11_gram9_run0 : Option (Grid 12) := box11132_11_gram9_run0Rows.map Grid.ofRows
private theorem box11132_11_gram9_run0_eq : (box11132_11_gram8_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_11_gram9_run0 := by decide +kernel

private theorem box11132_11_gram9_run : box11132_11_gram8_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_11_gram9_run0 :=
  box11132_11_gram9_run0_eq

private def box11132_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram9_run0 0 0 4 7 (-148539969037257) false).map Grid.toRows)
private def box11132_11_gram9_left : Option (Grid 12) := box11132_11_gram9_leftRows.map Grid.ofRows
private theorem box11132_11_gram9_left_eq : splitChild? row11132Orientation.signs box11132_11_gram9_run0 0 0 4 7 (-148539969037257) false = box11132_11_gram9_left := by decide +kernel

private def box11132_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram9_run0 0 0 4 7 (-148539969037257) true).map Grid.toRows)
private def box11132_11_gram9_right : Option (Grid 12) := box11132_11_gram9_rightRows.map Grid.ofRows
private theorem box11132_11_gram9_right_eq : splitChild? row11132Orientation.signs box11132_11_gram9_run0 0 0 4 7 (-148539969037257) true = box11132_11_gram9_right := by decide +kernel

private def box11132_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram9_left.bind (run row11132Orientation.signs 1 0x9374))).map Grid.toRows)
private def box11132_11_gram10_run0 : Option (Grid 12) := box11132_11_gram10_run0Rows.map Grid.ofRows
private theorem box11132_11_gram10_run0_eq : (box11132_11_gram9_left.bind (run row11132Orientation.signs 1 0x9374)) = box11132_11_gram10_run0 := by decide +kernel

private theorem box11132_11_gram10_run : box11132_11_gram9_left.bind (run row11132Orientation.signs 1 0x9374) = box11132_11_gram10_run0 :=
  box11132_11_gram10_run0_eq

private def box11132_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram10_run0 0 0 3 4 (37184109092012) false).map Grid.toRows)
private def box11132_11_gram10_left : Option (Grid 12) := box11132_11_gram10_leftRows.map Grid.ofRows
private theorem box11132_11_gram10_left_eq : splitChild? row11132Orientation.signs box11132_11_gram10_run0 0 0 3 4 (37184109092012) false = box11132_11_gram10_left := by decide +kernel

private def box11132_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram10_run0 0 0 3 4 (37184109092012) true).map Grid.toRows)
private def box11132_11_gram10_right : Option (Grid 12) := box11132_11_gram10_rightRows.map Grid.ofRows
private theorem box11132_11_gram10_right_eq : splitChild? row11132Orientation.signs box11132_11_gram10_run0 0 0 3 4 (37184109092012) true = box11132_11_gram10_right := by decide +kernel

private def box11132_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram10_left.bind (run row11132Orientation.signs 2 0x87439341))).map Grid.toRows)
private def box11132_11_gram11_run0 : Option (Grid 12) := box11132_11_gram11_run0Rows.map Grid.ofRows
private theorem box11132_11_gram11_run0_eq : (box11132_11_gram10_left.bind (run row11132Orientation.signs 2 0x87439341)) = box11132_11_gram11_run0 := by decide +kernel

private theorem box11132_11_gram11_run : box11132_11_gram10_left.bind (run row11132Orientation.signs 2 0x87439341) = box11132_11_gram11_run0 :=
  box11132_11_gram11_run0_eq

private def box11132_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram11_run0 0 0 4 7 (-158486826534666) false).map Grid.toRows)
private def box11132_11_gram11_left : Option (Grid 12) := box11132_11_gram11_leftRows.map Grid.ofRows
private theorem box11132_11_gram11_left_eq : splitChild? row11132Orientation.signs box11132_11_gram11_run0 0 0 4 7 (-158486826534666) false = box11132_11_gram11_left := by decide +kernel

private def box11132_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram11_run0 0 0 4 7 (-158486826534666) true).map Grid.toRows)
private def box11132_11_gram11_right : Option (Grid 12) := box11132_11_gram11_rightRows.map Grid.ofRows
private theorem box11132_11_gram11_right_eq : splitChild? row11132Orientation.signs box11132_11_gram11_run0 0 0 4 7 (-158486826534666) true = box11132_11_gram11_right := by decide +kernel

private def box11132_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram11_left.bind (run row11132Orientation.signs 9 0x84b998a787a484b998a7a964a67497648743))).map Grid.toRows)
private def box11132_11_gram12_run0 : Option (Grid 12) := box11132_11_gram12_run0Rows.map Grid.ofRows
private theorem box11132_11_gram12_run0_eq : (box11132_11_gram11_left.bind (run row11132Orientation.signs 9 0x84b998a787a484b998a7a964a67497648743)) = box11132_11_gram12_run0 := by decide +kernel

private theorem box11132_11_gram12_run : box11132_11_gram11_left.bind (run row11132Orientation.signs 9 0x84b998a787a484b998a7a964a67497648743) = box11132_11_gram12_run0 :=
  box11132_11_gram12_run0_eq

def box11132_11_gram12 : Tree 12 := .close 9 0x84b998a787a484b998a7a964a67497648743
private theorem box11132_11_gram12_checked : box11132_11_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram12_run (by decide +kernel)

private def box11132_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram11_right.bind (run row11132Orientation.signs 16 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a6749764))).map Grid.toRows)
private def box11132_11_gram13_run0 : Option (Grid 12) := box11132_11_gram13_run0Rows.map Grid.ofRows
private theorem box11132_11_gram13_run0_eq : (box11132_11_gram11_right.bind (run row11132Orientation.signs 16 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a6749764)) = box11132_11_gram13_run0 := by decide +kernel

private theorem box11132_11_gram13_run : box11132_11_gram11_right.bind (run row11132Orientation.signs 16 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a6749764) = box11132_11_gram13_run0 :=
  box11132_11_gram13_run0_eq

def box11132_11_gram13 : Tree 12 := .close 16 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a6749764
private theorem box11132_11_gram13_checked : box11132_11_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram13_run (by decide +kernel)

def box11132_11_gram11 : Tree 12 := .split 2 0x87439341 4 7 (-158486826534666) box11132_11_gram12 box11132_11_gram13
private theorem box11132_11_gram11_checked : box11132_11_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram11_run box11132_11_gram11_left_eq box11132_11_gram11_right_eq box11132_11_gram12_checked box11132_11_gram13_checked

private def box11132_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram10_right.bind (run row11132Orientation.signs 4 0x3240874393414031))).map Grid.toRows)
private def box11132_11_gram14_run0 : Option (Grid 12) := box11132_11_gram14_run0Rows.map Grid.ofRows
private theorem box11132_11_gram14_run0_eq : (box11132_11_gram10_right.bind (run row11132Orientation.signs 4 0x3240874393414031)) = box11132_11_gram14_run0 := by decide +kernel

private theorem box11132_11_gram14_run : box11132_11_gram10_right.bind (run row11132Orientation.signs 4 0x3240874393414031) = box11132_11_gram14_run0 :=
  box11132_11_gram14_run0_eq

private def box11132_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram14_run0 0 0 4 7 (-158486826534666) false).map Grid.toRows)
private def box11132_11_gram14_left : Option (Grid 12) := box11132_11_gram14_leftRows.map Grid.ofRows
private theorem box11132_11_gram14_left_eq : splitChild? row11132Orientation.signs box11132_11_gram14_run0 0 0 4 7 (-158486826534666) false = box11132_11_gram14_left := by decide +kernel

private def box11132_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram14_run0 0 0 4 7 (-158486826534666) true).map Grid.toRows)
private def box11132_11_gram14_right : Option (Grid 12) := box11132_11_gram14_rightRows.map Grid.ofRows
private theorem box11132_11_gram14_right_eq : splitChild? row11132Orientation.signs box11132_11_gram14_run0 0 0 4 7 (-158486826534666) true = box11132_11_gram14_right := by decide +kernel

private def box11132_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram14_left.bind (run row11132Orientation.signs 24 0xb194b1848143b4824280824084b9b49898a782b5a964b243804384b985a9b498b39898a7a974a6749374917497648743))).map Grid.toRows)
private def box11132_11_gram15_run0 : Option (Grid 12) := box11132_11_gram15_run0Rows.map Grid.ofRows
private theorem box11132_11_gram15_run0_eq : (box11132_11_gram14_left.bind (run row11132Orientation.signs 24 0xb194b1848143b4824280824084b9b49898a782b5a964b243804384b985a9b498b39898a7a974a6749374917497648743)) = box11132_11_gram15_run0 := by decide +kernel

private theorem box11132_11_gram15_run : box11132_11_gram14_left.bind (run row11132Orientation.signs 24 0xb194b1848143b4824280824084b9b49898a782b5a964b243804384b985a9b498b39898a7a974a6749374917497648743) = box11132_11_gram15_run0 :=
  box11132_11_gram15_run0_eq

def box11132_11_gram15 : Tree 12 := .close 24 0xb194b1848143b4824280824084b9b49898a782b5a964b243804384b985a9b498b39898a7a974a6749374917497648743
private theorem box11132_11_gram15_checked : box11132_11_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram15_run (by decide +kernel)

private def box11132_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram14_right.bind (run row11132Orientation.signs 27 0xb18686a4b694b1848143b4824280824084b9b49898a782b5a9648643b243804384b985a9b498b39898a763a7a974a674a37493749764))).map Grid.toRows)
private def box11132_11_gram16_run0 : Option (Grid 12) := box11132_11_gram16_run0Rows.map Grid.ofRows
private theorem box11132_11_gram16_run0_eq : (box11132_11_gram14_right.bind (run row11132Orientation.signs 27 0xb18686a4b694b1848143b4824280824084b9b49898a782b5a9648643b243804384b985a9b498b39898a763a7a974a674a37493749764)) = box11132_11_gram16_run0 := by decide +kernel

private theorem box11132_11_gram16_run : box11132_11_gram14_right.bind (run row11132Orientation.signs 27 0xb18686a4b694b1848143b4824280824084b9b49898a782b5a9648643b243804384b985a9b498b39898a763a7a974a674a37493749764) = box11132_11_gram16_run0 :=
  box11132_11_gram16_run0_eq

def box11132_11_gram16 : Tree 12 := .close 27 0xb18686a4b694b1848143b4824280824084b9b49898a782b5a9648643b243804384b985a9b498b39898a763a7a974a674a37493749764
private theorem box11132_11_gram16_checked : box11132_11_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram16_run (by decide +kernel)

def box11132_11_gram14 : Tree 12 := .split 4 0x3240874393414031 4 7 (-158486826534666) box11132_11_gram15 box11132_11_gram16
private theorem box11132_11_gram14_checked : box11132_11_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram14_run box11132_11_gram14_left_eq box11132_11_gram14_right_eq box11132_11_gram15_checked box11132_11_gram16_checked

def box11132_11_gram10 : Tree 12 := .split 1 0x9374 3 4 (37184109092012) box11132_11_gram11 box11132_11_gram14
private theorem box11132_11_gram10_checked : box11132_11_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram10_run box11132_11_gram10_left_eq box11132_11_gram10_right_eq box11132_11_gram11_checked box11132_11_gram14_checked

private def box11132_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram9_right.bind (run row11132Orientation.signs 6 0x84b993b898a7a964a6749764))).map Grid.toRows)
private def box11132_11_gram17_run0 : Option (Grid 12) := box11132_11_gram17_run0Rows.map Grid.ofRows
private theorem box11132_11_gram17_run0_eq : (box11132_11_gram9_right.bind (run row11132Orientation.signs 6 0x84b993b898a7a964a6749764)) = box11132_11_gram17_run0 := by decide +kernel

private theorem box11132_11_gram17_run : box11132_11_gram9_right.bind (run row11132Orientation.signs 6 0x84b993b898a7a964a6749764) = box11132_11_gram17_run0 :=
  box11132_11_gram17_run0_eq

private def box11132_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram17_run0 0 0 3 4 (37184109092012) false).map Grid.toRows)
private def box11132_11_gram17_left : Option (Grid 12) := box11132_11_gram17_leftRows.map Grid.ofRows
private theorem box11132_11_gram17_left_eq : splitChild? row11132Orientation.signs box11132_11_gram17_run0 0 0 3 4 (37184109092012) false = box11132_11_gram17_left := by decide +kernel

private def box11132_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram17_run0 0 0 3 4 (37184109092012) true).map Grid.toRows)
private def box11132_11_gram17_right : Option (Grid 12) := box11132_11_gram17_rightRows.map Grid.ofRows
private theorem box11132_11_gram17_right_eq : splitChild? row11132Orientation.signs box11132_11_gram17_run0 0 0 3 4 (37184109092012) true = box11132_11_gram17_right := by decide +kernel

private def box11132_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram17_left.bind (run row11132Orientation.signs 22 0xb394b384b493b48384b9b39493749864b49384b9b39893a7a3879864874384b998a786a78743864393416341))).map Grid.toRows)
private def box11132_11_gram18_run0 : Option (Grid 12) := box11132_11_gram18_run0Rows.map Grid.ofRows
private theorem box11132_11_gram18_run0_eq : (box11132_11_gram17_left.bind (run row11132Orientation.signs 22 0xb394b384b493b48384b9b39493749864b49384b9b39893a7a3879864874384b998a786a78743864393416341)) = box11132_11_gram18_run0 := by decide +kernel

private theorem box11132_11_gram18_run : box11132_11_gram17_left.bind (run row11132Orientation.signs 22 0xb394b384b493b48384b9b39493749864b49384b9b39893a7a3879864874384b998a786a78743864393416341) = box11132_11_gram18_run0 :=
  box11132_11_gram18_run0_eq

def box11132_11_gram18 : Tree 12 := .close 22 0xb394b384b493b48384b9b39493749864b49384b9b39893a7a3879864874384b998a786a78743864393416341
private theorem box11132_11_gram18_checked : box11132_11_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram18_run (by decide +kernel)

private def box11132_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram17_right.bind (run row11132Orientation.signs 7 0x324084b998a79384936487434031))).map Grid.toRows)
private def box11132_11_gram19_run0 : Option (Grid 12) := box11132_11_gram19_run0Rows.map Grid.ofRows
private theorem box11132_11_gram19_run0_eq : (box11132_11_gram17_right.bind (run row11132Orientation.signs 7 0x324084b998a79384936487434031)) = box11132_11_gram19_run0 := by decide +kernel

private theorem box11132_11_gram19_run : box11132_11_gram17_right.bind (run row11132Orientation.signs 7 0x324084b998a79384936487434031) = box11132_11_gram19_run0 :=
  box11132_11_gram19_run0_eq

private def box11132_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram19_run0 0 0 4 7 (-138593111539849) false).map Grid.toRows)
private def box11132_11_gram19_left : Option (Grid 12) := box11132_11_gram19_leftRows.map Grid.ofRows
private theorem box11132_11_gram19_left_eq : splitChild? row11132Orientation.signs box11132_11_gram19_run0 0 0 4 7 (-138593111539849) false = box11132_11_gram19_left := by decide +kernel

private def box11132_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram19_run0 0 0 4 7 (-138593111539849) true).map Grid.toRows)
private def box11132_11_gram19_right : Option (Grid 12) := box11132_11_gram19_rightRows.map Grid.ofRows
private theorem box11132_11_gram19_right_eq : splitChild? row11132Orientation.signs box11132_11_gram19_run0 0 0 4 7 (-138593111539849) true = box11132_11_gram19_right := by decide +kernel

private def box11132_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram19_left.bind (run row11132Orientation.signs 22 0x43b9b39893a798a4b384a384b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743))).map Grid.toRows)
private def box11132_11_gram20_run0 : Option (Grid 12) := box11132_11_gram20_run0Rows.map Grid.ofRows
private theorem box11132_11_gram20_run0_eq : (box11132_11_gram19_left.bind (run row11132Orientation.signs 22 0x43b9b39893a798a4b384a384b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743)) = box11132_11_gram20_run0 := by decide +kernel

private theorem box11132_11_gram20_run : box11132_11_gram19_left.bind (run row11132Orientation.signs 22 0x43b9b39893a798a4b384a384b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743) = box11132_11_gram20_run0 :=
  box11132_11_gram20_run0_eq

def box11132_11_gram20 : Tree 12 := .close 22 0x43b9b39893a798a4b384a384b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743
private theorem box11132_11_gram20_checked : box11132_11_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram20_run (by decide +kernel)

private def box11132_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram19_right.bind (run row11132Orientation.signs 4 0x84b998a797648743))).map Grid.toRows)
private def box11132_11_gram21_run0 : Option (Grid 12) := box11132_11_gram21_run0Rows.map Grid.ofRows
private theorem box11132_11_gram21_run0_eq : (box11132_11_gram19_right.bind (run row11132Orientation.signs 4 0x84b998a797648743)) = box11132_11_gram21_run0 := by decide +kernel

private theorem box11132_11_gram21_run : box11132_11_gram19_right.bind (run row11132Orientation.signs 4 0x84b998a797648743) = box11132_11_gram21_run0 :=
  box11132_11_gram21_run0_eq

def box11132_11_gram21 : Tree 12 := .close 4 0x84b998a797648743
private theorem box11132_11_gram21_checked : box11132_11_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram21_run (by decide +kernel)

def box11132_11_gram19 : Tree 12 := .split 7 0x324084b998a79384936487434031 4 7 (-138593111539849) box11132_11_gram20 box11132_11_gram21
private theorem box11132_11_gram19_checked : box11132_11_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram19_run box11132_11_gram19_left_eq box11132_11_gram19_right_eq box11132_11_gram20_checked box11132_11_gram21_checked

def box11132_11_gram17 : Tree 12 := .split 6 0x84b993b898a7a964a6749764 3 4 (37184109092012) box11132_11_gram18 box11132_11_gram19
private theorem box11132_11_gram17_checked : box11132_11_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram17_run box11132_11_gram17_left_eq box11132_11_gram17_right_eq box11132_11_gram18_checked box11132_11_gram19_checked

def box11132_11_gram9 : Tree 12 := .split 1 0x8743 4 7 (-148539969037257) box11132_11_gram10 box11132_11_gram17
private theorem box11132_11_gram9_checked : box11132_11_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram9_run box11132_11_gram9_left_eq box11132_11_gram9_right_eq box11132_11_gram10_checked box11132_11_gram17_checked

private def box11132_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram8_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_11_gram22_run0 : Option (Grid 12) := box11132_11_gram22_run0Rows.map Grid.ofRows
private theorem box11132_11_gram22_run0_eq : (box11132_11_gram8_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_11_gram22_run0 := by decide +kernel

private theorem box11132_11_gram22_run : box11132_11_gram8_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_11_gram22_run0 :=
  box11132_11_gram22_run0_eq

private def box11132_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram22_run0 0 0 4 7 (-148539969037257) false).map Grid.toRows)
private def box11132_11_gram22_left : Option (Grid 12) := box11132_11_gram22_leftRows.map Grid.ofRows
private theorem box11132_11_gram22_left_eq : splitChild? row11132Orientation.signs box11132_11_gram22_run0 0 0 4 7 (-148539969037257) false = box11132_11_gram22_left := by decide +kernel

private def box11132_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram22_run0 0 0 4 7 (-148539969037257) true).map Grid.toRows)
private def box11132_11_gram22_right : Option (Grid 12) := box11132_11_gram22_rightRows.map Grid.ofRows
private theorem box11132_11_gram22_right_eq : splitChild? row11132Orientation.signs box11132_11_gram22_run0 0 0 4 7 (-148539969037257) true = box11132_11_gram22_right := by decide +kernel

private def box11132_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram22_left.bind (run row11132Orientation.signs 11 0xb49884b985a998a7a96463a7a674a374937497648743))).map Grid.toRows)
private def box11132_11_gram23_run0 : Option (Grid 12) := box11132_11_gram23_run0Rows.map Grid.ofRows
private theorem box11132_11_gram23_run0_eq : (box11132_11_gram22_left.bind (run row11132Orientation.signs 11 0xb49884b985a998a7a96463a7a674a374937497648743)) = box11132_11_gram23_run0 := by decide +kernel

private theorem box11132_11_gram23_run : box11132_11_gram22_left.bind (run row11132Orientation.signs 11 0xb49884b985a998a7a96463a7a674a374937497648743) = box11132_11_gram23_run0 :=
  box11132_11_gram23_run0_eq

private def box11132_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram23_run0 0 0 3 4 (60560386465841) false).map Grid.toRows)
private def box11132_11_gram23_left : Option (Grid 12) := box11132_11_gram23_leftRows.map Grid.ofRows
private theorem box11132_11_gram23_left_eq : splitChild? row11132Orientation.signs box11132_11_gram23_run0 0 0 3 4 (60560386465841) false = box11132_11_gram23_left := by decide +kernel

private def box11132_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram23_run0 0 0 3 4 (60560386465841) true).map Grid.toRows)
private def box11132_11_gram23_right : Option (Grid 12) := box11132_11_gram23_rightRows.map Grid.ofRows
private theorem box11132_11_gram23_right_eq : splitChild? row11132Orientation.signs box11132_11_gram23_run0 0 0 3 4 (60560386465841) true = box11132_11_gram23_right := by decide +kernel

private def box11132_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram23_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031))).map Grid.toRows)
private def box11132_11_gram24_run0 : Option (Grid 12) := box11132_11_gram24_run0Rows.map Grid.ofRows
private theorem box11132_11_gram24_run0_eq : (box11132_11_gram23_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031)) = box11132_11_gram24_run0 := by decide +kernel

private theorem box11132_11_gram24_run : box11132_11_gram23_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031) = box11132_11_gram24_run0 :=
  box11132_11_gram24_run0_eq

def box11132_11_gram24 : Tree 12 := .close 10 0x84b9b48282b5b24382403240b398936480434031
private theorem box11132_11_gram24_checked : box11132_11_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram24_run (by decide +kernel)

private def box11132_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram23_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_11_gram25_run0 : Option (Grid 12) := box11132_11_gram25_run0Rows.map Grid.ofRows
private theorem box11132_11_gram25_run0_eq : (box11132_11_gram23_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_11_gram25_run0 := by decide +kernel

private theorem box11132_11_gram25_run : box11132_11_gram23_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_11_gram25_run0 :=
  box11132_11_gram25_run0_eq

def box11132_11_gram25 : Tree 12 := .close 1 0x7043
private theorem box11132_11_gram25_checked : box11132_11_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram25_run (by decide +kernel)

def box11132_11_gram23 : Tree 12 := .split 11 0xb49884b985a998a7a96463a7a674a374937497648743 3 4 (60560386465841) box11132_11_gram24 box11132_11_gram25
private theorem box11132_11_gram23_checked : box11132_11_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram23_run box11132_11_gram23_left_eq box11132_11_gram23_right_eq box11132_11_gram24_checked box11132_11_gram25_checked

private def box11132_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram22_right.bind (run row11132Orientation.signs 13 0x63a7a36463a7a36493846384a96484b998a786a7a974a6749764))).map Grid.toRows)
private def box11132_11_gram26_run0 : Option (Grid 12) := box11132_11_gram26_run0Rows.map Grid.ofRows
private theorem box11132_11_gram26_run0_eq : (box11132_11_gram22_right.bind (run row11132Orientation.signs 13 0x63a7a36463a7a36493846384a96484b998a786a7a974a6749764)) = box11132_11_gram26_run0 := by decide +kernel

private theorem box11132_11_gram26_run : box11132_11_gram22_right.bind (run row11132Orientation.signs 13 0x63a7a36463a7a36493846384a96484b998a786a7a974a6749764) = box11132_11_gram26_run0 :=
  box11132_11_gram26_run0_eq

private def box11132_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram26_run0 0 0 3 4 (60560386465841) false).map Grid.toRows)
private def box11132_11_gram26_left : Option (Grid 12) := box11132_11_gram26_leftRows.map Grid.ofRows
private theorem box11132_11_gram26_left_eq : splitChild? row11132Orientation.signs box11132_11_gram26_run0 0 0 3 4 (60560386465841) false = box11132_11_gram26_left := by decide +kernel

private def box11132_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram26_run0 0 0 3 4 (60560386465841) true).map Grid.toRows)
private def box11132_11_gram26_right : Option (Grid 12) := box11132_11_gram26_rightRows.map Grid.ofRows
private theorem box11132_11_gram26_right_eq : splitChild? row11132Orientation.signs box11132_11_gram26_run0 0 0 3 4 (60560386465841) true = box11132_11_gram26_right := by decide +kernel

private def box11132_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram26_left.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031))).map Grid.toRows)
private def box11132_11_gram27_run0 : Option (Grid 12) := box11132_11_gram27_run0Rows.map Grid.ofRows
private theorem box11132_11_gram27_run0_eq : (box11132_11_gram26_left.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031)) = box11132_11_gram27_run0 := by decide +kernel

private theorem box11132_11_gram27_run : box11132_11_gram26_left.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031) = box11132_11_gram27_run0 :=
  box11132_11_gram27_run0_eq

private def box11132_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram27_run0 0 0 4 7 (-138593111539849) false).map Grid.toRows)
private def box11132_11_gram27_left : Option (Grid 12) := box11132_11_gram27_leftRows.map Grid.ofRows
private theorem box11132_11_gram27_left_eq : splitChild? row11132Orientation.signs box11132_11_gram27_run0 0 0 4 7 (-138593111539849) false = box11132_11_gram27_left := by decide +kernel

private def box11132_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram27_run0 0 0 4 7 (-138593111539849) true).map Grid.toRows)
private def box11132_11_gram27_right : Option (Grid 12) := box11132_11_gram27_rightRows.map Grid.ofRows
private theorem box11132_11_gram27_right_eq : splitChild? row11132Orientation.signs box11132_11_gram27_run0 0 0 4 7 (-138593111539849) true = box11132_11_gram27_right := by decide +kernel

private def box11132_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram27_left.bind (run row11132Orientation.signs 29 0xb394b384938498649364b48286424280824084b9b49898a763a782b5a964a364b243804384b985a9b498b39898a786a763a7a674a37497648743))).map Grid.toRows)
private def box11132_11_gram28_run0 : Option (Grid 12) := box11132_11_gram28_run0Rows.map Grid.ofRows
private theorem box11132_11_gram28_run0_eq : (box11132_11_gram27_left.bind (run row11132Orientation.signs 29 0xb394b384938498649364b48286424280824084b9b49898a763a782b5a964a364b243804384b985a9b498b39898a786a763a7a674a37497648743)) = box11132_11_gram28_run0 := by decide +kernel

private theorem box11132_11_gram28_run : box11132_11_gram27_left.bind (run row11132Orientation.signs 29 0xb394b384938498649364b48286424280824084b9b49898a763a782b5a964a364b243804384b985a9b498b39898a786a763a7a674a37497648743) = box11132_11_gram28_run0 :=
  box11132_11_gram28_run0_eq

def box11132_11_gram28 : Tree 12 := .close 29 0xb394b384938498649364b48286424280824084b9b49898a763a782b5a964a364b243804384b985a9b498b39898a786a763a7a674a37497648743
private theorem box11132_11_gram28_checked : box11132_11_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram28_run (by decide +kernel)

private def box11132_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram27_right.bind (run row11132Orientation.signs 22 0xb186b694b1848143b482824084b9b49898a782b5a9648643b243804384b985a9b498b39898a786a7a6749764))).map Grid.toRows)
private def box11132_11_gram29_run0 : Option (Grid 12) := box11132_11_gram29_run0Rows.map Grid.ofRows
private theorem box11132_11_gram29_run0_eq : (box11132_11_gram27_right.bind (run row11132Orientation.signs 22 0xb186b694b1848143b482824084b9b49898a782b5a9648643b243804384b985a9b498b39898a786a7a6749764)) = box11132_11_gram29_run0 := by decide +kernel

private theorem box11132_11_gram29_run : box11132_11_gram27_right.bind (run row11132Orientation.signs 22 0xb186b694b1848143b482824084b9b49898a782b5a9648643b243804384b985a9b498b39898a786a7a6749764) = box11132_11_gram29_run0 :=
  box11132_11_gram29_run0_eq

def box11132_11_gram29 : Tree 12 := .close 22 0xb186b694b1848143b482824084b9b49898a782b5a9648643b243804384b985a9b498b39898a786a7a6749764
private theorem box11132_11_gram29_checked : box11132_11_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram29_run (by decide +kernel)

def box11132_11_gram27 : Tree 12 := .split 6 0x324084b998a7936487434031 4 7 (-138593111539849) box11132_11_gram28 box11132_11_gram29
private theorem box11132_11_gram27_checked : box11132_11_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram27_run box11132_11_gram27_left_eq box11132_11_gram27_right_eq box11132_11_gram28_checked box11132_11_gram29_checked

private def box11132_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram26_right.bind (run row11132Orientation.signs 21 0x84b9b482824084b982b598648643b2438043324084b985a9b498b39898a763a7b384a364936487434031))).map Grid.toRows)
private def box11132_11_gram30_run0 : Option (Grid 12) := box11132_11_gram30_run0Rows.map Grid.ofRows
private theorem box11132_11_gram30_run0_eq : (box11132_11_gram26_right.bind (run row11132Orientation.signs 21 0x84b9b482824084b982b598648643b2438043324084b985a9b498b39898a763a7b384a364936487434031)) = box11132_11_gram30_run0 := by decide +kernel

private theorem box11132_11_gram30_run : box11132_11_gram26_right.bind (run row11132Orientation.signs 21 0x84b9b482824084b982b598648643b2438043324084b985a9b498b39898a763a7b384a364936487434031) = box11132_11_gram30_run0 :=
  box11132_11_gram30_run0_eq

def box11132_11_gram30 : Tree 12 := .close 21 0x84b9b482824084b982b598648643b2438043324084b985a9b498b39898a763a7b384a364936487434031
private theorem box11132_11_gram30_checked : box11132_11_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram30_run (by decide +kernel)

def box11132_11_gram26 : Tree 12 := .split 13 0x63a7a36463a7a36493846384a96484b998a786a7a974a6749764 3 4 (60560386465841) box11132_11_gram27 box11132_11_gram30
private theorem box11132_11_gram26_checked : box11132_11_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram26_run box11132_11_gram26_left_eq box11132_11_gram26_right_eq box11132_11_gram27_checked box11132_11_gram30_checked

def box11132_11_gram22 : Tree 12 := .split 1 0x8743 4 7 (-148539969037257) box11132_11_gram23 box11132_11_gram26
private theorem box11132_11_gram22_checked : box11132_11_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram22_run box11132_11_gram22_left_eq box11132_11_gram22_right_eq box11132_11_gram23_checked box11132_11_gram26_checked

def box11132_11_gram8 : Tree 12 := .split 0 0x0 3 4 (48872247778927) box11132_11_gram9 box11132_11_gram22
private theorem box11132_11_gram8_checked : box11132_11_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram8_run box11132_11_gram8_left_eq box11132_11_gram8_right_eq box11132_11_gram9_checked box11132_11_gram22_checked

def box11132_11_gram2 : Tree 12 := .split 0 0x0 4 7 (-168433684032074) box11132_11_gram3 box11132_11_gram8
private theorem box11132_11_gram2_checked : box11132_11_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram2_run box11132_11_gram2_left_eq box11132_11_gram2_right_eq box11132_11_gram3_checked box11132_11_gram8_checked

private def box11132_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram1_right.bind (run row11132Orientation.signs 32 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864b24384b985a9b498b398986484b9986484b9986484b993a7a964986484b998a786a7a6749374a964976432407430a67470434031743043a7a387874370434031))).map Grid.toRows)
private def box11132_11_gram31_run0 : Option (Grid 12) := box11132_11_gram31_run0Rows.map Grid.ofRows
private theorem box11132_11_gram31_run0_eq : (box11132_11_gram1_right.bind (run row11132Orientation.signs 32 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864b24384b985a9b498b398986484b9986484b9986484b993a7a964986484b998a786a7a6749374a964976432407430a67470434031743043a7a387874370434031)) = box11132_11_gram31_run0 := by decide +kernel

private def box11132_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram31_run0.bind (run row11132Orientation.signs 21 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864))).map Grid.toRows)
private def box11132_11_gram31_run32 : Option (Grid 12) := box11132_11_gram31_run32Rows.map Grid.ofRows
private theorem box11132_11_gram31_run32_eq : (box11132_11_gram31_run0.bind (run row11132Orientation.signs 21 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864)) = box11132_11_gram31_run32 := by decide +kernel

private theorem box11132_11_gram31_run : box11132_11_gram1_right.bind (run row11132Orientation.signs 53 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864b24384b985a9b498b398986484b9986484b9986484b993a7a964986484b998a786a7a6749374a964976432407430a67470434031743043a7a387874370434031) = box11132_11_gram31_run32 :=
  run_from_eq row11132Orientation.signs 32 21 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864b24384b985a9b498b398986484b9986484b9986484b993a7a964986484b998a786a7a6749374a964976432407430a67470434031743043a7a387874370434031 box11132_11_gram31_run0_eq (box11132_11_gram31_run32_eq)

def box11132_11_gram31 : Tree 12 := .close 53 0xb18686a4b694b194b184918461848143b482824084b9b49882b5b2849864824084b985a9b49882b59864b24384b985a9b498b398986484b9986484b9986484b993a7a964986484b998a786a7a6749374a964976432407430a67470434031743043a7a387874370434031
private theorem box11132_11_gram31_checked : box11132_11_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram31_run (by decide +kernel)

def box11132_11_gram1 : Tree 12 := .split 1 0x4371 3 4 (72248525152756) box11132_11_gram2 box11132_11_gram31
private theorem box11132_11_gram1_checked : box11132_11_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram1_run box11132_11_gram1_left_eq box11132_11_gram1_right_eq box11132_11_gram2_checked box11132_11_gram31_checked

private def box11132_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram0_right.bind (run row11132Orientation.signs 3 0x547672a4a674))).map Grid.toRows)
private def box11132_11_gram32_run0 : Option (Grid 12) := box11132_11_gram32_run0Rows.map Grid.ofRows
private theorem box11132_11_gram32_run0_eq : (box11132_11_gram0_right.bind (run row11132Orientation.signs 3 0x547672a4a674)) = box11132_11_gram32_run0 := by decide +kernel

private theorem box11132_11_gram32_run : box11132_11_gram0_right.bind (run row11132Orientation.signs 3 0x547672a4a674) = box11132_11_gram32_run0 :=
  box11132_11_gram32_run0_eq

private def box11132_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram32_run0 0 0 3 4 (80700610483437) false).map Grid.toRows)
private def box11132_11_gram32_left : Option (Grid 12) := box11132_11_gram32_leftRows.map Grid.ofRows
private theorem box11132_11_gram32_left_eq : splitChild? row11132Orientation.signs box11132_11_gram32_run0 0 0 3 4 (80700610483437) false = box11132_11_gram32_left := by decide +kernel

private def box11132_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram32_run0 0 0 3 4 (80700610483437) true).map Grid.toRows)
private def box11132_11_gram32_right : Option (Grid 12) := box11132_11_gram32_rightRows.map Grid.ofRows
private theorem box11132_11_gram32_right_eq : splitChild? row11132Orientation.signs box11132_11_gram32_run0 0 0 3 4 (80700610483437) true = box11132_11_gram32_right := by decide +kernel

private theorem box11132_11_gram33_run : box11132_11_gram32_left.bind (run row11132Orientation.signs 0 0x0) = box11132_11_gram32_left :=
  run_from_zero row11132Orientation.signs 0 box11132_11_gram32_left

private def box11132_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram32_left 0 0 4 7 (-88858824052807) false).map Grid.toRows)
private def box11132_11_gram33_left : Option (Grid 12) := box11132_11_gram33_leftRows.map Grid.ofRows
private theorem box11132_11_gram33_left_eq : splitChild? row11132Orientation.signs box11132_11_gram32_left 0 0 4 7 (-88858824052807) false = box11132_11_gram33_left := by decide +kernel

private def box11132_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram32_left 0 0 4 7 (-88858824052807) true).map Grid.toRows)
private def box11132_11_gram33_right : Option (Grid 12) := box11132_11_gram33_rightRows.map Grid.ofRows
private theorem box11132_11_gram33_right_eq : splitChild? row11132Orientation.signs box11132_11_gram32_left 0 0 4 7 (-88858824052807) true = box11132_11_gram33_right := by decide +kernel

private theorem box11132_11_gram34_run : box11132_11_gram33_left.bind (run row11132Orientation.signs 0 0x0) = box11132_11_gram33_left :=
  run_from_zero row11132Orientation.signs 0 box11132_11_gram33_left

private def box11132_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram33_left 0 0 3 4 (53098290444267) false).map Grid.toRows)
private def box11132_11_gram34_left : Option (Grid 12) := box11132_11_gram34_leftRows.map Grid.ofRows
private theorem box11132_11_gram34_left_eq : splitChild? row11132Orientation.signs box11132_11_gram33_left 0 0 3 4 (53098290444267) false = box11132_11_gram34_left := by decide +kernel

private def box11132_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram33_left 0 0 3 4 (53098290444267) true).map Grid.toRows)
private def box11132_11_gram34_right : Option (Grid 12) := box11132_11_gram34_rightRows.map Grid.ofRows
private theorem box11132_11_gram34_right_eq : splitChild? row11132Orientation.signs box11132_11_gram33_left 0 0 3 4 (53098290444267) true = box11132_11_gram34_right := by decide +kernel

private theorem box11132_11_gram35_run : box11132_11_gram34_left.bind (run row11132Orientation.signs 0 0x0) = box11132_11_gram34_left :=
  run_from_zero row11132Orientation.signs 0 box11132_11_gram34_left

private def box11132_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram34_left 0 0 4 7 (-108752539047624) false).map Grid.toRows)
private def box11132_11_gram35_left : Option (Grid 12) := box11132_11_gram35_leftRows.map Grid.ofRows
private theorem box11132_11_gram35_left_eq : splitChild? row11132Orientation.signs box11132_11_gram34_left 0 0 4 7 (-108752539047624) false = box11132_11_gram35_left := by decide +kernel

private def box11132_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram34_left 0 0 4 7 (-108752539047624) true).map Grid.toRows)
private def box11132_11_gram35_right : Option (Grid 12) := box11132_11_gram35_rightRows.map Grid.ofRows
private theorem box11132_11_gram35_right_eq : splitChild? row11132Orientation.signs box11132_11_gram34_left 0 0 4 7 (-108752539047624) true = box11132_11_gram35_right := by decide +kernel

private def box11132_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram35_left.bind (run row11132Orientation.signs 3 0xa964a6749764))).map Grid.toRows)
private def box11132_11_gram36_run0 : Option (Grid 12) := box11132_11_gram36_run0Rows.map Grid.ofRows
private theorem box11132_11_gram36_run0_eq : (box11132_11_gram35_left.bind (run row11132Orientation.signs 3 0xa964a6749764)) = box11132_11_gram36_run0 := by decide +kernel

private theorem box11132_11_gram36_run : box11132_11_gram35_left.bind (run row11132Orientation.signs 3 0xa964a6749764) = box11132_11_gram36_run0 :=
  box11132_11_gram36_run0_eq

private def box11132_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram36_run0 0 0 3 4 (39297130424682) false).map Grid.toRows)
private def box11132_11_gram36_left : Option (Grid 12) := box11132_11_gram36_leftRows.map Grid.ofRows
private theorem box11132_11_gram36_left_eq : splitChild? row11132Orientation.signs box11132_11_gram36_run0 0 0 3 4 (39297130424682) false = box11132_11_gram36_left := by decide +kernel

private def box11132_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram36_run0 0 0 3 4 (39297130424682) true).map Grid.toRows)
private def box11132_11_gram36_right : Option (Grid 12) := box11132_11_gram36_rightRows.map Grid.ofRows
private theorem box11132_11_gram36_right_eq : splitChild? row11132Orientation.signs box11132_11_gram36_run0 0 0 3 4 (39297130424682) true = box11132_11_gram36_right := by decide +kernel

private def box11132_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram36_left.bind (run row11132Orientation.signs 7 0x43766374746363a7a38787436341))).map Grid.toRows)
private def box11132_11_gram37_run0 : Option (Grid 12) := box11132_11_gram37_run0Rows.map Grid.ofRows
private theorem box11132_11_gram37_run0_eq : (box11132_11_gram36_left.bind (run row11132Orientation.signs 7 0x43766374746363a7a38787436341)) = box11132_11_gram37_run0 := by decide +kernel

private theorem box11132_11_gram37_run : box11132_11_gram36_left.bind (run row11132Orientation.signs 7 0x43766374746363a7a38787436341) = box11132_11_gram37_run0 :=
  box11132_11_gram37_run0_eq

def box11132_11_gram37 : Tree 12 := .close 7 0x43766374746363a7a38787436341
private theorem box11132_11_gram37_checked : box11132_11_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram37_run (by decide +kernel)

private def box11132_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram36_right.bind (run row11132Orientation.signs 27 0xa743a3823261213032a863a782b58574a374b2548743824354a2a342324084b998a75487a276427687437243324084b998a787434031))).map Grid.toRows)
private def box11132_11_gram38_run0 : Option (Grid 12) := box11132_11_gram38_run0Rows.map Grid.ofRows
private theorem box11132_11_gram38_run0_eq : (box11132_11_gram36_right.bind (run row11132Orientation.signs 27 0xa743a3823261213032a863a782b58574a374b2548743824354a2a342324084b998a75487a276427687437243324084b998a787434031)) = box11132_11_gram38_run0 := by decide +kernel

private theorem box11132_11_gram38_run : box11132_11_gram36_right.bind (run row11132Orientation.signs 27 0xa743a3823261213032a863a782b58574a374b2548743824354a2a342324084b998a75487a276427687437243324084b998a787434031) = box11132_11_gram38_run0 :=
  box11132_11_gram38_run0_eq

def box11132_11_gram38 : Tree 12 := .close 27 0xa743a3823261213032a863a782b58574a374b2548743824354a2a342324084b998a75487a276427687437243324084b998a787434031
private theorem box11132_11_gram38_checked : box11132_11_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram38_run (by decide +kernel)

def box11132_11_gram36 : Tree 12 := .split 3 0xa964a6749764 3 4 (39297130424682) box11132_11_gram37 box11132_11_gram38
private theorem box11132_11_gram36_checked : box11132_11_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram36_run box11132_11_gram36_left_eq box11132_11_gram36_right_eq box11132_11_gram37_checked box11132_11_gram38_checked

private def box11132_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram35_right.bind (run row11132Orientation.signs 8 0x943193a7a38793849174976487548743))).map Grid.toRows)
private def box11132_11_gram39_run0 : Option (Grid 12) := box11132_11_gram39_run0Rows.map Grid.ofRows
private theorem box11132_11_gram39_run0_eq : (box11132_11_gram35_right.bind (run row11132Orientation.signs 8 0x943193a7a38793849174976487548743)) = box11132_11_gram39_run0 := by decide +kernel

private theorem box11132_11_gram39_run : box11132_11_gram35_right.bind (run row11132Orientation.signs 8 0x943193a7a38793849174976487548743) = box11132_11_gram39_run0 :=
  box11132_11_gram39_run0_eq

def box11132_11_gram39 : Tree 12 := .close 8 0x943193a7a38793849174976487548743
private theorem box11132_11_gram39_checked : box11132_11_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram39_run (by decide +kernel)

def box11132_11_gram35 : Tree 12 := .split 0 0x0 4 7 (-108752539047624) box11132_11_gram36 box11132_11_gram39
private theorem box11132_11_gram35_checked : box11132_11_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram35_run box11132_11_gram35_left_eq box11132_11_gram35_right_eq box11132_11_gram36_checked box11132_11_gram39_checked

private def box11132_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram34_right.bind (run row11132Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11132_11_gram40_run0 : Option (Grid 12) := box11132_11_gram40_run0Rows.map Grid.ofRows
private theorem box11132_11_gram40_run0_eq : (box11132_11_gram34_right.bind (run row11132Orientation.signs 2 0x32404031)) = box11132_11_gram40_run0 := by decide +kernel

private theorem box11132_11_gram40_run : box11132_11_gram34_right.bind (run row11132Orientation.signs 2 0x32404031) = box11132_11_gram40_run0 :=
  box11132_11_gram40_run0_eq

private def box11132_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram40_run0 0 0 4 7 (-108752539047624) false).map Grid.toRows)
private def box11132_11_gram40_left : Option (Grid 12) := box11132_11_gram40_leftRows.map Grid.ofRows
private theorem box11132_11_gram40_left_eq : splitChild? row11132Orientation.signs box11132_11_gram40_run0 0 0 4 7 (-108752539047624) false = box11132_11_gram40_left := by decide +kernel

private def box11132_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram40_run0 0 0 4 7 (-108752539047624) true).map Grid.toRows)
private def box11132_11_gram40_right : Option (Grid 12) := box11132_11_gram40_rightRows.map Grid.ofRows
private theorem box11132_11_gram40_right_eq : splitChild? row11132Orientation.signs box11132_11_gram40_run0 0 0 4 7 (-108752539047624) true = box11132_11_gram40_right := by decide +kernel

private def box11132_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram40_left.bind (run row11132Orientation.signs 9 0x938484b998a78574a96454a7a67497648743))).map Grid.toRows)
private def box11132_11_gram41_run0 : Option (Grid 12) := box11132_11_gram41_run0Rows.map Grid.ofRows
private theorem box11132_11_gram41_run0_eq : (box11132_11_gram40_left.bind (run row11132Orientation.signs 9 0x938484b998a78574a96454a7a67497648743)) = box11132_11_gram41_run0 := by decide +kernel

private theorem box11132_11_gram41_run : box11132_11_gram40_left.bind (run row11132Orientation.signs 9 0x938484b998a78574a96454a7a67497648743) = box11132_11_gram41_run0 :=
  box11132_11_gram41_run0_eq

private def box11132_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram41_run0 0 0 3 4 (66899450463852) false).map Grid.toRows)
private def box11132_11_gram41_left : Option (Grid 12) := box11132_11_gram41_leftRows.map Grid.ofRows
private theorem box11132_11_gram41_left_eq : splitChild? row11132Orientation.signs box11132_11_gram41_run0 0 0 3 4 (66899450463852) false = box11132_11_gram41_left := by decide +kernel

private def box11132_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram41_run0 0 0 3 4 (66899450463852) true).map Grid.toRows)
private def box11132_11_gram41_right : Option (Grid 12) := box11132_11_gram41_rightRows.map Grid.ofRows
private theorem box11132_11_gram41_right_eq : splitChild? row11132Orientation.signs box11132_11_gram41_run0 0 0 3 4 (66899450463852) true = box11132_11_gram41_right := by decide +kernel

private def box11132_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram41_left.bind (run row11132Orientation.signs 30 0x81b991b8b186b694b19491848143b4824280824084b9b49898a786a782b58574b1838743b24381438043324084b9b498b39898a79364874386434031))).map Grid.toRows)
private def box11132_11_gram42_run0 : Option (Grid 12) := box11132_11_gram42_run0Rows.map Grid.ofRows
private theorem box11132_11_gram42_run0_eq : (box11132_11_gram41_left.bind (run row11132Orientation.signs 30 0x81b991b8b186b694b19491848143b4824280824084b9b49898a786a782b58574b1838743b24381438043324084b9b498b39898a79364874386434031)) = box11132_11_gram42_run0 := by decide +kernel

private theorem box11132_11_gram42_run : box11132_11_gram41_left.bind (run row11132Orientation.signs 30 0x81b991b8b186b694b19491848143b4824280824084b9b49898a786a782b58574b1838743b24381438043324084b9b498b39898a79364874386434031) = box11132_11_gram42_run0 :=
  box11132_11_gram42_run0_eq

def box11132_11_gram42 : Tree 12 := .close 30 0x81b991b8b186b694b19491848143b4824280824084b9b49898a786a782b58574b1838743b24381438043324084b9b498b39898a79364874386434031
private theorem box11132_11_gram42_checked : box11132_11_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram42_run (by decide +kernel)

private def box11132_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram41_right.bind (run row11132Orientation.signs 20 0x84b9b48282b5b2433240b498b3989840824090747083804384b998a7b38470849364874390414031))).map Grid.toRows)
private def box11132_11_gram43_run0 : Option (Grid 12) := box11132_11_gram43_run0Rows.map Grid.ofRows
private theorem box11132_11_gram43_run0_eq : (box11132_11_gram41_right.bind (run row11132Orientation.signs 20 0x84b9b48282b5b2433240b498b3989840824090747083804384b998a7b38470849364874390414031)) = box11132_11_gram43_run0 := by decide +kernel

private theorem box11132_11_gram43_run : box11132_11_gram41_right.bind (run row11132Orientation.signs 20 0x84b9b48282b5b2433240b498b3989840824090747083804384b998a7b38470849364874390414031) = box11132_11_gram43_run0 :=
  box11132_11_gram43_run0_eq

def box11132_11_gram43 : Tree 12 := .close 20 0x84b9b48282b5b2433240b498b3989840824090747083804384b998a7b38470849364874390414031
private theorem box11132_11_gram43_checked : box11132_11_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram43_run (by decide +kernel)

def box11132_11_gram41 : Tree 12 := .split 9 0x938484b998a78574a96454a7a67497648743 3 4 (66899450463852) box11132_11_gram42 box11132_11_gram43
private theorem box11132_11_gram41_checked : box11132_11_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram41_run box11132_11_gram41_left_eq box11132_11_gram41_right_eq box11132_11_gram42_checked box11132_11_gram43_checked

private def box11132_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram40_right.bind (run row11132Orientation.signs 32 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073874350a2a041904184a08740a340a397a097a276427672a48574a1749074a9644073704370429341904154a7a1975476938491849874a6749174976487437243))).map Grid.toRows)
private def box11132_11_gram44_run0 : Option (Grid 12) := box11132_11_gram44_run0Rows.map Grid.ofRows
private theorem box11132_11_gram44_run0_eq : (box11132_11_gram40_right.bind (run row11132Orientation.signs 32 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073874350a2a041904184a08740a340a397a097a276427672a48574a1749074a9644073704370429341904154a7a1975476938491849874a6749174976487437243)) = box11132_11_gram44_run0 := by decide +kernel

private def box11132_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram44_run0.bind (run row11132Orientation.signs 32 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073))).map Grid.toRows)
private def box11132_11_gram44_run32 : Option (Grid 12) := box11132_11_gram44_run32Rows.map Grid.ofRows
private theorem box11132_11_gram44_run32_eq : (box11132_11_gram44_run0.bind (run row11132Orientation.signs 32 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073)) = box11132_11_gram44_run32 := by decide +kernel

private def box11132_11_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram44_run32.bind (run row11132Orientation.signs 7 0xba21ba80a280a18021808240b197))).map Grid.toRows)
private def box11132_11_gram44_run64 : Option (Grid 12) := box11132_11_gram44_run64Rows.map Grid.ofRows
private theorem box11132_11_gram44_run64_eq : (box11132_11_gram44_run32.bind (run row11132Orientation.signs 7 0xba21ba80a280a18021808240b197)) = box11132_11_gram44_run64 := by decide +kernel

private theorem box11132_11_gram44_run : box11132_11_gram40_right.bind (run row11132Orientation.signs 71 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073874350a2a041904184a08740a340a397a097a276427672a48574a1749074a9644073704370429341904154a7a1975476938491849874a6749174976487437243) = box11132_11_gram44_run64 :=
  run_from_eq row11132Orientation.signs 32 39 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073874350a2a041904184a08740a340a397a097a276427672a48574a1749074a9644073704370429341904154a7a1975476938491849874a6749174976487437243 box11132_11_gram44_run0_eq (run_from_eq row11132Orientation.signs 32 7 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073 box11132_11_gram44_run32_eq (box11132_11_gram44_run64_eq))

def box11132_11_gram44 : Tree 12 := .close 71 0xba21ba80a280a18021808240b197a097217682b5ba85b07561a4b1845084b193b78380738743b2437243814354a2b352b052854053403240a14084b953a850a8b498b39898a793a7b25487a38073874350a2a041904184a08740a340a397a097a276427672a48574a1749074a9644073704370429341904154a7a1975476938491849874a6749174976487437243
private theorem box11132_11_gram44_checked : box11132_11_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram44_run (by decide +kernel)

def box11132_11_gram40 : Tree 12 := .split 2 0x32404031 4 7 (-108752539047624) box11132_11_gram41 box11132_11_gram44
private theorem box11132_11_gram40_checked : box11132_11_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram40_run box11132_11_gram40_left_eq box11132_11_gram40_right_eq box11132_11_gram41_checked box11132_11_gram44_checked

def box11132_11_gram34 : Tree 12 := .split 0 0x0 3 4 (53098290444267) box11132_11_gram35 box11132_11_gram40
private theorem box11132_11_gram34_checked : box11132_11_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram34_run box11132_11_gram34_left_eq box11132_11_gram34_right_eq box11132_11_gram35_checked box11132_11_gram40_checked

private def box11132_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram33_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_11_gram45_run0 : Option (Grid 12) := box11132_11_gram45_run0Rows.map Grid.ofRows
private theorem box11132_11_gram45_run0_eq : (box11132_11_gram33_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_11_gram45_run0 := by decide +kernel

private theorem box11132_11_gram45_run : box11132_11_gram33_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_11_gram45_run0 :=
  box11132_11_gram45_run0_eq

def box11132_11_gram45 : Tree 12 := .close 2 0xa065a674
private theorem box11132_11_gram45_checked : box11132_11_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram45_run (by decide +kernel)

def box11132_11_gram33 : Tree 12 := .split 0 0x0 4 7 (-88858824052807) box11132_11_gram34 box11132_11_gram45
private theorem box11132_11_gram33_checked : box11132_11_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram33_run box11132_11_gram33_left_eq box11132_11_gram33_right_eq box11132_11_gram34_checked box11132_11_gram45_checked

private def box11132_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram32_right.bind (run row11132Orientation.signs 18 0x70848143804343104031431040314310403143104031431086a7b18487a3a34284314031))).map Grid.toRows)
private def box11132_11_gram46_run0 : Option (Grid 12) := box11132_11_gram46_run0Rows.map Grid.ofRows
private theorem box11132_11_gram46_run0_eq : (box11132_11_gram32_right.bind (run row11132Orientation.signs 18 0x70848143804343104031431040314310403143104031431086a7b18487a3a34284314031)) = box11132_11_gram46_run0 := by decide +kernel

private theorem box11132_11_gram46_run : box11132_11_gram32_right.bind (run row11132Orientation.signs 18 0x70848143804343104031431040314310403143104031431086a7b18487a3a34284314031) = box11132_11_gram46_run0 :=
  box11132_11_gram46_run0_eq

private def box11132_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram46_run0 0 0 4 7 (-88858824052807) false).map Grid.toRows)
private def box11132_11_gram46_left : Option (Grid 12) := box11132_11_gram46_leftRows.map Grid.ofRows
private theorem box11132_11_gram46_left_eq : splitChild? row11132Orientation.signs box11132_11_gram46_run0 0 0 4 7 (-88858824052807) false = box11132_11_gram46_left := by decide +kernel

private def box11132_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram46_run0 0 0 4 7 (-88858824052807) true).map Grid.toRows)
private def box11132_11_gram46_right : Option (Grid 12) := box11132_11_gram46_rightRows.map Grid.ofRows
private theorem box11132_11_gram46_right_eq : splitChild? row11132Orientation.signs box11132_11_gram46_run0 0 0 4 7 (-88858824052807) true = box11132_11_gram46_right := by decide +kernel

private def box11132_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram46_left.bind (run row11132Orientation.signs 8 0x90648240324070846084936487438643))).map Grid.toRows)
private def box11132_11_gram47_run0 : Option (Grid 12) := box11132_11_gram47_run0Rows.map Grid.ofRows
private theorem box11132_11_gram47_run0_eq : (box11132_11_gram46_left.bind (run row11132Orientation.signs 8 0x90648240324070846084936487438643)) = box11132_11_gram47_run0 := by decide +kernel

private theorem box11132_11_gram47_run : box11132_11_gram46_left.bind (run row11132Orientation.signs 8 0x90648240324070846084936487438643) = box11132_11_gram47_run0 :=
  box11132_11_gram47_run0_eq

private def box11132_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram47_run0 0 0 4 7 (-108752539047624) false).map Grid.toRows)
private def box11132_11_gram47_left : Option (Grid 12) := box11132_11_gram47_leftRows.map Grid.ofRows
private theorem box11132_11_gram47_left_eq : splitChild? row11132Orientation.signs box11132_11_gram47_run0 0 0 4 7 (-108752539047624) false = box11132_11_gram47_left := by decide +kernel

private def box11132_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram47_run0 0 0 4 7 (-108752539047624) true).map Grid.toRows)
private def box11132_11_gram47_right : Option (Grid 12) := box11132_11_gram47_rightRows.map Grid.ofRows
private theorem box11132_11_gram47_right_eq : splitChild? row11132Orientation.signs box11132_11_gram47_run0 0 0 4 7 (-108752539047624) true = box11132_11_gram47_right := by decide +kernel

private def box11132_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram47_left.bind (run row11132Orientation.signs 30 0xb694b684b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743))).map Grid.toRows)
private def box11132_11_gram48_run0 : Option (Grid 12) := box11132_11_gram48_run0Rows.map Grid.ofRows
private theorem box11132_11_gram48_run0_eq : (box11132_11_gram47_left.bind (run row11132Orientation.signs 30 0xb694b684b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743)) = box11132_11_gram48_run0 := by decide +kernel

private theorem box11132_11_gram48_run : box11132_11_gram47_left.bind (run row11132Orientation.signs 30 0xb694b684b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743) = box11132_11_gram48_run0 :=
  box11132_11_gram48_run0_eq

def box11132_11_gram48 : Tree 12 := .close 30 0xb694b684b482b681824084b9b49882b5b284b1849864b2438143824084b9b498b39882a59384986484b998a7a2968574a96486a754a7a67497648743
private theorem box11132_11_gram48_checked : box11132_11_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram48_run (by decide +kernel)

private def box11132_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram47_right.bind (run row11132Orientation.signs 26 0x60849062867182b5857454a261a493849274a174a964a2647264b254984065a754a7a1974276a674917490749764708387407240))).map Grid.toRows)
private def box11132_11_gram49_run0 : Option (Grid 12) := box11132_11_gram49_run0Rows.map Grid.ofRows
private theorem box11132_11_gram49_run0_eq : (box11132_11_gram47_right.bind (run row11132Orientation.signs 26 0x60849062867182b5857454a261a493849274a174a964a2647264b254984065a754a7a1974276a674917490749764708387407240)) = box11132_11_gram49_run0 := by decide +kernel

private theorem box11132_11_gram49_run : box11132_11_gram47_right.bind (run row11132Orientation.signs 26 0x60849062867182b5857454a261a493849274a174a964a2647264b254984065a754a7a1974276a674917490749764708387407240) = box11132_11_gram49_run0 :=
  box11132_11_gram49_run0_eq

private def box11132_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram49_run0 0 0 3 4 (97110715554012) false).map Grid.toRows)
private def box11132_11_gram49_left : Option (Grid 12) := box11132_11_gram49_leftRows.map Grid.ofRows
private theorem box11132_11_gram49_left_eq : splitChild? row11132Orientation.signs box11132_11_gram49_run0 0 0 3 4 (97110715554012) false = box11132_11_gram49_left := by decide +kernel

private def box11132_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_11_gram49_run0 0 0 3 4 (97110715554012) true).map Grid.toRows)
private def box11132_11_gram49_right : Option (Grid 12) := box11132_11_gram49_rightRows.map Grid.ofRows
private theorem box11132_11_gram49_right_eq : splitChild? row11132Orientation.signs box11132_11_gram49_run0 0 0 3 4 (97110715554012) true = box11132_11_gram49_right := by decide +kernel

private def box11132_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram49_left.bind (run row11132Orientation.signs 32 0x90b898a7b043b352b0528732b032b28182403240213084b9b498b39898a753a7427682b5b193b243214350a2a3825362984087409340824072403240b498b39898a7a09750849074708381438043906287329341403193403240))).map Grid.toRows)
private def box11132_11_gram50_run0 : Option (Grid 12) := box11132_11_gram50_run0Rows.map Grid.ofRows
private theorem box11132_11_gram50_run0_eq : (box11132_11_gram49_left.bind (run row11132Orientation.signs 32 0x90b898a7b043b352b0528732b032b28182403240213084b9b498b39898a753a7427682b5b193b243214350a2a3825362984087409340824072403240b498b39898a7a09750849074708381438043906287329341403193403240)) = box11132_11_gram50_run0 := by decide +kernel

private def box11132_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram50_run0.bind (run row11132Orientation.signs 13 0x90b898a7b043b352b0528732b032b28182403240213084b9b498))).map Grid.toRows)
private def box11132_11_gram50_run32 : Option (Grid 12) := box11132_11_gram50_run32Rows.map Grid.ofRows
private theorem box11132_11_gram50_run32_eq : (box11132_11_gram50_run0.bind (run row11132Orientation.signs 13 0x90b898a7b043b352b0528732b032b28182403240213084b9b498)) = box11132_11_gram50_run32 := by decide +kernel

private theorem box11132_11_gram50_run : box11132_11_gram49_left.bind (run row11132Orientation.signs 45 0x90b898a7b043b352b0528732b032b28182403240213084b9b498b39898a753a7427682b5b193b243214350a2a3825362984087409340824072403240b498b39898a7a09750849074708381438043906287329341403193403240) = box11132_11_gram50_run32 :=
  run_from_eq row11132Orientation.signs 32 13 0x90b898a7b043b352b0528732b032b28182403240213084b9b498b39898a753a7427682b5b193b243214350a2a3825362984087409340824072403240b498b39898a7a09750849074708381438043906287329341403193403240 box11132_11_gram50_run0_eq (box11132_11_gram50_run32_eq)

def box11132_11_gram50 : Tree 12 := .close 45 0x90b898a7b043b352b0528732b032b28182403240213084b9b498b39898a753a7427682b5b193b243214350a2a3825362984087409340824072403240b498b39898a7a09750849074708381438043906287329341403193403240
private theorem box11132_11_gram50_checked : box11132_11_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box11132_11_gram50_run (by decide +kernel)

private def box11132_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram49_right.bind (run row11132Orientation.signs 16 0xb094b084b4829062b0528240b4986084508498648643804350a2a04284314031))).map Grid.toRows)
private def box11132_11_gram51_run0 : Option (Grid 12) := box11132_11_gram51_run0Rows.map Grid.ofRows
private theorem box11132_11_gram51_run0_eq : (box11132_11_gram49_right.bind (run row11132Orientation.signs 16 0xb094b084b4829062b0528240b4986084508498648643804350a2a04284314031)) = box11132_11_gram51_run0 := by decide +kernel

private theorem box11132_11_gram51_run : box11132_11_gram49_right.bind (run row11132Orientation.signs 16 0xb094b084b4829062b0528240b4986084508498648643804350a2a04284314031) = box11132_11_gram51_run0 :=
  box11132_11_gram51_run0_eq

def box11132_11_gram51 : Tree 12 := .close 16 0xb094b084b4829062b0528240b4986084508498648643804350a2a04284314031
private theorem box11132_11_gram51_checked : box11132_11_gram51.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram51_run (by decide +kernel)

def box11132_11_gram49 : Tree 12 := .split 26 0x60849062867182b5857454a261a493849274a174a964a2647264b254984065a754a7a1974276a674917490749764708387407240 3 4 (97110715554012) box11132_11_gram50 box11132_11_gram51
private theorem box11132_11_gram49_checked : box11132_11_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram49_run box11132_11_gram49_left_eq box11132_11_gram49_right_eq box11132_11_gram50_checked box11132_11_gram51_checked

def box11132_11_gram47 : Tree 12 := .split 8 0x90648240324070846084936487438643 4 7 (-108752539047624) box11132_11_gram48 box11132_11_gram49
private theorem box11132_11_gram47_checked : box11132_11_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box11132_11_gram47_run box11132_11_gram47_left_eq box11132_11_gram47_right_eq box11132_11_gram48_checked box11132_11_gram49_checked

private def box11132_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_11_gram46_right.bind (run row11132Orientation.signs 9 0x918491748174986486437481867184718740))).map Grid.toRows)
private def box11132_11_gram52_run0 : Option (Grid 12) := box11132_11_gram52_run0Rows.map Grid.ofRows
private theorem box11132_11_gram52_run0_eq : (box11132_11_gram46_right.bind (run row11132Orientation.signs 9 0x918491748174986486437481867184718740)) = box11132_11_gram52_run0 := by decide +kernel

private theorem box11132_11_gram52_run : box11132_11_gram46_right.bind (run row11132Orientation.signs 9 0x918491748174986486437481867184718740) = box11132_11_gram52_run0 :=
  box11132_11_gram52_run0_eq

def box11132_11_gram52 : Tree 12 := .close 9 0x918491748174986486437481867184718740
private theorem box11132_11_gram52_checked : box11132_11_gram52.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box11132_11_gram52_run (by decide +kernel)

def box11132_11_gram46 : Tree 12 := .split 18 0x70848143804343104031431040314310403143104031431086a7b18487a3a34284314031 4 7 (-88858824052807) box11132_11_gram47 box11132_11_gram52
private theorem box11132_11_gram46_checked : box11132_11_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram46_run box11132_11_gram46_left_eq box11132_11_gram46_right_eq box11132_11_gram47_checked box11132_11_gram52_checked

def box11132_11_gram32 : Tree 12 := .split 3 0x547672a4a674 3 4 (80700610483437) box11132_11_gram33 box11132_11_gram46
private theorem box11132_11_gram32_checked : box11132_11_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_11_gram32_run box11132_11_gram32_left_eq box11132_11_gram32_right_eq box11132_11_gram33_checked box11132_11_gram46_checked

def box11132_11_gram0 : Tree 12 := .split 6 0x82a4b38474a2a34272613210 4 7 (-128646254042440) box11132_11_gram1 box11132_11_gram32
private theorem box11132_11_gram0_checked : box11132_11_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_11_start = true :=
  Tree.checkToFrom_split_eq box11132_11_gram0_run box11132_11_gram0_left_eq box11132_11_gram0_right_eq box11132_11_gram1_checked box11132_11_gram32_checked

def box11132_11 : CoherenceTree 12 := .box box11132_11_gram0

theorem box11132_11_checked : box11132_11.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11132_11_gram0)
    box11132_11_start_eq box11132_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
