module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27129_2_start : Option (Grid 12) := box27129_2_startRows.map Grid.ofRows
private theorem box27129_2_start_eq : (some (angleStart row27129Pattern row27129Cuts (204526754952379, 204896190859312))) = box27129_2_start := by decide +kernel

private def box27129_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041))).map Grid.toRows)
private def box27129_2_gram0_run0 : Option (Grid 12) := box27129_2_gram0_run0Rows.map Grid.ofRows
private theorem box27129_2_gram0_run0_eq : (box27129_2_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041)) = box27129_2_gram0_run0 := by decide +kernel

private theorem box27129_2_gram0_run : box27129_2_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041) = box27129_2_gram0_run0 :=
  box27129_2_gram0_run0_eq

private def box27129_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram0_run0 0 0 0 6 (110324860391599) false).map Grid.toRows)
private def box27129_2_gram0_left : Option (Grid 12) := box27129_2_gram0_leftRows.map Grid.ofRows
private theorem box27129_2_gram0_left_eq : splitChild? row27129Orientation.signs box27129_2_gram0_run0 0 0 0 6 (110324860391599) false = box27129_2_gram0_left := by decide +kernel

private def box27129_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram0_run0 0 0 0 6 (110324860391599) true).map Grid.toRows)
private def box27129_2_gram0_right : Option (Grid 12) := box27129_2_gram0_rightRows.map Grid.ofRows
private theorem box27129_2_gram0_right_eq : splitChild? row27129Orientation.signs box27129_2_gram0_run0 0 0 0 6 (110324860391599) true = box27129_2_gram0_right := by decide +kernel

private theorem box27129_2_gram1_run : box27129_2_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_2_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_2_gram0_left

private def box27129_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram0_left 0 0 4 6 (-116184976641594) false).map Grid.toRows)
private def box27129_2_gram1_left : Option (Grid 12) := box27129_2_gram1_leftRows.map Grid.ofRows
private theorem box27129_2_gram1_left_eq : splitChild? row27129Orientation.signs box27129_2_gram0_left 0 0 4 6 (-116184976641594) false = box27129_2_gram1_left := by decide +kernel

private def box27129_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram0_left 0 0 4 6 (-116184976641594) true).map Grid.toRows)
private def box27129_2_gram1_right : Option (Grid 12) := box27129_2_gram1_rightRows.map Grid.ofRows
private theorem box27129_2_gram1_right_eq : splitChild? row27129Orientation.signs box27129_2_gram0_left 0 0 4 6 (-116184976641594) true = box27129_2_gram1_right := by decide +kernel

private def box27129_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_2_gram2_run0 : Option (Grid 12) := box27129_2_gram2_run0Rows.map Grid.ofRows
private theorem box27129_2_gram2_run0_eq : (box27129_2_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_2_gram2_run0 := by decide +kernel

private theorem box27129_2_gram2_run : box27129_2_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_2_gram2_run0 :=
  box27129_2_gram2_run0_eq

private def box27129_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram2_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27129_2_gram2_left : Option (Grid 12) := box27129_2_gram2_leftRows.map Grid.ofRows
private theorem box27129_2_gram2_left_eq : splitChild? row27129Orientation.signs box27129_2_gram2_run0 0 0 0 6 (63039195157742) false = box27129_2_gram2_left := by decide +kernel

private def box27129_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram2_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27129_2_gram2_right : Option (Grid 12) := box27129_2_gram2_rightRows.map Grid.ofRows
private theorem box27129_2_gram2_right_eq : splitChild? row27129Orientation.signs box27129_2_gram2_run0 0 0 0 6 (63039195157742) true = box27129_2_gram2_right := by decide +kernel

private def box27129_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190))).map Grid.toRows)
private def box27129_2_gram3_run0 : Option (Grid 12) := box27129_2_gram3_run0Rows.map Grid.ofRows
private theorem box27129_2_gram3_run0_eq : (box27129_2_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190)) = box27129_2_gram3_run0 := by decide +kernel

private theorem box27129_2_gram3_run : box27129_2_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190) = box27129_2_gram3_run0 :=
  box27129_2_gram3_run0_eq

def box27129_2_gram3 : Tree 12 := .close 3 0x609490616190
private theorem box27129_2_gram3_checked : box27129_2_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram3_run (by decide +kernel)

private theorem box27129_2_gram4_run : box27129_2_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_2_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_2_gram2_right

private def box27129_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram2_right 0 0 4 6 (-160540583750453) false).map Grid.toRows)
private def box27129_2_gram4_left : Option (Grid 12) := box27129_2_gram4_leftRows.map Grid.ofRows
private theorem box27129_2_gram4_left_eq : splitChild? row27129Orientation.signs box27129_2_gram2_right 0 0 4 6 (-160540583750453) false = box27129_2_gram4_left := by decide +kernel

private def box27129_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram2_right 0 0 4 6 (-160540583750453) true).map Grid.toRows)
private def box27129_2_gram4_right : Option (Grid 12) := box27129_2_gram4_rightRows.map Grid.ofRows
private theorem box27129_2_gram4_right_eq : splitChild? row27129Orientation.signs box27129_2_gram2_right 0 0 4 6 (-160540583750453) true = box27129_2_gram4_right := by decide +kernel

private def box27129_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964))).map Grid.toRows)
private def box27129_2_gram5_run0 : Option (Grid 12) := box27129_2_gram5_run0Rows.map Grid.ofRows
private theorem box27129_2_gram5_run0_eq : (box27129_2_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964)) = box27129_2_gram5_run0 := by decide +kernel

private theorem box27129_2_gram5_run : box27129_2_gram4_left.bind (run row27129Orientation.signs 3 0x61a4a194a964) = box27129_2_gram5_run0 :=
  box27129_2_gram5_run0_eq

private def box27129_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram5_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27129_2_gram5_left : Option (Grid 12) := box27129_2_gram5_leftRows.map Grid.ofRows
private theorem box27129_2_gram5_left_eq : splitChild? row27129Orientation.signs box27129_2_gram5_run0 0 0 0 6 (86682027774670) false = box27129_2_gram5_left := by decide +kernel

private def box27129_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram5_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27129_2_gram5_right : Option (Grid 12) := box27129_2_gram5_rightRows.map Grid.ofRows
private theorem box27129_2_gram5_right_eq : splitChild? row27129Orientation.signs box27129_2_gram5_run0 0 0 0 6 (86682027774670) true = box27129_2_gram5_right := by decide +kernel

private def box27129_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram5_left.bind (run row27129Orientation.signs 3 0x609490649061))).map Grid.toRows)
private def box27129_2_gram6_run0 : Option (Grid 12) := box27129_2_gram6_run0Rows.map Grid.ofRows
private theorem box27129_2_gram6_run0_eq : (box27129_2_gram5_left.bind (run row27129Orientation.signs 3 0x609490649061)) = box27129_2_gram6_run0 := by decide +kernel

private theorem box27129_2_gram6_run : box27129_2_gram5_left.bind (run row27129Orientation.signs 3 0x609490649061) = box27129_2_gram6_run0 :=
  box27129_2_gram6_run0_eq

def box27129_2_gram6 : Tree 12 := .close 3 0x609490649061
private theorem box27129_2_gram6_checked : box27129_2_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram6_run (by decide +kernel)

private def box27129_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram5_right.bind (run row27129Orientation.signs 7 0x6094906464909061619090616120))).map Grid.toRows)
private def box27129_2_gram7_run0 : Option (Grid 12) := box27129_2_gram7_run0Rows.map Grid.ofRows
private theorem box27129_2_gram7_run0_eq : (box27129_2_gram5_right.bind (run row27129Orientation.signs 7 0x6094906464909061619090616120)) = box27129_2_gram7_run0 := by decide +kernel

private theorem box27129_2_gram7_run : box27129_2_gram5_right.bind (run row27129Orientation.signs 7 0x6094906464909061619090616120) = box27129_2_gram7_run0 :=
  box27129_2_gram7_run0_eq

def box27129_2_gram7 : Tree 12 := .close 7 0x6094906464909061619090616120
private theorem box27129_2_gram7_checked : box27129_2_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram7_run (by decide +kernel)

def box27129_2_gram5 : Tree 12 := .split 3 0x61a4a194a964 0 6 (86682027774670) box27129_2_gram6 box27129_2_gram7
private theorem box27129_2_gram5_checked : box27129_2_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27129_2_gram5_run box27129_2_gram5_left_eq box27129_2_gram5_right_eq box27129_2_gram6_checked box27129_2_gram7_checked

private def box27129_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064))).map Grid.toRows)
private def box27129_2_gram8_run0 : Option (Grid 12) := box27129_2_gram8_run0Rows.map Grid.ofRows
private theorem box27129_2_gram8_run0_eq : (box27129_2_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064)) = box27129_2_gram8_run0 := by decide +kernel

private theorem box27129_2_gram8_run : box27129_2_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064) = box27129_2_gram8_run0 :=
  box27129_2_gram8_run0_eq

def box27129_2_gram8 : Tree 12 := .close 4 0xa09690a4a964a064
private theorem box27129_2_gram8_checked : box27129_2_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram8_run (by decide +kernel)

def box27129_2_gram4 : Tree 12 := .split 0 0x0 4 6 (-160540583750453) box27129_2_gram5 box27129_2_gram8
private theorem box27129_2_gram4_checked : box27129_2_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_2_gram4_run box27129_2_gram4_left_eq box27129_2_gram4_right_eq box27129_2_gram5_checked box27129_2_gram8_checked

def box27129_2_gram2 : Tree 12 := .split 1 0x61a4 0 6 (63039195157742) box27129_2_gram3 box27129_2_gram4
private theorem box27129_2_gram2_checked : box27129_2_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_2_gram2_run box27129_2_gram2_left_eq box27129_2_gram2_right_eq box27129_2_gram3_checked box27129_2_gram4_checked

private def box27129_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_2_gram9_run0 : Option (Grid 12) := box27129_2_gram9_run0Rows.map Grid.ofRows
private theorem box27129_2_gram9_run0_eq : (box27129_2_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_2_gram9_run0 := by decide +kernel

private theorem box27129_2_gram9_run : box27129_2_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_2_gram9_run0 :=
  box27129_2_gram9_run0_eq

def box27129_2_gram9 : Tree 12 := .close 3 0x506450415460
private theorem box27129_2_gram9_checked : box27129_2_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram9_run (by decide +kernel)

def box27129_2_gram1 : Tree 12 := .split 0 0x0 4 6 (-116184976641594) box27129_2_gram2 box27129_2_gram9
private theorem box27129_2_gram1_checked : box27129_2_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_2_gram1_run box27129_2_gram1_left_eq box27129_2_gram1_right_eq box27129_2_gram2_checked box27129_2_gram9_checked

private def box27129_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram0_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_2_gram10_run0 : Option (Grid 12) := box27129_2_gram10_run0Rows.map Grid.ofRows
private theorem box27129_2_gram10_run0_eq : (box27129_2_gram0_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_2_gram10_run0 := by decide +kernel

private theorem box27129_2_gram10_run : box27129_2_gram0_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_2_gram10_run0 :=
  box27129_2_gram10_run0_eq

private def box27129_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram10_run0 0 0 4 6 (-116184976641594) false).map Grid.toRows)
private def box27129_2_gram10_left : Option (Grid 12) := box27129_2_gram10_leftRows.map Grid.ofRows
private theorem box27129_2_gram10_left_eq : splitChild? row27129Orientation.signs box27129_2_gram10_run0 0 0 4 6 (-116184976641594) false = box27129_2_gram10_left := by decide +kernel

private def box27129_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram10_run0 0 0 4 6 (-116184976641594) true).map Grid.toRows)
private def box27129_2_gram10_right : Option (Grid 12) := box27129_2_gram10_rightRows.map Grid.ofRows
private theorem box27129_2_gram10_right_eq : splitChild? row27129Orientation.signs box27129_2_gram10_run0 0 0 4 6 (-116184976641594) true = box27129_2_gram10_right := by decide +kernel

private theorem box27129_2_gram11_run : box27129_2_gram10_left.bind (run row27129Orientation.signs 0 0x0) = box27129_2_gram10_left :=
  run_from_zero row27129Orientation.signs 0 box27129_2_gram10_left

private def box27129_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram10_left 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27129_2_gram11_left : Option (Grid 12) := box27129_2_gram11_leftRows.map Grid.ofRows
private theorem box27129_2_gram11_left_eq : splitChild? row27129Orientation.signs box27129_2_gram10_left 0 0 0 6 (157610525625455) false = box27129_2_gram11_left := by decide +kernel

private def box27129_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram10_left 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27129_2_gram11_right : Option (Grid 12) := box27129_2_gram11_rightRows.map Grid.ofRows
private theorem box27129_2_gram11_right_eq : splitChild? row27129Orientation.signs box27129_2_gram10_left 0 0 0 6 (157610525625455) true = box27129_2_gram11_right := by decide +kernel

private theorem box27129_2_gram12_run : box27129_2_gram11_left.bind (run row27129Orientation.signs 0 0x0) = box27129_2_gram11_left :=
  run_from_zero row27129Orientation.signs 0 box27129_2_gram11_left

private def box27129_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram11_left 0 0 4 6 (-160540583750453) false).map Grid.toRows)
private def box27129_2_gram12_left : Option (Grid 12) := box27129_2_gram12_leftRows.map Grid.ofRows
private theorem box27129_2_gram12_left_eq : splitChild? row27129Orientation.signs box27129_2_gram11_left 0 0 4 6 (-160540583750453) false = box27129_2_gram12_left := by decide +kernel

private def box27129_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram11_left 0 0 4 6 (-160540583750453) true).map Grid.toRows)
private def box27129_2_gram12_right : Option (Grid 12) := box27129_2_gram12_rightRows.map Grid.ofRows
private theorem box27129_2_gram12_right_eq : splitChild? row27129Orientation.signs box27129_2_gram11_left 0 0 4 6 (-160540583750453) true = box27129_2_gram12_right := by decide +kernel

private def box27129_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram12_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_2_gram13_run0 : Option (Grid 12) := box27129_2_gram13_run0Rows.map Grid.ofRows
private theorem box27129_2_gram13_run0_eq : (box27129_2_gram12_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_2_gram13_run0 := by decide +kernel

private theorem box27129_2_gram13_run : box27129_2_gram12_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_2_gram13_run0 :=
  box27129_2_gram13_run0_eq

private def box27129_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram13_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27129_2_gram13_left : Option (Grid 12) := box27129_2_gram13_leftRows.map Grid.ofRows
private theorem box27129_2_gram13_left_eq : splitChild? row27129Orientation.signs box27129_2_gram13_run0 0 0 0 6 (133967693008527) false = box27129_2_gram13_left := by decide +kernel

private def box27129_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram13_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27129_2_gram13_right : Option (Grid 12) := box27129_2_gram13_rightRows.map Grid.ofRows
private theorem box27129_2_gram13_right_eq : splitChild? row27129Orientation.signs box27129_2_gram13_run0 0 0 0 6 (133967693008527) true = box27129_2_gram13_right := by decide +kernel

private def box27129_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram13_left.bind (run row27129Orientation.signs 20 0x3240321042a632a6639442319321a2902190631032104296a053a062a29192619061506121606140))).map Grid.toRows)
private def box27129_2_gram14_run0 : Option (Grid 12) := box27129_2_gram14_run0Rows.map Grid.ofRows
private theorem box27129_2_gram14_run0_eq : (box27129_2_gram13_left.bind (run row27129Orientation.signs 20 0x3240321042a632a6639442319321a2902190631032104296a053a062a29192619061506121606140)) = box27129_2_gram14_run0 := by decide +kernel

private theorem box27129_2_gram14_run : box27129_2_gram13_left.bind (run row27129Orientation.signs 20 0x3240321042a632a6639442319321a2902190631032104296a053a062a29192619061506121606140) = box27129_2_gram14_run0 :=
  box27129_2_gram14_run0_eq

def box27129_2_gram14 : Tree 12 := .close 20 0x3240321042a632a6639442319321a2902190631032104296a053a062a29192619061506121606140
private theorem box27129_2_gram14_checked : box27129_2_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram14_run (by decide +kernel)

private def box27129_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram13_right.bind (run row27129Orientation.signs 17 0x742042a670a550a3a053a062a2907540a0627062a291926190615061216061406120))).map Grid.toRows)
private def box27129_2_gram15_run0 : Option (Grid 12) := box27129_2_gram15_run0Rows.map Grid.ofRows
private theorem box27129_2_gram15_run0_eq : (box27129_2_gram13_right.bind (run row27129Orientation.signs 17 0x742042a670a550a3a053a062a2907540a0627062a291926190615061216061406120)) = box27129_2_gram15_run0 := by decide +kernel

private theorem box27129_2_gram15_run : box27129_2_gram13_right.bind (run row27129Orientation.signs 17 0x742042a670a550a3a053a062a2907540a0627062a291926190615061216061406120) = box27129_2_gram15_run0 :=
  box27129_2_gram15_run0_eq

def box27129_2_gram15 : Tree 12 := .close 17 0x742042a670a550a3a053a062a2907540a0627062a291926190615061216061406120
private theorem box27129_2_gram15_checked : box27129_2_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram15_run (by decide +kernel)

def box27129_2_gram13 : Tree 12 := .split 1 0xa964 0 6 (133967693008527) box27129_2_gram14 box27129_2_gram15
private theorem box27129_2_gram13_checked : box27129_2_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27129_2_gram13_run box27129_2_gram13_left_eq box27129_2_gram13_right_eq box27129_2_gram14_checked box27129_2_gram15_checked

private def box27129_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram12_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_2_gram16_run0 : Option (Grid 12) := box27129_2_gram16_run0Rows.map Grid.ofRows
private theorem box27129_2_gram16_run0_eq : (box27129_2_gram12_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_2_gram16_run0 := by decide +kernel

private theorem box27129_2_gram16_run : box27129_2_gram12_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_2_gram16_run0 :=
  box27129_2_gram16_run0_eq

private def box27129_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram16_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27129_2_gram16_left : Option (Grid 12) := box27129_2_gram16_leftRows.map Grid.ofRows
private theorem box27129_2_gram16_left_eq : splitChild? row27129Orientation.signs box27129_2_gram16_run0 0 0 0 6 (133967693008527) false = box27129_2_gram16_left := by decide +kernel

private def box27129_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram16_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27129_2_gram16_right : Option (Grid 12) := box27129_2_gram16_rightRows.map Grid.ofRows
private theorem box27129_2_gram16_right_eq : splitChild? row27129Orientation.signs box27129_2_gram16_run0 0 0 0 6 (133967693008527) true = box27129_2_gram16_right := by decide +kernel

private def box27129_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram16_left.bind (run row27129Orientation.signs 6 0x9064649090a6a09690616140))).map Grid.toRows)
private def box27129_2_gram17_run0 : Option (Grid 12) := box27129_2_gram17_run0Rows.map Grid.ofRows
private theorem box27129_2_gram17_run0_eq : (box27129_2_gram16_left.bind (run row27129Orientation.signs 6 0x9064649090a6a09690616140)) = box27129_2_gram17_run0 := by decide +kernel

private theorem box27129_2_gram17_run : box27129_2_gram16_left.bind (run row27129Orientation.signs 6 0x9064649090a6a09690616140) = box27129_2_gram17_run0 :=
  box27129_2_gram17_run0_eq

def box27129_2_gram17 : Tree 12 := .close 6 0x9064649090a6a09690616140
private theorem box27129_2_gram17_checked : box27129_2_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram17_run (by decide +kernel)

private def box27129_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram16_right.bind (run row27129Orientation.signs 8 0x91606120219690629261216061406120))).map Grid.toRows)
private def box27129_2_gram18_run0 : Option (Grid 12) := box27129_2_gram18_run0Rows.map Grid.ofRows
private theorem box27129_2_gram18_run0_eq : (box27129_2_gram16_right.bind (run row27129Orientation.signs 8 0x91606120219690629261216061406120)) = box27129_2_gram18_run0 := by decide +kernel

private theorem box27129_2_gram18_run : box27129_2_gram16_right.bind (run row27129Orientation.signs 8 0x91606120219690629261216061406120) = box27129_2_gram18_run0 :=
  box27129_2_gram18_run0_eq

def box27129_2_gram18 : Tree 12 := .close 8 0x91606120219690629261216061406120
private theorem box27129_2_gram18_checked : box27129_2_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram18_run (by decide +kernel)

def box27129_2_gram16 : Tree 12 := .split 1 0xa964 0 6 (133967693008527) box27129_2_gram17 box27129_2_gram18
private theorem box27129_2_gram16_checked : box27129_2_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27129_2_gram16_run box27129_2_gram16_left_eq box27129_2_gram16_right_eq box27129_2_gram17_checked box27129_2_gram18_checked

def box27129_2_gram12 : Tree 12 := .split 0 0x0 4 6 (-160540583750453) box27129_2_gram13 box27129_2_gram16
private theorem box27129_2_gram12_checked : box27129_2_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_2_gram12_run box27129_2_gram12_left_eq box27129_2_gram12_right_eq box27129_2_gram13_checked box27129_2_gram16_checked

private def box27129_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram11_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_2_gram19_run0 : Option (Grid 12) := box27129_2_gram19_run0Rows.map Grid.ofRows
private theorem box27129_2_gram19_run0_eq : (box27129_2_gram11_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_2_gram19_run0 := by decide +kernel

private theorem box27129_2_gram19_run : box27129_2_gram11_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_2_gram19_run0 :=
  box27129_2_gram19_run0_eq

private def box27129_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram19_run0 0 0 4 6 (-160540583750453) false).map Grid.toRows)
private def box27129_2_gram19_left : Option (Grid 12) := box27129_2_gram19_leftRows.map Grid.ofRows
private theorem box27129_2_gram19_left_eq : splitChild? row27129Orientation.signs box27129_2_gram19_run0 0 0 4 6 (-160540583750453) false = box27129_2_gram19_left := by decide +kernel

private def box27129_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram19_run0 0 0 4 6 (-160540583750453) true).map Grid.toRows)
private def box27129_2_gram19_right : Option (Grid 12) := box27129_2_gram19_rightRows.map Grid.ofRows
private theorem box27129_2_gram19_right_eq : splitChild? row27129Orientation.signs box27129_2_gram19_run0 0 0 4 6 (-160540583750453) true = box27129_2_gram19_right := by decide +kernel

private def box27129_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram19_left.bind (run row27129Orientation.signs 5 0x61202196926121606140))).map Grid.toRows)
private def box27129_2_gram20_run0 : Option (Grid 12) := box27129_2_gram20_run0Rows.map Grid.ofRows
private theorem box27129_2_gram20_run0_eq : (box27129_2_gram19_left.bind (run row27129Orientation.signs 5 0x61202196926121606140)) = box27129_2_gram20_run0 := by decide +kernel

private theorem box27129_2_gram20_run : box27129_2_gram19_left.bind (run row27129Orientation.signs 5 0x61202196926121606140) = box27129_2_gram20_run0 :=
  box27129_2_gram20_run0_eq

def box27129_2_gram20 : Tree 12 := .close 5 0x61202196926121606140
private theorem box27129_2_gram20_checked : box27129_2_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram20_run (by decide +kernel)

private theorem box27129_2_gram21_run : box27129_2_gram19_right.bind (run row27129Orientation.signs 0 0x0) = box27129_2_gram19_right :=
  run_from_zero row27129Orientation.signs 0 box27129_2_gram19_right

private def box27129_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram19_right 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27129_2_gram21_left : Option (Grid 12) := box27129_2_gram21_leftRows.map Grid.ofRows
private theorem box27129_2_gram21_left_eq : splitChild? row27129Orientation.signs box27129_2_gram19_right 0 0 0 6 (181253358242383) false = box27129_2_gram21_left := by decide +kernel

private def box27129_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram19_right 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27129_2_gram21_right : Option (Grid 12) := box27129_2_gram21_rightRows.map Grid.ofRows
private theorem box27129_2_gram21_right_eq : splitChild? row27129Orientation.signs box27129_2_gram19_right 0 0 0 6 (181253358242383) true = box27129_2_gram21_right := by decide +kernel

private def box27129_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram21_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140))).map Grid.toRows)
private def box27129_2_gram22_run0 : Option (Grid 12) := box27129_2_gram22_run0Rows.map Grid.ofRows
private theorem box27129_2_gram22_run0_eq : (box27129_2_gram21_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140)) = box27129_2_gram22_run0 := by decide +kernel

private theorem box27129_2_gram22_run : box27129_2_gram21_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140) = box27129_2_gram22_run0 :=
  box27129_2_gram22_run0_eq

def box27129_2_gram22 : Tree 12 := .close 7 0x9160612021969062926121606140
private theorem box27129_2_gram22_checked : box27129_2_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram22_run (by decide +kernel)

private def box27129_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram21_right.bind (run row27129Orientation.signs 4 0x9162216061406120))).map Grid.toRows)
private def box27129_2_gram23_run0 : Option (Grid 12) := box27129_2_gram23_run0Rows.map Grid.ofRows
private theorem box27129_2_gram23_run0_eq : (box27129_2_gram21_right.bind (run row27129Orientation.signs 4 0x9162216061406120)) = box27129_2_gram23_run0 := by decide +kernel

private theorem box27129_2_gram23_run : box27129_2_gram21_right.bind (run row27129Orientation.signs 4 0x9162216061406120) = box27129_2_gram23_run0 :=
  box27129_2_gram23_run0_eq

def box27129_2_gram23 : Tree 12 := .close 4 0x9162216061406120
private theorem box27129_2_gram23_checked : box27129_2_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram23_run (by decide +kernel)

def box27129_2_gram21 : Tree 12 := .split 0 0x0 0 6 (181253358242383) box27129_2_gram22 box27129_2_gram23
private theorem box27129_2_gram21_checked : box27129_2_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27129_2_gram21_run box27129_2_gram21_left_eq box27129_2_gram21_right_eq box27129_2_gram22_checked box27129_2_gram23_checked

def box27129_2_gram19 : Tree 12 := .split 1 0x6120 4 6 (-160540583750453) box27129_2_gram20 box27129_2_gram21
private theorem box27129_2_gram19_checked : box27129_2_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27129_2_gram19_run box27129_2_gram19_left_eq box27129_2_gram19_right_eq box27129_2_gram20_checked box27129_2_gram21_checked

def box27129_2_gram11 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box27129_2_gram12 box27129_2_gram19
private theorem box27129_2_gram11_checked : box27129_2_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27129_2_gram11_run box27129_2_gram11_left_eq box27129_2_gram11_right_eq box27129_2_gram12_checked box27129_2_gram19_checked

private def box27129_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram10_right.bind (run row27129Orientation.signs 5 0x619595a3706276a4a964))).map Grid.toRows)
private def box27129_2_gram24_run0 : Option (Grid 12) := box27129_2_gram24_run0Rows.map Grid.ofRows
private theorem box27129_2_gram24_run0_eq : (box27129_2_gram10_right.bind (run row27129Orientation.signs 5 0x619595a3706276a4a964)) = box27129_2_gram24_run0 := by decide +kernel

private theorem box27129_2_gram24_run : box27129_2_gram10_right.bind (run row27129Orientation.signs 5 0x619595a3706276a4a964) = box27129_2_gram24_run0 :=
  box27129_2_gram24_run0_eq

private def box27129_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram24_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27129_2_gram24_left : Option (Grid 12) := box27129_2_gram24_leftRows.map Grid.ofRows
private theorem box27129_2_gram24_left_eq : splitChild? row27129Orientation.signs box27129_2_gram24_run0 0 0 0 6 (157610525625455) false = box27129_2_gram24_left := by decide +kernel

private def box27129_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_2_gram24_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27129_2_gram24_right : Option (Grid 12) := box27129_2_gram24_rightRows.map Grid.ofRows
private theorem box27129_2_gram24_right_eq : splitChild? row27129Orientation.signs box27129_2_gram24_run0 0 0 0 6 (157610525625455) true = box27129_2_gram24_right := by decide +kernel

private def box27129_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram24_left.bind (run row27129Orientation.signs 4 0x7064607270627640))).map Grid.toRows)
private def box27129_2_gram25_run0 : Option (Grid 12) := box27129_2_gram25_run0Rows.map Grid.ofRows
private theorem box27129_2_gram25_run0_eq : (box27129_2_gram24_left.bind (run row27129Orientation.signs 4 0x7064607270627640)) = box27129_2_gram25_run0 := by decide +kernel

private theorem box27129_2_gram25_run : box27129_2_gram24_left.bind (run row27129Orientation.signs 4 0x7064607270627640) = box27129_2_gram25_run0 :=
  box27129_2_gram25_run0_eq

def box27129_2_gram25 : Tree 12 := .close 4 0x7064607270627640
private theorem box27129_2_gram25_checked : box27129_2_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27129_2_gram25_run (by decide +kernel)

private def box27129_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_2_gram24_right.bind (run row27129Orientation.signs 20 0x76424231327076402130762042103210429660727062926132702160764073406195706295616120))).map Grid.toRows)
private def box27129_2_gram26_run0 : Option (Grid 12) := box27129_2_gram26_run0Rows.map Grid.ofRows
private theorem box27129_2_gram26_run0_eq : (box27129_2_gram24_right.bind (run row27129Orientation.signs 20 0x76424231327076402130762042103210429660727062926132702160764073406195706295616120)) = box27129_2_gram26_run0 := by decide +kernel

private theorem box27129_2_gram26_run : box27129_2_gram24_right.bind (run row27129Orientation.signs 20 0x76424231327076402130762042103210429660727062926132702160764073406195706295616120) = box27129_2_gram26_run0 :=
  box27129_2_gram26_run0_eq

def box27129_2_gram26 : Tree 12 := .close 20 0x76424231327076402130762042103210429660727062926132702160764073406195706295616120
private theorem box27129_2_gram26_checked : box27129_2_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27129_2_gram26_run (by decide +kernel)

def box27129_2_gram24 : Tree 12 := .split 5 0x619595a3706276a4a964 0 6 (157610525625455) box27129_2_gram25 box27129_2_gram26
private theorem box27129_2_gram24_checked : box27129_2_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27129_2_gram24_run box27129_2_gram24_left_eq box27129_2_gram24_right_eq box27129_2_gram25_checked box27129_2_gram26_checked

def box27129_2_gram10 : Tree 12 := .split 1 0x6120 4 6 (-116184976641594) box27129_2_gram11 box27129_2_gram24
private theorem box27129_2_gram10_checked : box27129_2_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_2_gram10_run box27129_2_gram10_left_eq box27129_2_gram10_right_eq box27129_2_gram11_checked box27129_2_gram24_checked

def box27129_2_gram0 : Tree 12 := .split 5 0x54a350a3a153a0439041 0 6 (110324860391599) box27129_2_gram1 box27129_2_gram10
private theorem box27129_2_gram0_checked : box27129_2_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_2_start = true :=
  Tree.checkToFrom_split_eq box27129_2_gram0_run box27129_2_gram0_left_eq box27129_2_gram0_right_eq box27129_2_gram1_checked box27129_2_gram10_checked

def box27129_2 : CoherenceTree 12 := .box box27129_2_gram0

theorem box27129_2_checked : box27129_2.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27129_2_gram0)
    box27129_2_start_eq box27129_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
