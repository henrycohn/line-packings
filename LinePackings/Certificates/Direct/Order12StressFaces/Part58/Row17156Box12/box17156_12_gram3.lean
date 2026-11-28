module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

/-! # Gram checks for row 17156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_12_gram3_run0 : Option (Grid 12) := box17156_12_gram3_run0Rows.map Grid.ofRows
private theorem box17156_12_gram3_run0_eq : (box17156_12_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_12_gram3_run0 := by decide +kernel

private theorem box17156_12_gram3_run : box17156_12_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_12_gram3_run0 :=
  box17156_12_gram3_run0_eq

private def box17156_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram3_run0 0 0 1 6 (-186348308375781) false).map Grid.toRows)
private def box17156_12_gram3_left : Option (Grid 12) := box17156_12_gram3_leftRows.map Grid.ofRows
private theorem box17156_12_gram3_left_eq : splitChild? row17156Orientation.signs box17156_12_gram3_run0 0 0 1 6 (-186348308375781) false = box17156_12_gram3_left := by decide +kernel

private def box17156_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram3_run0 0 0 1 6 (-186348308375781) true).map Grid.toRows)
private def box17156_12_gram3_right : Option (Grid 12) := box17156_12_gram3_rightRows.map Grid.ofRows
private theorem box17156_12_gram3_right_eq : splitChild? row17156Orientation.signs box17156_12_gram3_run0 0 0 1 6 (-186348308375781) true = box17156_12_gram3_right := by decide +kernel

private def box17156_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram3_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_12_gram4_run0 : Option (Grid 12) := box17156_12_gram4_run0Rows.map Grid.ofRows
private theorem box17156_12_gram4_run0_eq : (box17156_12_gram3_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_12_gram4_run0 := by decide +kernel

private theorem box17156_12_gram4_run : box17156_12_gram3_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_12_gram4_run0 :=
  box17156_12_gram4_run0_eq

def box17156_12_gram4 : Tree 12 := .close 1 0x6210
private theorem box17156_12_gram4_checked : box17156_12_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram4_run (by decide +kernel)

private theorem box17156_12_gram5_run : box17156_12_gram3_right.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram3_right :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram3_right

private def box17156_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram3_right 0 0 1 2 (44985522296869) false).map Grid.toRows)
private def box17156_12_gram5_left : Option (Grid 12) := box17156_12_gram5_leftRows.map Grid.ofRows
private theorem box17156_12_gram5_left_eq : splitChild? row17156Orientation.signs box17156_12_gram3_right 0 0 1 2 (44985522296869) false = box17156_12_gram5_left := by decide +kernel

private def box17156_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram3_right 0 0 1 2 (44985522296869) true).map Grid.toRows)
private def box17156_12_gram5_right : Option (Grid 12) := box17156_12_gram5_rightRows.map Grid.ofRows
private theorem box17156_12_gram5_right_eq : splitChild? row17156Orientation.signs box17156_12_gram3_right 0 0 1 2 (44985522296869) true = box17156_12_gram5_right := by decide +kernel

private theorem box17156_12_gram6_run : box17156_12_gram5_left.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram5_left :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram5_left

private def box17156_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram5_left 0 0 1 6 (-175227187599352) false).map Grid.toRows)
private def box17156_12_gram6_left : Option (Grid 12) := box17156_12_gram6_leftRows.map Grid.ofRows
private theorem box17156_12_gram6_left_eq : splitChild? row17156Orientation.signs box17156_12_gram5_left 0 0 1 6 (-175227187599352) false = box17156_12_gram6_left := by decide +kernel

private def box17156_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram5_left 0 0 1 6 (-175227187599352) true).map Grid.toRows)
private def box17156_12_gram6_right : Option (Grid 12) := box17156_12_gram6_rightRows.map Grid.ofRows
private theorem box17156_12_gram6_right_eq : splitChild? row17156Orientation.signs box17156_12_gram5_left 0 0 1 6 (-175227187599352) true = box17156_12_gram6_right := by decide +kernel

private def box17156_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram6_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_12_gram7_run0 : Option (Grid 12) := box17156_12_gram7_run0Rows.map Grid.ofRows
private theorem box17156_12_gram7_run0_eq : (box17156_12_gram6_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_12_gram7_run0 := by decide +kernel

private theorem box17156_12_gram7_run : box17156_12_gram6_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_12_gram7_run0 :=
  box17156_12_gram7_run0_eq

def box17156_12_gram7 : Tree 12 := .close 1 0x6210
private theorem box17156_12_gram7_checked : box17156_12_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram7_run (by decide +kernel)

private def box17156_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram6_right.bind (run row17156Orientation.signs 4 0x7164749671629461))).map Grid.toRows)
private def box17156_12_gram8_run0 : Option (Grid 12) := box17156_12_gram8_run0Rows.map Grid.ofRows
private theorem box17156_12_gram8_run0_eq : (box17156_12_gram6_right.bind (run row17156Orientation.signs 4 0x7164749671629461)) = box17156_12_gram8_run0 := by decide +kernel

private theorem box17156_12_gram8_run : box17156_12_gram6_right.bind (run row17156Orientation.signs 4 0x7164749671629461) = box17156_12_gram8_run0 :=
  box17156_12_gram8_run0_eq

private def box17156_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram8_run0 0 0 1 2 (35786841890663) false).map Grid.toRows)
private def box17156_12_gram8_left : Option (Grid 12) := box17156_12_gram8_leftRows.map Grid.ofRows
private theorem box17156_12_gram8_left_eq : splitChild? row17156Orientation.signs box17156_12_gram8_run0 0 0 1 2 (35786841890663) false = box17156_12_gram8_left := by decide +kernel

private def box17156_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram8_run0 0 0 1 2 (35786841890663) true).map Grid.toRows)
private def box17156_12_gram8_right : Option (Grid 12) := box17156_12_gram8_rightRows.map Grid.ofRows
private theorem box17156_12_gram8_right_eq : splitChild? row17156Orientation.signs box17156_12_gram8_run0 0 0 1 2 (35786841890663) true = box17156_12_gram8_right := by decide +kernel

private def box17156_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram8_left.bind (run row17156Orientation.signs 32 0x5193918381a25182a14282a1a2819871a271532182a75197518742b5b2a47164a142ba3287a1a2717421b3a87164ba43b2437421a321432174927162a1425142a2714261923182103210))).map Grid.toRows)
private def box17156_12_gram9_run0 : Option (Grid 12) := box17156_12_gram9_run0Rows.map Grid.ofRows
private theorem box17156_12_gram9_run0_eq : (box17156_12_gram8_left.bind (run row17156Orientation.signs 32 0x5193918381a25182a14282a1a2819871a271532182a75197518742b5b2a47164a142ba3287a1a2717421b3a87164ba43b2437421a321432174927162a1425142a2714261923182103210)) = box17156_12_gram9_run0 := by decide +kernel

private def box17156_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram9_run0.bind (run row17156Orientation.signs 5 0x5193918381a25182a142))).map Grid.toRows)
private def box17156_12_gram9_run32 : Option (Grid 12) := box17156_12_gram9_run32Rows.map Grid.ofRows
private theorem box17156_12_gram9_run32_eq : (box17156_12_gram9_run0.bind (run row17156Orientation.signs 5 0x5193918381a25182a142)) = box17156_12_gram9_run32 := by decide +kernel

private theorem box17156_12_gram9_run : box17156_12_gram8_left.bind (run row17156Orientation.signs 37 0x5193918381a25182a14282a1a2819871a271532182a75197518742b5b2a47164a142ba3287a1a2717421b3a87164ba43b2437421a321432174927162a1425142a2714261923182103210) = box17156_12_gram9_run32 :=
  run_from_eq row17156Orientation.signs 32 5 0x5193918381a25182a14282a1a2819871a271532182a75197518742b5b2a47164a142ba3287a1a2717421b3a87164ba43b2437421a321432174927162a1425142a2714261923182103210 box17156_12_gram9_run0_eq (box17156_12_gram9_run32_eq)

def box17156_12_gram9 : Tree 12 := .close 37 0x5193918381a25182a14282a1a2819871a271532182a75197518742b5b2a47164a142ba3287a1a2717421b3a87164ba43b2437421a321432174927162a1425142a2714261923182103210
private theorem box17156_12_gram9_checked : box17156_12_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram9_run (by decide +kernel)

private def box17156_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram8_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram10_run0 : Option (Grid 12) := box17156_12_gram10_run0Rows.map Grid.ofRows
private theorem box17156_12_gram10_run0_eq : (box17156_12_gram8_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram10_run0 := by decide +kernel

private theorem box17156_12_gram10_run : box17156_12_gram8_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram10_run0 :=
  box17156_12_gram10_run0_eq

def box17156_12_gram10 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram10_checked : box17156_12_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram10_run (by decide +kernel)

def box17156_12_gram8 : Tree 12 := .split 4 0x7164749671629461 1 2 (35786841890663) box17156_12_gram9 box17156_12_gram10
private theorem box17156_12_gram8_checked : box17156_12_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram8_run box17156_12_gram8_left_eq box17156_12_gram8_right_eq box17156_12_gram9_checked box17156_12_gram10_checked

def box17156_12_gram6 : Tree 12 := .split 0 0x0 1 6 (-175227187599352) box17156_12_gram7 box17156_12_gram8
private theorem box17156_12_gram6_checked : box17156_12_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram6_run box17156_12_gram6_left_eq box17156_12_gram6_right_eq box17156_12_gram7_checked box17156_12_gram8_checked

private def box17156_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram5_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram11_run0 : Option (Grid 12) := box17156_12_gram11_run0Rows.map Grid.ofRows
private theorem box17156_12_gram11_run0_eq : (box17156_12_gram5_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram11_run0 := by decide +kernel

private theorem box17156_12_gram11_run : box17156_12_gram5_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram11_run0 :=
  box17156_12_gram11_run0_eq

def box17156_12_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram11_checked : box17156_12_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram11_run (by decide +kernel)

def box17156_12_gram5 : Tree 12 := .split 0 0x0 1 2 (44985522296869) box17156_12_gram6 box17156_12_gram11
private theorem box17156_12_gram5_checked : box17156_12_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram5_run box17156_12_gram5_left_eq box17156_12_gram5_right_eq box17156_12_gram6_checked box17156_12_gram11_checked

def box17156_12_gram3 : Tree 12 := .split 1 0x9160 1 6 (-186348308375781) box17156_12_gram4 box17156_12_gram5
theorem box17156_12_gram3_checked : box17156_12_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram3_run box17156_12_gram3_left_eq box17156_12_gram3_right_eq box17156_12_gram4_checked box17156_12_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
