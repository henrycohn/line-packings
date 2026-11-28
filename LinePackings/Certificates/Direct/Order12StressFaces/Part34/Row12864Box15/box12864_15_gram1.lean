module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds

/-! # Gram checks for row 12864 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram0_left.bind (run row12864Orientation.signs 2 0x403143b6))).map Grid.toRows)
private def box12864_15_gram1_run0 : Option (Grid 12) := box12864_15_gram1_run0Rows.map Grid.ofRows
private theorem box12864_15_gram1_run0_eq : (box12864_15_gram0_left.bind (run row12864Orientation.signs 2 0x403143b6)) = box12864_15_gram1_run0 := by decide +kernel

private theorem box12864_15_gram1_run : box12864_15_gram0_left.bind (run row12864Orientation.signs 2 0x403143b6) = box12864_15_gram1_run0 :=
  box12864_15_gram1_run0_eq

private def box12864_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram1_run0 0 0 4 6 (-162768046847780) false).map Grid.toRows)
private def box12864_15_gram1_left : Option (Grid 12) := box12864_15_gram1_leftRows.map Grid.ofRows
private theorem box12864_15_gram1_left_eq : splitChild? row12864Orientation.signs box12864_15_gram1_run0 0 0 4 6 (-162768046847780) false = box12864_15_gram1_left := by decide +kernel

private def box12864_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram1_run0 0 0 4 6 (-162768046847780) true).map Grid.toRows)
private def box12864_15_gram1_right : Option (Grid 12) := box12864_15_gram1_rightRows.map Grid.ofRows
private theorem box12864_15_gram1_right_eq : splitChild? row12864Orientation.signs box12864_15_gram1_run0 0 0 4 6 (-162768046847780) true = box12864_15_gram1_right := by decide +kernel

private def box12864_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram1_left.bind (run row12864Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12864_15_gram2_run0 : Option (Grid 12) := box12864_15_gram2_run0Rows.map Grid.ofRows
private theorem box12864_15_gram2_run0_eq : (box12864_15_gram1_left.bind (run row12864Orientation.signs 1 0x6042)) = box12864_15_gram2_run0 := by decide +kernel

private theorem box12864_15_gram2_run : box12864_15_gram1_left.bind (run row12864Orientation.signs 1 0x6042) = box12864_15_gram2_run0 :=
  box12864_15_gram2_run0_eq

def box12864_15_gram2 : Tree 12 := .close 1 0x6042
private theorem box12864_15_gram2_checked : box12864_15_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram2_run (by decide +kernel)

private def box12864_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram1_right.bind (run row12864Orientation.signs 27 0xb43243212130321042ba42b621b6b4a561b4b264b164b1a2ba42213042ba42b66194b26491a2ba42324042ba42b6a964b364b264a654))).map Grid.toRows)
private def box12864_15_gram3_run0 : Option (Grid 12) := box12864_15_gram3_run0Rows.map Grid.ofRows
private theorem box12864_15_gram3_run0_eq : (box12864_15_gram1_right.bind (run row12864Orientation.signs 27 0xb43243212130321042ba42b621b6b4a561b4b264b164b1a2ba42213042ba42b66194b26491a2ba42324042ba42b6a964b364b264a654)) = box12864_15_gram3_run0 := by decide +kernel

private theorem box12864_15_gram3_run : box12864_15_gram1_right.bind (run row12864Orientation.signs 27 0xb43243212130321042ba42b621b6b4a561b4b264b164b1a2ba42213042ba42b66194b26491a2ba42324042ba42b6a964b364b264a654) = box12864_15_gram3_run0 :=
  box12864_15_gram3_run0_eq

def box12864_15_gram3 : Tree 12 := .close 27 0xb43243212130321042ba42b621b6b4a561b4b264b164b1a2ba42213042ba42b66194b26491a2ba42324042ba42b6a964b364b264a654
private theorem box12864_15_gram3_checked : box12864_15_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram3_run (by decide +kernel)

def box12864_15_gram1 : Tree 12 := .split 2 0x403143b6 4 6 (-162768046847780) box12864_15_gram2 box12864_15_gram3
theorem box12864_15_gram1_checked : box12864_15_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram1_run box12864_15_gram1_left_eq box12864_15_gram1_right_eq box12864_15_gram2_checked box12864_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
