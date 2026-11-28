module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27788_5_start : Option (Grid 12) := box27788_5_startRows.map Grid.ofRows
private theorem box27788_5_start_eq : (some (angleStart row27788Pattern row27788Cuts (205635062673177, 206004498580110))) = box27788_5_start := by decide +kernel

private def box27788_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_start.bind (run row27788Orientation.signs 6 0x3210b1838271439021303210))).map Grid.toRows)
private def box27788_5_gram0_run0 : Option (Grid 12) := box27788_5_gram0_run0Rows.map Grid.ofRows
private theorem box27788_5_gram0_run0_eq : (box27788_5_start.bind (run row27788Orientation.signs 6 0x3210b1838271439021303210)) = box27788_5_gram0_run0 := by decide +kernel

private theorem box27788_5_gram0_run : box27788_5_start.bind (run row27788Orientation.signs 6 0x3210b1838271439021303210) = box27788_5_gram0_run0 :=
  box27788_5_gram0_run0_eq

private def box27788_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram0_run0 0 0 4 8 (-107875558778056) false).map Grid.toRows)
private def box27788_5_gram0_left : Option (Grid 12) := box27788_5_gram0_leftRows.map Grid.ofRows
private theorem box27788_5_gram0_left_eq : splitChild? row27788Orientation.signs box27788_5_gram0_run0 0 0 4 8 (-107875558778056) false = box27788_5_gram0_left := by decide +kernel

private def box27788_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram0_run0 0 0 4 8 (-107875558778056) true).map Grid.toRows)
private def box27788_5_gram0_right : Option (Grid 12) := box27788_5_gram0_rightRows.map Grid.ofRows
private theorem box27788_5_gram0_right_eq : splitChild? row27788Orientation.signs box27788_5_gram0_run0 0 0 4 8 (-107875558778056) true = box27788_5_gram0_right := by decide +kernel

private def box27788_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381))).map Grid.toRows)
private def box27788_5_gram1_run0 : Option (Grid 12) := box27788_5_gram1_run0Rows.map Grid.ofRows
private theorem box27788_5_gram1_run0_eq : (box27788_5_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381)) = box27788_5_gram1_run0 := by decide +kernel

private theorem box27788_5_gram1_run : box27788_5_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381) = box27788_5_gram1_run0 :=
  box27788_5_gram1_run0_eq

private def box27788_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram1_run0 0 0 3 4 (92769866756610) false).map Grid.toRows)
private def box27788_5_gram1_left : Option (Grid 12) := box27788_5_gram1_leftRows.map Grid.ofRows
private theorem box27788_5_gram1_left_eq : splitChild? row27788Orientation.signs box27788_5_gram1_run0 0 0 3 4 (92769866756610) false = box27788_5_gram1_left := by decide +kernel

private def box27788_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram1_run0 0 0 3 4 (92769866756610) true).map Grid.toRows)
private def box27788_5_gram1_right : Option (Grid 12) := box27788_5_gram1_rightRows.map Grid.ofRows
private theorem box27788_5_gram1_right_eq : splitChild? row27788Orientation.signs box27788_5_gram1_run0 0 0 3 4 (92769866756610) true = box27788_5_gram1_right := by decide +kernel

private def box27788_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram1_left.bind (run row27788Orientation.signs 32 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b072984297429042704240314390429092b7b29470949742b2819240823092b79742b28140314390924032408230213092b79742b28140314390924032402130b19492439143923140313240))).map Grid.toRows)
private def box27788_5_gram2_run0 : Option (Grid 12) := box27788_5_gram2_run0Rows.map Grid.ofRows
private theorem box27788_5_gram2_run0_eq : (box27788_5_gram1_left.bind (run row27788Orientation.signs 32 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b072984297429042704240314390429092b7b29470949742b2819240823092b79742b28140314390924032408230213092b79742b28140314390924032402130b19492439143923140313240)) = box27788_5_gram2_run0 := by decide +kernel

private def box27788_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram2_run0.bind (run row27788Orientation.signs 23 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b07298429742904270424031))).map Grid.toRows)
private def box27788_5_gram2_run32 : Option (Grid 12) := box27788_5_gram2_run32Rows.map Grid.ofRows
private theorem box27788_5_gram2_run32_eq : (box27788_5_gram2_run0.bind (run row27788Orientation.signs 23 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b07298429742904270424031)) = box27788_5_gram2_run32 := by decide +kernel

private theorem box27788_5_gram2_run : box27788_5_gram1_left.bind (run row27788Orientation.signs 55 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b072984297429042704240314390429092b7b29470949742b2819240823092b79742b28140314390924032408230213092b79742b28140314390924032402130b19492439143923140313240) = box27788_5_gram2_run32 :=
  run_from_eq row27788Orientation.signs 32 23 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b072984297429042704240314390429092b7b29470949742b2819240823092b79742b28140314390924032408230213092b79742b28140314390924032402130b19492439143923140313240 box27788_5_gram2_run0_eq (box27788_5_gram2_run32_eq)

def box27788_5_gram2 : Tree 12 := .close 55 0xb094b4934092b372b0727342704242909240b4203210b39892b7b2942194b0947094b072984297429042704240314390429092b7b29470949742b2819240823092b79742b28140314390924032408230213092b79742b28140314390924032402130b19492439143923140313240
private theorem box27788_5_gram2_checked : box27788_5_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27788_5_gram2_run (by decide +kernel)

private def box27788_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram1_right.bind (run row27788Orientation.signs 25 0x429092b7b2949742b28142319240213097a892b7a7849742b28142319240324084302130b194984391438043923140313240))).map Grid.toRows)
private def box27788_5_gram3_run0 : Option (Grid 12) := box27788_5_gram3_run0Rows.map Grid.ofRows
private theorem box27788_5_gram3_run0_eq : (box27788_5_gram1_right.bind (run row27788Orientation.signs 25 0x429092b7b2949742b28142319240213097a892b7a7849742b28142319240324084302130b194984391438043923140313240)) = box27788_5_gram3_run0 := by decide +kernel

private theorem box27788_5_gram3_run : box27788_5_gram1_right.bind (run row27788Orientation.signs 25 0x429092b7b2949742b28142319240213097a892b7a7849742b28142319240324084302130b194984391438043923140313240) = box27788_5_gram3_run0 :=
  box27788_5_gram3_run0_eq

def box27788_5_gram3 : Tree 12 := .close 25 0x429092b7b2949742b28142319240213097a892b7a7849742b28142319240324084302130b194984391438043923140313240
private theorem box27788_5_gram3_checked : box27788_5_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_5_gram3_run (by decide +kernel)

def box27788_5_gram1 : Tree 12 := .split 6 0x923021303240b49891434381 3 4 (92769866756610) box27788_5_gram2 box27788_5_gram3
private theorem box27788_5_gram1_checked : box27788_5_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_5_gram1_run box27788_5_gram1_left_eq box27788_5_gram1_right_eq box27788_5_gram2_checked box27788_5_gram3_checked

private def box27788_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_5_gram4_run0 : Option (Grid 12) := box27788_5_gram4_run0Rows.map Grid.ofRows
private theorem box27788_5_gram4_run0_eq : (box27788_5_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_5_gram4_run0 := by decide +kernel

private theorem box27788_5_gram4_run : box27788_5_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_5_gram4_run0 :=
  box27788_5_gram4_run0_eq

private def box27788_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram4_run0 0 0 3 4 (125253412774622) false).map Grid.toRows)
private def box27788_5_gram4_left : Option (Grid 12) := box27788_5_gram4_leftRows.map Grid.ofRows
private theorem box27788_5_gram4_left_eq : splitChild? row27788Orientation.signs box27788_5_gram4_run0 0 0 3 4 (125253412774622) false = box27788_5_gram4_left := by decide +kernel

private def box27788_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram4_run0 0 0 3 4 (125253412774622) true).map Grid.toRows)
private def box27788_5_gram4_right : Option (Grid 12) := box27788_5_gram4_rightRows.map Grid.ofRows
private theorem box27788_5_gram4_right_eq : splitChild? row27788Orientation.signs box27788_5_gram4_run0 0 0 3 4 (125253412774622) true = box27788_5_gram4_right := by decide +kernel

private def box27788_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram4_left.bind (run row27788Orientation.signs 20 0xb2947094974292b7b294974292b7974292b7974292b797429240b281923192302130b19491433240))).map Grid.toRows)
private def box27788_5_gram5_run0 : Option (Grid 12) := box27788_5_gram5_run0Rows.map Grid.ofRows
private theorem box27788_5_gram5_run0_eq : (box27788_5_gram4_left.bind (run row27788Orientation.signs 20 0xb2947094974292b7b294974292b7974292b7974292b797429240b281923192302130b19491433240)) = box27788_5_gram5_run0 := by decide +kernel

private theorem box27788_5_gram5_run : box27788_5_gram4_left.bind (run row27788Orientation.signs 20 0xb2947094974292b7b294974292b7974292b7974292b797429240b281923192302130b19491433240) = box27788_5_gram5_run0 :=
  box27788_5_gram5_run0_eq

private def box27788_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram5_run0 0 0 4 8 (-65691819085688) false).map Grid.toRows)
private def box27788_5_gram5_left : Option (Grid 12) := box27788_5_gram5_leftRows.map Grid.ofRows
private theorem box27788_5_gram5_left_eq : splitChild? row27788Orientation.signs box27788_5_gram5_run0 0 0 4 8 (-65691819085688) false = box27788_5_gram5_left := by decide +kernel

private def box27788_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram5_run0 0 0 4 8 (-65691819085688) true).map Grid.toRows)
private def box27788_5_gram5_right : Option (Grid 12) := box27788_5_gram5_rightRows.map Grid.ofRows
private theorem box27788_5_gram5_right_eq : splitChild? row27788Orientation.signs box27788_5_gram5_run0 0 0 4 8 (-65691819085688) true = box27788_5_gram5_right := by decide +kernel

private def box27788_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram5_left.bind (run row27788Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27788_5_gram6_run0 : Option (Grid 12) := box27788_5_gram6_run0Rows.map Grid.ofRows
private theorem box27788_5_gram6_run0_eq : (box27788_5_gram5_left.bind (run row27788Orientation.signs 1 0xb072)) = box27788_5_gram6_run0 := by decide +kernel

private theorem box27788_5_gram6_run : box27788_5_gram5_left.bind (run row27788Orientation.signs 1 0xb072) = box27788_5_gram6_run0 :=
  box27788_5_gram6_run0_eq

private def box27788_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram6_run0 0 0 3 4 (84877869871878) false).map Grid.toRows)
private def box27788_5_gram6_left : Option (Grid 12) := box27788_5_gram6_leftRows.map Grid.ofRows
private theorem box27788_5_gram6_left_eq : splitChild? row27788Orientation.signs box27788_5_gram6_run0 0 0 3 4 (84877869871878) false = box27788_5_gram6_left := by decide +kernel

private def box27788_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram6_run0 0 0 3 4 (84877869871878) true).map Grid.toRows)
private def box27788_5_gram6_right : Option (Grid 12) := box27788_5_gram6_rightRows.map Grid.ofRows
private theorem box27788_5_gram6_right_eq : splitChild? row27788Orientation.signs box27788_5_gram6_run0 0 0 3 4 (84877869871878) true = box27788_5_gram6_right := by decide +kernel

private def box27788_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram6_left.bind (run row27788Orientation.signs 5 0x94b0b490b420b0944031))).map Grid.toRows)
private def box27788_5_gram7_run0 : Option (Grid 12) := box27788_5_gram7_run0Rows.map Grid.ofRows
private theorem box27788_5_gram7_run0_eq : (box27788_5_gram6_left.bind (run row27788Orientation.signs 5 0x94b0b490b420b0944031)) = box27788_5_gram7_run0 := by decide +kernel

private theorem box27788_5_gram7_run : box27788_5_gram6_left.bind (run row27788Orientation.signs 5 0x94b0b490b420b0944031) = box27788_5_gram7_run0 :=
  box27788_5_gram7_run0_eq

def box27788_5_gram7 : Tree 12 := .close 5 0x94b0b490b420b0944031
private theorem box27788_5_gram7_checked : box27788_5_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27788_5_gram7_run (by decide +kernel)

private def box27788_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram6_right.bind (run row27788Orientation.signs 4 0xb490b420b0944031))).map Grid.toRows)
private def box27788_5_gram8_run0 : Option (Grid 12) := box27788_5_gram8_run0Rows.map Grid.ofRows
private theorem box27788_5_gram8_run0_eq : (box27788_5_gram6_right.bind (run row27788Orientation.signs 4 0xb490b420b0944031)) = box27788_5_gram8_run0 := by decide +kernel

private theorem box27788_5_gram8_run : box27788_5_gram6_right.bind (run row27788Orientation.signs 4 0xb490b420b0944031) = box27788_5_gram8_run0 :=
  box27788_5_gram8_run0_eq

def box27788_5_gram8 : Tree 12 := .close 4 0xb490b420b0944031
private theorem box27788_5_gram8_checked : box27788_5_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27788_5_gram8_run (by decide +kernel)

def box27788_5_gram6 : Tree 12 := .split 1 0xb072 3 4 (84877869871878) box27788_5_gram7 box27788_5_gram8
private theorem box27788_5_gram6_checked : box27788_5_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27788_5_gram6_run box27788_5_gram6_left_eq box27788_5_gram6_right_eq box27788_5_gram7_checked box27788_5_gram8_checked

private def box27788_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram5_right.bind (run row27788Orientation.signs 4 0x431040b9b487b072))).map Grid.toRows)
private def box27788_5_gram9_run0 : Option (Grid 12) := box27788_5_gram9_run0Rows.map Grid.ofRows
private theorem box27788_5_gram9_run0_eq : (box27788_5_gram5_right.bind (run row27788Orientation.signs 4 0x431040b9b487b072)) = box27788_5_gram9_run0 := by decide +kernel

private theorem box27788_5_gram9_run : box27788_5_gram5_right.bind (run row27788Orientation.signs 4 0x431040b9b487b072) = box27788_5_gram9_run0 :=
  box27788_5_gram9_run0_eq

def box27788_5_gram9 : Tree 12 := .close 4 0x431040b9b487b072
private theorem box27788_5_gram9_checked : box27788_5_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27788_5_gram9_run (by decide +kernel)

def box27788_5_gram5 : Tree 12 := .split 20 0xb2947094974292b7b294974292b7974292b7974292b797429240b281923192302130b19491433240 4 8 (-65691819085688) box27788_5_gram6 box27788_5_gram9
private theorem box27788_5_gram5_checked : box27788_5_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27788_5_gram5_run box27788_5_gram5_left_eq box27788_5_gram5_right_eq box27788_5_gram6_checked box27788_5_gram9_checked

private theorem box27788_5_gram10_run : box27788_5_gram4_right.bind (run row27788Orientation.signs 0 0x0) = box27788_5_gram4_right :=
  run_from_zero row27788Orientation.signs 0 box27788_5_gram4_right

private def box27788_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram4_right 0 0 4 8 (-65691819085688) false).map Grid.toRows)
private def box27788_5_gram10_left : Option (Grid 12) := box27788_5_gram10_leftRows.map Grid.ofRows
private theorem box27788_5_gram10_left_eq : splitChild? row27788Orientation.signs box27788_5_gram4_right 0 0 4 8 (-65691819085688) false = box27788_5_gram10_left := by decide +kernel

private def box27788_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_5_gram4_right 0 0 4 8 (-65691819085688) true).map Grid.toRows)
private def box27788_5_gram10_right : Option (Grid 12) := box27788_5_gram10_rightRows.map Grid.ofRows
private theorem box27788_5_gram10_right_eq : splitChild? row27788Orientation.signs box27788_5_gram4_right 0 0 4 8 (-65691819085688) true = box27788_5_gram10_right := by decide +kernel

private def box27788_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram10_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381))).map Grid.toRows)
private def box27788_5_gram11_run0 : Option (Grid 12) := box27788_5_gram11_run0Rows.map Grid.ofRows
private theorem box27788_5_gram11_run0_eq : (box27788_5_gram10_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381)) = box27788_5_gram11_run0 := by decide +kernel

private theorem box27788_5_gram11_run : box27788_5_gram10_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381) = box27788_5_gram11_run0 :=
  box27788_5_gram11_run0_eq

def box27788_5_gram11 : Tree 12 := .close 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381
private theorem box27788_5_gram11_checked : box27788_5_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27788_5_gram11_run (by decide +kernel)

private def box27788_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_5_gram10_right.bind (run row27788Orientation.signs 14 0x8042803282414231403143212130321043b984a7b487a78421848274))).map Grid.toRows)
private def box27788_5_gram12_run0 : Option (Grid 12) := box27788_5_gram12_run0Rows.map Grid.ofRows
private theorem box27788_5_gram12_run0_eq : (box27788_5_gram10_right.bind (run row27788Orientation.signs 14 0x8042803282414231403143212130321043b984a7b487a78421848274)) = box27788_5_gram12_run0 := by decide +kernel

private theorem box27788_5_gram12_run : box27788_5_gram10_right.bind (run row27788Orientation.signs 14 0x8042803282414231403143212130321043b984a7b487a78421848274) = box27788_5_gram12_run0 :=
  box27788_5_gram12_run0_eq

def box27788_5_gram12 : Tree 12 := .close 14 0x8042803282414231403143212130321043b984a7b487a78421848274
private theorem box27788_5_gram12_checked : box27788_5_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_5_gram12_run (by decide +kernel)

def box27788_5_gram10 : Tree 12 := .split 0 0x0 4 8 (-65691819085688) box27788_5_gram11 box27788_5_gram12
private theorem box27788_5_gram10_checked : box27788_5_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27788_5_gram10_run box27788_5_gram10_left_eq box27788_5_gram10_right_eq box27788_5_gram11_checked box27788_5_gram12_checked

def box27788_5_gram4 : Tree 12 := .split 1 0xb487 3 4 (125253412774622) box27788_5_gram5 box27788_5_gram10
private theorem box27788_5_gram4_checked : box27788_5_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_5_gram4_run box27788_5_gram4_left_eq box27788_5_gram4_right_eq box27788_5_gram5_checked box27788_5_gram10_checked

def box27788_5_gram0 : Tree 12 := .split 6 0x3210b1838271439021303210 4 8 (-107875558778056) box27788_5_gram1 box27788_5_gram4
private theorem box27788_5_gram0_checked : box27788_5_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_5_start = true :=
  Tree.checkToFrom_split_eq box27788_5_gram0_run box27788_5_gram0_left_eq box27788_5_gram0_right_eq box27788_5_gram1_checked box27788_5_gram4_checked

def box27788_5 : CoherenceTree 12 := .box box27788_5_gram0

theorem box27788_5_checked : box27788_5.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27788_5_gram0)
    box27788_5_start_eq box27788_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
