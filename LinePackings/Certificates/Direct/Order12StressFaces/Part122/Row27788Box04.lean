module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27788_4_start : Option (Grid 12) := box27788_4_startRows.map Grid.ofRows
private theorem box27788_4_start_eq : (some (angleStart row27788Pattern row27788Cuts (205265626766245, 205635062673177))) = box27788_4_start := by decide +kernel

private def box27788_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130))).map Grid.toRows)
private def box27788_4_gram0_run0 : Option (Grid 12) := box27788_4_gram0_run0Rows.map Grid.ofRows
private theorem box27788_4_gram0_run0_eq : (box27788_4_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130)) = box27788_4_gram0_run0 := by decide +kernel

private theorem box27788_4_gram0_run : box27788_4_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130) = box27788_4_gram0_run0 :=
  box27788_4_gram0_run0_eq

private def box27788_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram0_run0 0 0 4 8 (-107723579366039) false).map Grid.toRows)
private def box27788_4_gram0_left : Option (Grid 12) := box27788_4_gram0_leftRows.map Grid.ofRows
private theorem box27788_4_gram0_left_eq : splitChild? row27788Orientation.signs box27788_4_gram0_run0 0 0 4 8 (-107723579366039) false = box27788_4_gram0_left := by decide +kernel

private def box27788_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram0_run0 0 0 4 8 (-107723579366039) true).map Grid.toRows)
private def box27788_4_gram0_right : Option (Grid 12) := box27788_4_gram0_rightRows.map Grid.ofRows
private theorem box27788_4_gram0_right_eq : splitChild? row27788Orientation.signs box27788_4_gram0_run0 0 0 4 8 (-107723579366039) true = box27788_4_gram0_right := by decide +kernel

private def box27788_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381))).map Grid.toRows)
private def box27788_4_gram1_run0 : Option (Grid 12) := box27788_4_gram1_run0Rows.map Grid.ofRows
private theorem box27788_4_gram1_run0_eq : (box27788_4_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381)) = box27788_4_gram1_run0 := by decide +kernel

private theorem box27788_4_gram1_run : box27788_4_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381) = box27788_4_gram1_run0 :=
  box27788_4_gram1_run0_eq

private def box27788_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram1_run0 0 0 3 4 (92607081303060) false).map Grid.toRows)
private def box27788_4_gram1_left : Option (Grid 12) := box27788_4_gram1_leftRows.map Grid.ofRows
private theorem box27788_4_gram1_left_eq : splitChild? row27788Orientation.signs box27788_4_gram1_run0 0 0 3 4 (92607081303060) false = box27788_4_gram1_left := by decide +kernel

private def box27788_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram1_run0 0 0 3 4 (92607081303060) true).map Grid.toRows)
private def box27788_4_gram1_right : Option (Grid 12) := box27788_4_gram1_rightRows.map Grid.ofRows
private theorem box27788_4_gram1_right_eq : splitChild? row27788Orientation.signs box27788_4_gram1_run0 0 0 3 4 (92607081303060) true = box27788_4_gram1_right := by decide +kernel

private def box27788_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram1_left.bind (run row27788Orientation.signs 32 0xb490b42040b9b094b0729042704240314390429092b7b29470949742b281827192408230213092b79742b28140314390924032402130b1949143923140313240))).map Grid.toRows)
private def box27788_4_gram2_run0 : Option (Grid 12) := box27788_4_gram2_run0Rows.map Grid.ofRows
private theorem box27788_4_gram2_run0_eq : (box27788_4_gram1_left.bind (run row27788Orientation.signs 32 0xb490b42040b9b094b0729042704240314390429092b7b29470949742b281827192408230213092b79742b28140314390924032402130b1949143923140313240)) = box27788_4_gram2_run0 := by decide +kernel

private theorem box27788_4_gram2_run : box27788_4_gram1_left.bind (run row27788Orientation.signs 32 0xb490b42040b9b094b0729042704240314390429092b7b29470949742b281827192408230213092b79742b28140314390924032402130b1949143923140313240) = box27788_4_gram2_run0 :=
  box27788_4_gram2_run0_eq

def box27788_4_gram2 : Tree 12 := .close 32 0xb490b42040b9b094b0729042704240314390429092b7b29470949742b281827192408230213092b79742b28140314390924032402130b1949143923140313240
private theorem box27788_4_gram2_checked : box27788_4_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27788_4_gram2_run (by decide +kernel)

private def box27788_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram1_right.bind (run row27788Orientation.signs 20 0x429092b7b2949742b28182714231213092b721439742b281924032402130b1949231423140313240))).map Grid.toRows)
private def box27788_4_gram3_run0 : Option (Grid 12) := box27788_4_gram3_run0Rows.map Grid.ofRows
private theorem box27788_4_gram3_run0_eq : (box27788_4_gram1_right.bind (run row27788Orientation.signs 20 0x429092b7b2949742b28182714231213092b721439742b281924032402130b1949231423140313240)) = box27788_4_gram3_run0 := by decide +kernel

private theorem box27788_4_gram3_run : box27788_4_gram1_right.bind (run row27788Orientation.signs 20 0x429092b7b2949742b28182714231213092b721439742b281924032402130b1949231423140313240) = box27788_4_gram3_run0 :=
  box27788_4_gram3_run0_eq

def box27788_4_gram3 : Tree 12 := .close 20 0x429092b7b2949742b28182714231213092b721439742b281924032402130b1949231423140313240
private theorem box27788_4_gram3_checked : box27788_4_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_4_gram3_run (by decide +kernel)

def box27788_4_gram1 : Tree 12 := .split 6 0x923021303240b49891434381 3 4 (92607081303060) box27788_4_gram2 box27788_4_gram3
private theorem box27788_4_gram1_checked : box27788_4_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_4_gram1_run box27788_4_gram1_left_eq box27788_4_gram1_right_eq box27788_4_gram2_checked box27788_4_gram3_checked

private def box27788_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274))).map Grid.toRows)
private def box27788_4_gram4_run0 : Option (Grid 12) := box27788_4_gram4_run0Rows.map Grid.ofRows
private theorem box27788_4_gram4_run0_eq : (box27788_4_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274)) = box27788_4_gram4_run0 := by decide +kernel

private theorem box27788_4_gram4_run : box27788_4_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274) = box27788_4_gram4_run0 :=
  box27788_4_gram4_run0_eq

private def box27788_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram4_run0 0 0 3 4 (124692501956672) false).map Grid.toRows)
private def box27788_4_gram4_left : Option (Grid 12) := box27788_4_gram4_leftRows.map Grid.ofRows
private theorem box27788_4_gram4_left_eq : splitChild? row27788Orientation.signs box27788_4_gram4_run0 0 0 3 4 (124692501956672) false = box27788_4_gram4_left := by decide +kernel

private def box27788_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram4_run0 0 0 3 4 (124692501956672) true).map Grid.toRows)
private def box27788_4_gram4_right : Option (Grid 12) := box27788_4_gram4_rightRows.map Grid.ofRows
private theorem box27788_4_gram4_right_eq : splitChild? row27788Orientation.signs box27788_4_gram4_run0 0 0 3 4 (124692501956672) true = box27788_4_gram4_right := by decide +kernel

private def box27788_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram4_left.bind (run row27788Orientation.signs 32 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132b4203210b2942194b094b0722130b420321092b7b2942194b0947094b072974292b7b2947094974292b7974292b797429240b281923192302130b19491433240))).map Grid.toRows)
private def box27788_4_gram5_run0 : Option (Grid 12) := box27788_4_gram5_run0Rows.map Grid.ofRows
private theorem box27788_4_gram5_run0_eq : (box27788_4_gram4_left.bind (run row27788Orientation.signs 32 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132b4203210b2942194b094b0722130b420321092b7b2942194b0947094b072974292b7b2947094974292b7974292b797429240b281923192302130b19491433240)) = box27788_4_gram5_run0 := by decide +kernel

private def box27788_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram5_run0.bind (run row27788Orientation.signs 14 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132))).map Grid.toRows)
private def box27788_4_gram5_run32 : Option (Grid 12) := box27788_4_gram5_run32Rows.map Grid.ofRows
private theorem box27788_4_gram5_run32_eq : (box27788_4_gram5_run0.bind (run row27788Orientation.signs 14 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132)) = box27788_4_gram5_run32 := by decide +kernel

private theorem box27788_4_gram5_run : box27788_4_gram4_left.bind (run row27788Orientation.signs 46 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132b4203210b2942194b094b0722130b420321092b7b2942194b0947094b072974292b7b2947094974292b7974292b797429240b281923192302130b19491433240) = box27788_4_gram5_run32 :=
  run_from_eq row27788Orientation.signs 32 14 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132b4203210b2942194b094b0722130b420321092b7b2942194b0947094b072974292b7b2947094974292b7974292b797429240b281923192302130b19491433240 box27788_4_gram5_run0_eq (box27788_4_gram5_run32_eq)

def box27788_4_gram5 : Tree 12 := .close 46 0x421042b940b921b7b194b182b07282712130b420b294b194b0949132b4203210b2942194b094b0722130b420321092b7b2942194b0947094b072974292b7b2947094974292b7974292b797429240b281923192302130b19491433240
private theorem box27788_4_gram5_checked : box27788_4_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_4_gram5_run (by decide +kernel)

private theorem box27788_4_gram6_run : box27788_4_gram4_right.bind (run row27788Orientation.signs 0 0x0) = box27788_4_gram4_right :=
  run_from_zero row27788Orientation.signs 0 box27788_4_gram4_right

private def box27788_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram4_right 0 0 4 8 (-65110777553257) false).map Grid.toRows)
private def box27788_4_gram6_left : Option (Grid 12) := box27788_4_gram6_leftRows.map Grid.ofRows
private theorem box27788_4_gram6_left_eq : splitChild? row27788Orientation.signs box27788_4_gram4_right 0 0 4 8 (-65110777553257) false = box27788_4_gram6_left := by decide +kernel

private def box27788_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_4_gram4_right 0 0 4 8 (-65110777553257) true).map Grid.toRows)
private def box27788_4_gram6_right : Option (Grid 12) := box27788_4_gram6_rightRows.map Grid.ofRows
private theorem box27788_4_gram6_right_eq : splitChild? row27788Orientation.signs box27788_4_gram4_right 0 0 4 8 (-65110777553257) true = box27788_4_gram6_right := by decide +kernel

private def box27788_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram6_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381))).map Grid.toRows)
private def box27788_4_gram7_run0 : Option (Grid 12) := box27788_4_gram7_run0Rows.map Grid.ofRows
private theorem box27788_4_gram7_run0_eq : (box27788_4_gram6_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381)) = box27788_4_gram7_run0 := by decide +kernel

private theorem box27788_4_gram7_run : box27788_4_gram6_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381) = box27788_4_gram7_run0 :=
  box27788_4_gram7_run0_eq

def box27788_4_gram7 : Tree 12 := .close 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381
private theorem box27788_4_gram7_checked : box27788_4_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27788_4_gram7_run (by decide +kernel)

private def box27788_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_4_gram6_right.bind (run row27788Orientation.signs 12 0x80328241324142312130321043b984a7b487a78421848274))).map Grid.toRows)
private def box27788_4_gram8_run0 : Option (Grid 12) := box27788_4_gram8_run0Rows.map Grid.ofRows
private theorem box27788_4_gram8_run0_eq : (box27788_4_gram6_right.bind (run row27788Orientation.signs 12 0x80328241324142312130321043b984a7b487a78421848274)) = box27788_4_gram8_run0 := by decide +kernel

private theorem box27788_4_gram8_run : box27788_4_gram6_right.bind (run row27788Orientation.signs 12 0x80328241324142312130321043b984a7b487a78421848274) = box27788_4_gram8_run0 :=
  box27788_4_gram8_run0_eq

def box27788_4_gram8 : Tree 12 := .close 12 0x80328241324142312130321043b984a7b487a78421848274
private theorem box27788_4_gram8_checked : box27788_4_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27788_4_gram8_run (by decide +kernel)

def box27788_4_gram6 : Tree 12 := .split 0 0x0 4 8 (-65110777553257) box27788_4_gram7 box27788_4_gram8
private theorem box27788_4_gram6_checked : box27788_4_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27788_4_gram6_run box27788_4_gram6_left_eq box27788_4_gram6_right_eq box27788_4_gram7_checked box27788_4_gram8_checked

def box27788_4_gram4 : Tree 12 := .split 2 0xb4878274 3 4 (124692501956672) box27788_4_gram5 box27788_4_gram6
private theorem box27788_4_gram4_checked : box27788_4_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_4_gram4_run box27788_4_gram4_left_eq box27788_4_gram4_right_eq box27788_4_gram5_checked box27788_4_gram6_checked

def box27788_4_gram0 : Tree 12 := .split 5 0x21303210b18343902130 4 8 (-107723579366039) box27788_4_gram1 box27788_4_gram4
private theorem box27788_4_gram0_checked : box27788_4_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_4_start = true :=
  Tree.checkToFrom_split_eq box27788_4_gram0_run box27788_4_gram0_left_eq box27788_4_gram0_right_eq box27788_4_gram1_checked box27788_4_gram4_checked

def box27788_4 : CoherenceTree 12 := .box box27788_4_gram0

theorem box27788_4_checked : box27788_4.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27788_4_gram0)
    box27788_4_start_eq box27788_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
