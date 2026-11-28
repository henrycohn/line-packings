module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27788_3_start : Option (Grid 12) := box27788_3_startRows.map Grid.ofRows
private theorem box27788_3_start_eq : (some (angleStart row27788Pattern row27788Cuts (204896190859312, 205265626766245))) = box27788_3_start := by decide +kernel

private def box27788_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_start.bind (run row27788Orientation.signs 4 0x3210439021303210))).map Grid.toRows)
private def box27788_3_gram0_run0 : Option (Grid 12) := box27788_3_gram0_run0Rows.map Grid.ofRows
private theorem box27788_3_gram0_run0_eq : (box27788_3_start.bind (run row27788Orientation.signs 4 0x3210439021303210)) = box27788_3_gram0_run0 := by decide +kernel

private theorem box27788_3_gram0_run : box27788_3_start.bind (run row27788Orientation.signs 4 0x3210439021303210) = box27788_3_gram0_run0 :=
  box27788_3_gram0_run0_eq

private def box27788_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram0_run0 0 0 4 8 (-107565805108925) false).map Grid.toRows)
private def box27788_3_gram0_left : Option (Grid 12) := box27788_3_gram0_leftRows.map Grid.ofRows
private theorem box27788_3_gram0_left_eq : splitChild? row27788Orientation.signs box27788_3_gram0_run0 0 0 4 8 (-107565805108925) false = box27788_3_gram0_left := by decide +kernel

private def box27788_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram0_run0 0 0 4 8 (-107565805108925) true).map Grid.toRows)
private def box27788_3_gram0_right : Option (Grid 12) := box27788_3_gram0_rightRows.map Grid.ofRows
private theorem box27788_3_gram0_right_eq : splitChild? row27788Orientation.signs box27788_3_gram0_run0 0 0 4 8 (-107565805108925) true = box27788_3_gram0_right := by decide +kernel

private def box27788_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram0_left.bind (run row27788Orientation.signs 7 0x4321923021303240b49891434381))).map Grid.toRows)
private def box27788_3_gram1_run0 : Option (Grid 12) := box27788_3_gram1_run0Rows.map Grid.ofRows
private theorem box27788_3_gram1_run0_eq : (box27788_3_gram0_left.bind (run row27788Orientation.signs 7 0x4321923021303240b49891434381)) = box27788_3_gram1_run0 := by decide +kernel

private theorem box27788_3_gram1_run : box27788_3_gram0_left.bind (run row27788Orientation.signs 7 0x4321923021303240b49891434381) = box27788_3_gram1_run0 :=
  box27788_3_gram1_run0_eq

private def box27788_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram1_run0 0 0 3 4 (91475542473206) false).map Grid.toRows)
private def box27788_3_gram1_left : Option (Grid 12) := box27788_3_gram1_leftRows.map Grid.ofRows
private theorem box27788_3_gram1_left_eq : splitChild? row27788Orientation.signs box27788_3_gram1_run0 0 0 3 4 (91475542473206) false = box27788_3_gram1_left := by decide +kernel

private def box27788_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram1_run0 0 0 3 4 (91475542473206) true).map Grid.toRows)
private def box27788_3_gram1_right : Option (Grid 12) := box27788_3_gram1_rightRows.map Grid.ofRows
private theorem box27788_3_gram1_right_eq : splitChild? row27788Orientation.signs box27788_3_gram1_run0 0 0 3 4 (91475542473206) true = box27788_3_gram1_right := by decide +kernel

private def box27788_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram1_left.bind (run row27788Orientation.signs 19 0x429092b797429042429092b79742b2818271213092b79742b28192403240b194914392314031))).map Grid.toRows)
private def box27788_3_gram2_run0 : Option (Grid 12) := box27788_3_gram2_run0Rows.map Grid.ofRows
private theorem box27788_3_gram2_run0_eq : (box27788_3_gram1_left.bind (run row27788Orientation.signs 19 0x429092b797429042429092b79742b2818271213092b79742b28192403240b194914392314031)) = box27788_3_gram2_run0 := by decide +kernel

private theorem box27788_3_gram2_run : box27788_3_gram1_left.bind (run row27788Orientation.signs 19 0x429092b797429042429092b79742b2818271213092b79742b28192403240b194914392314031) = box27788_3_gram2_run0 :=
  box27788_3_gram2_run0_eq

def box27788_3_gram2 : Tree 12 := .close 19 0x429092b797429042429092b79742b2818271213092b79742b28192403240b194914392314031
private theorem box27788_3_gram2_checked : box27788_3_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27788_3_gram2_run (by decide +kernel)

private def box27788_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram1_right.bind (run row27788Orientation.signs 27 0x42b992b7b493b473b37297427342b28182714231924032402130b398b1948273b1739843914373424231403143213240213040313240))).map Grid.toRows)
private def box27788_3_gram3_run0 : Option (Grid 12) := box27788_3_gram3_run0Rows.map Grid.ofRows
private theorem box27788_3_gram3_run0_eq : (box27788_3_gram1_right.bind (run row27788Orientation.signs 27 0x42b992b7b493b473b37297427342b28182714231924032402130b398b1948273b1739843914373424231403143213240213040313240)) = box27788_3_gram3_run0 := by decide +kernel

private theorem box27788_3_gram3_run : box27788_3_gram1_right.bind (run row27788Orientation.signs 27 0x42b992b7b493b473b37297427342b28182714231924032402130b398b1948273b1739843914373424231403143213240213040313240) = box27788_3_gram3_run0 :=
  box27788_3_gram3_run0_eq

def box27788_3_gram3 : Tree 12 := .close 27 0x42b992b7b493b473b37297427342b28182714231924032402130b398b1948273b1739843914373424231403143213240213040313240
private theorem box27788_3_gram3_checked : box27788_3_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_3_gram3_run (by decide +kernel)

def box27788_3_gram1 : Tree 12 := .split 7 0x4321923021303240b49891434381 3 4 (91475542473206) box27788_3_gram2 box27788_3_gram3
private theorem box27788_3_gram1_checked : box27788_3_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_3_gram1_run box27788_3_gram1_left_eq box27788_3_gram1_right_eq box27788_3_gram2_checked box27788_3_gram3_checked

private def box27788_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274))).map Grid.toRows)
private def box27788_3_gram4_run0 : Option (Grid 12) := box27788_3_gram4_run0Rows.map Grid.ofRows
private theorem box27788_3_gram4_run0_eq : (box27788_3_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274)) = box27788_3_gram4_run0 := by decide +kernel

private theorem box27788_3_gram4_run : box27788_3_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274) = box27788_3_gram4_run0 :=
  box27788_3_gram4_run0_eq

private def box27788_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram4_run0 0 0 3 4 (124132867808171) false).map Grid.toRows)
private def box27788_3_gram4_left : Option (Grid 12) := box27788_3_gram4_leftRows.map Grid.ofRows
private theorem box27788_3_gram4_left_eq : splitChild? row27788Orientation.signs box27788_3_gram4_run0 0 0 3 4 (124132867808171) false = box27788_3_gram4_left := by decide +kernel

private def box27788_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram4_run0 0 0 3 4 (124132867808171) true).map Grid.toRows)
private def box27788_3_gram4_right : Option (Grid 12) := box27788_3_gram4_rightRows.map Grid.ofRows
private theorem box27788_3_gram4_right_eq : splitChild? row27788Orientation.signs box27788_3_gram4_run0 0 0 3 4 (124132867808171) true = box27788_3_gram4_right := by decide +kernel

private def box27788_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram4_left.bind (run row27788Orientation.signs 22 0x40b9b07290427042429092b7b294974292b7b2947094974292b797429240b281923192302130b19491433240))).map Grid.toRows)
private def box27788_3_gram5_run0 : Option (Grid 12) := box27788_3_gram5_run0Rows.map Grid.ofRows
private theorem box27788_3_gram5_run0_eq : (box27788_3_gram4_left.bind (run row27788Orientation.signs 22 0x40b9b07290427042429092b7b294974292b7b2947094974292b797429240b281923192302130b19491433240)) = box27788_3_gram5_run0 := by decide +kernel

private theorem box27788_3_gram5_run : box27788_3_gram4_left.bind (run row27788Orientation.signs 22 0x40b9b07290427042429092b7b294974292b7b2947094974292b797429240b281923192302130b19491433240) = box27788_3_gram5_run0 :=
  box27788_3_gram5_run0_eq

def box27788_3_gram5 : Tree 12 := .close 22 0x40b9b07290427042429092b7b294974292b7b2947094974292b797429240b281923192302130b19491433240
private theorem box27788_3_gram5_checked : box27788_3_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_3_gram5_run (by decide +kernel)

private theorem box27788_3_gram6_run : box27788_3_gram4_right.bind (run row27788Orientation.signs 0 0x0) = box27788_3_gram4_right :=
  run_from_zero row27788Orientation.signs 0 box27788_3_gram4_right

private def box27788_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram4_right 0 0 4 8 (-64528162742345) false).map Grid.toRows)
private def box27788_3_gram6_left : Option (Grid 12) := box27788_3_gram6_leftRows.map Grid.ofRows
private theorem box27788_3_gram6_left_eq : splitChild? row27788Orientation.signs box27788_3_gram4_right 0 0 4 8 (-64528162742345) false = box27788_3_gram6_left := by decide +kernel

private def box27788_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_3_gram4_right 0 0 4 8 (-64528162742345) true).map Grid.toRows)
private def box27788_3_gram6_right : Option (Grid 12) := box27788_3_gram6_rightRows.map Grid.ofRows
private theorem box27788_3_gram6_right_eq : splitChild? row27788Orientation.signs box27788_3_gram4_right 0 0 4 8 (-64528162742345) true = box27788_3_gram6_right := by decide +kernel

private def box27788_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram6_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381))).map Grid.toRows)
private def box27788_3_gram7_run0 : Option (Grid 12) := box27788_3_gram7_run0Rows.map Grid.ofRows
private theorem box27788_3_gram7_run0_eq : (box27788_3_gram6_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381)) = box27788_3_gram7_run0 := by decide +kernel

private theorem box27788_3_gram7_run : box27788_3_gram6_left.bind (run row27788Orientation.signs 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381) = box27788_3_gram7_run0 :=
  box27788_3_gram7_run0_eq

def box27788_3_gram7 : Tree 12 := .close 17 0x40b9b0727042b281423170312130b173734232403210b19491402140403191434381
private theorem box27788_3_gram7_checked : box27788_3_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27788_3_gram7_run (by decide +kernel)

private def box27788_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_3_gram6_right.bind (run row27788Orientation.signs 12 0x32818241324142312130321043b984a7b487a78421848274))).map Grid.toRows)
private def box27788_3_gram8_run0 : Option (Grid 12) := box27788_3_gram8_run0Rows.map Grid.ofRows
private theorem box27788_3_gram8_run0_eq : (box27788_3_gram6_right.bind (run row27788Orientation.signs 12 0x32818241324142312130321043b984a7b487a78421848274)) = box27788_3_gram8_run0 := by decide +kernel

private theorem box27788_3_gram8_run : box27788_3_gram6_right.bind (run row27788Orientation.signs 12 0x32818241324142312130321043b984a7b487a78421848274) = box27788_3_gram8_run0 :=
  box27788_3_gram8_run0_eq

def box27788_3_gram8 : Tree 12 := .close 12 0x32818241324142312130321043b984a7b487a78421848274
private theorem box27788_3_gram8_checked : box27788_3_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27788_3_gram8_run (by decide +kernel)

def box27788_3_gram6 : Tree 12 := .split 0 0x0 4 8 (-64528162742345) box27788_3_gram7 box27788_3_gram8
private theorem box27788_3_gram6_checked : box27788_3_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27788_3_gram6_run box27788_3_gram6_left_eq box27788_3_gram6_right_eq box27788_3_gram7_checked box27788_3_gram8_checked

def box27788_3_gram4 : Tree 12 := .split 2 0xb4878274 3 4 (124132867808171) box27788_3_gram5 box27788_3_gram6
private theorem box27788_3_gram4_checked : box27788_3_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_3_gram4_run box27788_3_gram4_left_eq box27788_3_gram4_right_eq box27788_3_gram5_checked box27788_3_gram6_checked

def box27788_3_gram0 : Tree 12 := .split 4 0x3210439021303210 4 8 (-107565805108925) box27788_3_gram1 box27788_3_gram4
private theorem box27788_3_gram0_checked : box27788_3_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_3_start = true :=
  Tree.checkToFrom_split_eq box27788_3_gram0_run box27788_3_gram0_left_eq box27788_3_gram0_right_eq box27788_3_gram1_checked box27788_3_gram4_checked

def box27788_3 : CoherenceTree 12 := .box box27788_3_gram0

theorem box27788_3_checked : box27788_3.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27788_3_gram0)
    box27788_3_start_eq box27788_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
