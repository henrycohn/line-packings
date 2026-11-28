module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box21924_2_start : Option (Grid 12) := box21924_2_startRows.map Grid.ofRows
private theorem box21924_2_start_eq : (some (angleStart row21924Pattern row21924Cuts (206004498580110, 206743370393976))) = box21924_2_start := by decide +kernel

private def box21924_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_2_start.bind (run row21924Orientation.signs 6 0x857171a4a1842153a1878531))).map Grid.toRows)
private def box21924_2_gram0_run0 : Option (Grid 12) := box21924_2_gram0_run0Rows.map Grid.ofRows
private theorem box21924_2_gram0_run0_eq : (box21924_2_start.bind (run row21924Orientation.signs 6 0x857171a4a1842153a1878531)) = box21924_2_gram0_run0 := by decide +kernel

private theorem box21924_2_gram0_run : box21924_2_start.bind (run row21924Orientation.signs 6 0x857171a4a1842153a1878531) = box21924_2_gram0_run0 :=
  box21924_2_gram0_run0_eq

private def box21924_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_2_gram0_run0 0 0 3 4 (113779947723124) false).map Grid.toRows)
private def box21924_2_gram0_left : Option (Grid 12) := box21924_2_gram0_leftRows.map Grid.ofRows
private theorem box21924_2_gram0_left_eq : splitChild? row21924Orientation.signs box21924_2_gram0_run0 0 0 3 4 (113779947723124) false = box21924_2_gram0_left := by decide +kernel

private def box21924_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_2_gram0_run0 0 0 3 4 (113779947723124) true).map Grid.toRows)
private def box21924_2_gram0_right : Option (Grid 12) := box21924_2_gram0_rightRows.map Grid.ofRows
private theorem box21924_2_gram0_right_eq : splitChild? row21924Orientation.signs box21924_2_gram0_run0 0 0 3 4 (113779947723124) true = box21924_2_gram0_right := by decide +kernel

private def box21924_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_2_gram0_left.bind (run row21924Orientation.signs 8 0x54838574548385434351548785415431))).map Grid.toRows)
private def box21924_2_gram1_run0 : Option (Grid 12) := box21924_2_gram1_run0Rows.map Grid.ofRows
private theorem box21924_2_gram1_run0_eq : (box21924_2_gram0_left.bind (run row21924Orientation.signs 8 0x54838574548385434351548785415431)) = box21924_2_gram1_run0 := by decide +kernel

private theorem box21924_2_gram1_run : box21924_2_gram0_left.bind (run row21924Orientation.signs 8 0x54838574548385434351548785415431) = box21924_2_gram1_run0 :=
  box21924_2_gram1_run0_eq

def box21924_2_gram1 : Tree 12 := .close 8 0x54838574548385434351548785415431
private theorem box21924_2_gram1_checked : box21924_2_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21924_2_gram1_run (by decide +kernel)

private def box21924_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_2_gram0_right.bind (run row21924Orientation.signs 16 0x3210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21924_2_gram2_run0 : Option (Grid 12) := box21924_2_gram2_run0Rows.map Grid.ofRows
private theorem box21924_2_gram2_run0_eq : (box21924_2_gram0_right.bind (run row21924Orientation.signs 16 0x3210215321303210215321303210215321303210215321303210215321303210)) = box21924_2_gram2_run0 := by decide +kernel

private theorem box21924_2_gram2_run : box21924_2_gram0_right.bind (run row21924Orientation.signs 16 0x3210215321303210215321303210215321303210215321303210215321303210) = box21924_2_gram2_run0 :=
  box21924_2_gram2_run0_eq

private def box21924_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_2_gram2_run0 0 0 3 4 (145328642819527) false).map Grid.toRows)
private def box21924_2_gram2_left : Option (Grid 12) := box21924_2_gram2_leftRows.map Grid.ofRows
private theorem box21924_2_gram2_left_eq : splitChild? row21924Orientation.signs box21924_2_gram2_run0 0 0 3 4 (145328642819527) false = box21924_2_gram2_left := by decide +kernel

private def box21924_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_2_gram2_run0 0 0 3 4 (145328642819527) true).map Grid.toRows)
private def box21924_2_gram2_right : Option (Grid 12) := box21924_2_gram2_rightRows.map Grid.ofRows
private theorem box21924_2_gram2_right_eq : splitChild? row21924Orientation.signs box21924_2_gram2_run0 0 0 3 4 (145328642819527) true = box21924_2_gram2_right := by decide +kernel

private def box21924_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_2_gram2_left.bind (run row21924Orientation.signs 28 0xa3b9b3757532a94073a8a0439460a3b9b37560a27532a94073a8a043a3b99460a940b37560a2753294607384a084a0438043a341a0414031))).map Grid.toRows)
private def box21924_2_gram3_run0 : Option (Grid 12) := box21924_2_gram3_run0Rows.map Grid.ofRows
private theorem box21924_2_gram3_run0_eq : (box21924_2_gram2_left.bind (run row21924Orientation.signs 28 0xa3b9b3757532a94073a8a0439460a3b9b37560a27532a94073a8a043a3b99460a940b37560a2753294607384a084a0438043a341a0414031)) = box21924_2_gram3_run0 := by decide +kernel

private theorem box21924_2_gram3_run : box21924_2_gram2_left.bind (run row21924Orientation.signs 28 0xa3b9b3757532a94073a8a0439460a3b9b37560a27532a94073a8a043a3b99460a940b37560a2753294607384a084a0438043a341a0414031) = box21924_2_gram3_run0 :=
  box21924_2_gram3_run0_eq

def box21924_2_gram3 : Tree 12 := .close 28 0xa3b9b3757532a94073a8a0439460a3b9b37560a27532a94073a8a043a3b99460a940b37560a2753294607384a084a0438043a341a0414031
private theorem box21924_2_gram3_checked : box21924_2_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box21924_2_gram3_run (by decide +kernel)

private def box21924_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_2_gram2_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_2_gram4_run0 : Option (Grid 12) := box21924_2_gram4_run0Rows.map Grid.ofRows
private theorem box21924_2_gram4_run0_eq : (box21924_2_gram2_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_2_gram4_run0 := by decide +kernel

private theorem box21924_2_gram4_run : box21924_2_gram2_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_2_gram4_run0 :=
  box21924_2_gram4_run0_eq

def box21924_2_gram4 : Tree 12 := .close 1 0x8043
private theorem box21924_2_gram4_checked : box21924_2_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box21924_2_gram4_run (by decide +kernel)

def box21924_2_gram2 : Tree 12 := .split 16 0x3210215321303210215321303210215321303210215321303210215321303210 3 4 (145328642819527) box21924_2_gram3 box21924_2_gram4
private theorem box21924_2_gram2_checked : box21924_2_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_2_gram2_run box21924_2_gram2_left_eq box21924_2_gram2_right_eq box21924_2_gram3_checked box21924_2_gram4_checked

def box21924_2_gram0 : Tree 12 := .split 6 0x857171a4a1842153a1878531 3 4 (113779947723124) box21924_2_gram1 box21924_2_gram2
private theorem box21924_2_gram0_checked : box21924_2_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_2_start = true :=
  Tree.checkToFrom_split_eq box21924_2_gram0_run box21924_2_gram0_left_eq box21924_2_gram0_right_eq box21924_2_gram1_checked box21924_2_gram2_checked

def box21924_2 : CoherenceTree 12 := .box box21924_2_gram0

theorem box21924_2_checked : box21924_2.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box21924_2_gram0)
    box21924_2_start_eq box21924_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
