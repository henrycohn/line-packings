module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box11157_0_start : Option (Grid 12) := box11157_0_startRows.map Grid.ofRows
private theorem box11157_0_start_eq : (some (angleStart row11157Pattern row11157Cuts (203787883138514, 204526754952379))) = box11157_0_start := by decide +kernel

private def box11157_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_0_start.bind (run row11157Orientation.signs 8 0x937595a891a7a19795baa7b984a9b9a8))).map Grid.toRows)
private def box11157_0_gram0_run0 : Option (Grid 12) := box11157_0_gram0_run0Rows.map Grid.ofRows
private theorem box11157_0_gram0_run0_eq : (box11157_0_start.bind (run row11157Orientation.signs 8 0x937595a891a7a19795baa7b984a9b9a8)) = box11157_0_gram0_run0 := by decide +kernel

private theorem box11157_0_gram0_run : box11157_0_start.bind (run row11157Orientation.signs 8 0x937595a891a7a19795baa7b984a9b9a8) = box11157_0_gram0_run0 :=
  box11157_0_gram0_run0_eq

private def box11157_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_0_gram0_run0 0 0 4 8 (98104332298916) false).map Grid.toRows)
private def box11157_0_gram0_left : Option (Grid 12) := box11157_0_gram0_leftRows.map Grid.ofRows
private theorem box11157_0_gram0_left_eq : splitChild? row11157Orientation.signs box11157_0_gram0_run0 0 0 4 8 (98104332298916) false = box11157_0_gram0_left := by decide +kernel

private def box11157_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_0_gram0_run0 0 0 4 8 (98104332298916) true).map Grid.toRows)
private def box11157_0_gram0_right : Option (Grid 12) := box11157_0_gram0_rightRows.map Grid.ofRows
private theorem box11157_0_gram0_right_eq : splitChild? row11157Orientation.signs box11157_0_gram0_run0 0 0 4 8 (98104332298916) true = box11157_0_gram0_right := by decide +kernel

private theorem box11157_0_gram1_run : box11157_0_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_0_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_0_gram0_left

private def box11157_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_0_gram0_left 0 0 4 8 (55857105186413) false).map Grid.toRows)
private def box11157_0_gram1_left : Option (Grid 12) := box11157_0_gram1_leftRows.map Grid.ofRows
private theorem box11157_0_gram1_left_eq : splitChild? row11157Orientation.signs box11157_0_gram0_left 0 0 4 8 (55857105186413) false = box11157_0_gram1_left := by decide +kernel

private def box11157_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_0_gram0_left 0 0 4 8 (55857105186413) true).map Grid.toRows)
private def box11157_0_gram1_right : Option (Grid 12) := box11157_0_gram1_rightRows.map Grid.ofRows
private theorem box11157_0_gram1_right_eq : splitChild? row11157Orientation.signs box11157_0_gram0_left 0 0 4 8 (55857105186413) true = box11157_0_gram1_right := by decide +kernel

private def box11157_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_0_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_0_gram2_run0 : Option (Grid 12) := box11157_0_gram2_run0Rows.map Grid.ofRows
private theorem box11157_0_gram2_run0_eq : (box11157_0_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_0_gram2_run0 := by decide +kernel

private theorem box11157_0_gram2_run : box11157_0_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_0_gram2_run0 :=
  box11157_0_gram2_run0_eq

def box11157_0_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_0_gram2_checked : box11157_0_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_0_gram2_run (by decide +kernel)

private def box11157_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_0_gram1_right.bind (run row11157Orientation.signs 8 0xb5a454bab4a884b5b4a5b48554a85498))).map Grid.toRows)
private def box11157_0_gram3_run0 : Option (Grid 12) := box11157_0_gram3_run0Rows.map Grid.ofRows
private theorem box11157_0_gram3_run0_eq : (box11157_0_gram1_right.bind (run row11157Orientation.signs 8 0xb5a454bab4a884b5b4a5b48554a85498)) = box11157_0_gram3_run0 := by decide +kernel

private theorem box11157_0_gram3_run : box11157_0_gram1_right.bind (run row11157Orientation.signs 8 0xb5a454bab4a884b5b4a5b48554a85498) = box11157_0_gram3_run0 :=
  box11157_0_gram3_run0_eq

def box11157_0_gram3 : Tree 12 := .close 8 0xb5a454bab4a884b5b4a5b48554a85498
private theorem box11157_0_gram3_checked : box11157_0_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11157_0_gram3_run (by decide +kernel)

def box11157_0_gram1 : Tree 12 := .split 0 0x0 4 8 (55857105186413) box11157_0_gram2 box11157_0_gram3
private theorem box11157_0_gram1_checked : box11157_0_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_0_gram1_run box11157_0_gram1_left_eq box11157_0_gram1_right_eq box11157_0_gram2_checked box11157_0_gram3_checked

private def box11157_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_0_gram0_right.bind (run row11157Orientation.signs 18 0x504350424351403154a85197849654868694918443816571439851a78496518686948194))).map Grid.toRows)
private def box11157_0_gram4_run0 : Option (Grid 12) := box11157_0_gram4_run0Rows.map Grid.ofRows
private theorem box11157_0_gram4_run0_eq : (box11157_0_gram0_right.bind (run row11157Orientation.signs 18 0x504350424351403154a85197849654868694918443816571439851a78496518686948194)) = box11157_0_gram4_run0 := by decide +kernel

private theorem box11157_0_gram4_run : box11157_0_gram0_right.bind (run row11157Orientation.signs 18 0x504350424351403154a85197849654868694918443816571439851a78496518686948194) = box11157_0_gram4_run0 :=
  box11157_0_gram4_run0_eq

def box11157_0_gram4 : Tree 12 := .close 18 0x504350424351403154a85197849654868694918443816571439851a78496518686948194
private theorem box11157_0_gram4_checked : box11157_0_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_0_gram4_run (by decide +kernel)

def box11157_0_gram0 : Tree 12 := .split 8 0x937595a891a7a19795baa7b984a9b9a8 4 8 (98104332298916) box11157_0_gram1 box11157_0_gram4
private theorem box11157_0_gram0_checked : box11157_0_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_0_start = true :=
  Tree.checkToFrom_split_eq box11157_0_gram0_run box11157_0_gram0_left_eq box11157_0_gram0_right_eq box11157_0_gram1_checked box11157_0_gram4_checked

def box11157_0 : CoherenceTree 12 := .box box11157_0_gram0

theorem box11157_0_checked : box11157_0.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box11157_0_gram0)
    box11157_0_start_eq box11157_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
