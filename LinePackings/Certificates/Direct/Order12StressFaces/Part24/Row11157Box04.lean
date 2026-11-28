module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11157_4_start : Option (Grid 12) := box11157_4_startRows.map Grid.ofRows
private theorem box11157_4_start_eq : (some (angleStart row11157Pattern row11157Cuts (206004498580110, 206373934487043))) = box11157_4_start := by decide +kernel

private def box11157_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_4_start.bind (run row11157Orientation.signs 5 0x937595a895ba84a9a385))).map Grid.toRows)
private def box11157_4_gram0_run0 : Option (Grid 12) := box11157_4_gram0_run0Rows.map Grid.ofRows
private theorem box11157_4_gram0_run0_eq : (box11157_4_start.bind (run row11157Orientation.signs 5 0x937595a895ba84a9a385)) = box11157_4_gram0_run0 := by decide +kernel

private theorem box11157_4_gram0_run : box11157_4_start.bind (run row11157Orientation.signs 5 0x937595a895ba84a9a385) = box11157_4_gram0_run0 :=
  box11157_4_gram0_run0_eq

private def box11157_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_4_gram0_run0 0 0 4 8 (97678721363548) false).map Grid.toRows)
private def box11157_4_gram0_left : Option (Grid 12) := box11157_4_gram0_leftRows.map Grid.ofRows
private theorem box11157_4_gram0_left_eq : splitChild? row11157Orientation.signs box11157_4_gram0_run0 0 0 4 8 (97678721363548) false = box11157_4_gram0_left := by decide +kernel

private def box11157_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_4_gram0_run0 0 0 4 8 (97678721363548) true).map Grid.toRows)
private def box11157_4_gram0_right : Option (Grid 12) := box11157_4_gram0_rightRows.map Grid.ofRows
private theorem box11157_4_gram0_right_eq : splitChild? row11157Orientation.signs box11157_4_gram0_run0 0 0 4 8 (97678721363548) true = box11157_4_gram0_right := by decide +kernel

private theorem box11157_4_gram1_run : box11157_4_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_4_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_4_gram0_left

private def box11157_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_4_gram0_left 0 0 4 8 (58871414724763) false).map Grid.toRows)
private def box11157_4_gram1_left : Option (Grid 12) := box11157_4_gram1_leftRows.map Grid.ofRows
private theorem box11157_4_gram1_left_eq : splitChild? row11157Orientation.signs box11157_4_gram0_left 0 0 4 8 (58871414724763) false = box11157_4_gram1_left := by decide +kernel

private def box11157_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_4_gram0_left 0 0 4 8 (58871414724763) true).map Grid.toRows)
private def box11157_4_gram1_right : Option (Grid 12) := box11157_4_gram1_rightRows.map Grid.ofRows
private theorem box11157_4_gram1_right_eq : splitChild? row11157Orientation.signs box11157_4_gram0_left 0 0 4 8 (58871414724763) true = box11157_4_gram1_right := by decide +kernel

private def box11157_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_4_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_4_gram2_run0 : Option (Grid 12) := box11157_4_gram2_run0Rows.map Grid.ofRows
private theorem box11157_4_gram2_run0_eq : (box11157_4_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_4_gram2_run0 := by decide +kernel

private theorem box11157_4_gram2_run : box11157_4_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_4_gram2_run0 :=
  box11157_4_gram2_run0_eq

def box11157_4_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_4_gram2_checked : box11157_4_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_4_gram2_run (by decide +kernel)

private def box11157_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_4_gram1_right.bind (run row11157Orientation.signs 10 0xb4a884b5b4a554bab4a884b5b4a5b48554a85498))).map Grid.toRows)
private def box11157_4_gram3_run0 : Option (Grid 12) := box11157_4_gram3_run0Rows.map Grid.ofRows
private theorem box11157_4_gram3_run0_eq : (box11157_4_gram1_right.bind (run row11157Orientation.signs 10 0xb4a884b5b4a554bab4a884b5b4a5b48554a85498)) = box11157_4_gram3_run0 := by decide +kernel

private theorem box11157_4_gram3_run : box11157_4_gram1_right.bind (run row11157Orientation.signs 10 0xb4a884b5b4a554bab4a884b5b4a5b48554a85498) = box11157_4_gram3_run0 :=
  box11157_4_gram3_run0_eq

def box11157_4_gram3 : Tree 12 := .close 10 0xb4a884b5b4a554bab4a884b5b4a5b48554a85498
private theorem box11157_4_gram3_checked : box11157_4_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11157_4_gram3_run (by decide +kernel)

def box11157_4_gram1 : Tree 12 := .split 0 0x0 4 8 (58871414724763) box11157_4_gram2 box11157_4_gram3
private theorem box11157_4_gram1_checked : box11157_4_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_4_gram1_run box11157_4_gram1_left_eq box11157_4_gram1_right_eq box11157_4_gram2_checked box11157_4_gram3_checked

private def box11157_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_4_gram0_right.bind (run row11157Orientation.signs 32 0xb097b0a5a08590859075a08490845084a054805470545042904140314310b9a895a854a88496438663758694a98465844031431063a85498849686944031439884968694))).map Grid.toRows)
private def box11157_4_gram4_run0 : Option (Grid 12) := box11157_4_gram4_run0Rows.map Grid.ofRows
private theorem box11157_4_gram4_run0_eq : (box11157_4_gram0_right.bind (run row11157Orientation.signs 32 0xb097b0a5a08590859075a08490845084a054805470545042904140314310b9a895a854a88496438663758694a98465844031431063a85498849686944031439884968694)) = box11157_4_gram4_run0 := by decide +kernel

private def box11157_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_4_gram4_run0.bind (run row11157Orientation.signs 2 0xb097b0a5))).map Grid.toRows)
private def box11157_4_gram4_run32 : Option (Grid 12) := box11157_4_gram4_run32Rows.map Grid.ofRows
private theorem box11157_4_gram4_run32_eq : (box11157_4_gram4_run0.bind (run row11157Orientation.signs 2 0xb097b0a5)) = box11157_4_gram4_run32 := by decide +kernel

private theorem box11157_4_gram4_run : box11157_4_gram0_right.bind (run row11157Orientation.signs 34 0xb097b0a5a08590859075a08490845084a054805470545042904140314310b9a895a854a88496438663758694a98465844031431063a85498849686944031439884968694) = box11157_4_gram4_run32 :=
  run_from_eq row11157Orientation.signs 32 2 0xb097b0a5a08590859075a08490845084a054805470545042904140314310b9a895a854a88496438663758694a98465844031431063a85498849686944031439884968694 box11157_4_gram4_run0_eq (box11157_4_gram4_run32_eq)

def box11157_4_gram4 : Tree 12 := .close 34 0xb097b0a5a08590859075a08490845084a054805470545042904140314310b9a895a854a88496438663758694a98465844031431063a85498849686944031439884968694
private theorem box11157_4_gram4_checked : box11157_4_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_4_gram4_run (by decide +kernel)

def box11157_4_gram0 : Tree 12 := .split 5 0x937595a895ba84a9a385 4 8 (97678721363548) box11157_4_gram1 box11157_4_gram4
private theorem box11157_4_gram0_checked : box11157_4_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_4_start = true :=
  Tree.checkToFrom_split_eq box11157_4_gram0_run box11157_4_gram0_left_eq box11157_4_gram0_right_eq box11157_4_gram1_checked box11157_4_gram4_checked

def box11157_4 : CoherenceTree 12 := .box box11157_4_gram0

theorem box11157_4_checked : box11157_4.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11157_4_gram0)
    box11157_4_start_eq box11157_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
