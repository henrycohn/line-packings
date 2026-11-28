module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19942 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19942_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19942Pattern row19942Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box19942_12_start : Option (Grid 12) := box19942_12_startRows.map Grid.ofRows
private theorem box19942_12_start_eq : (some (angleStart row19942Pattern row19942Cuts (208221114021707, 208590549928640))) = box19942_12_start := by decide +kernel

private def box19942_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_12_start.bind (run row19942Orientation.signs 32 0x2153536260523210215353625021213032102153536221303210215353623210215353623210215321303210215321303210215365b2213032102153213032102153213032102153213032106375215321303210))).map Grid.toRows)
private def box19942_12_gram0_run0 : Option (Grid 12) := box19942_12_gram0_run0Rows.map Grid.ofRows
private theorem box19942_12_gram0_run0_eq : (box19942_12_start.bind (run row19942Orientation.signs 32 0x2153536260523210215353625021213032102153536221303210215353623210215353623210215321303210215321303210215365b2213032102153213032102153213032102153213032106375215321303210)) = box19942_12_gram0_run0 := by decide +kernel

private def box19942_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_12_gram0_run0.bind (run row19942Orientation.signs 10 0x2153536260523210215353625021213032102153))).map Grid.toRows)
private def box19942_12_gram0_run32 : Option (Grid 12) := box19942_12_gram0_run32Rows.map Grid.ofRows
private theorem box19942_12_gram0_run32_eq : (box19942_12_gram0_run0.bind (run row19942Orientation.signs 10 0x2153536260523210215353625021213032102153)) = box19942_12_gram0_run32 := by decide +kernel

private theorem box19942_12_gram0_run : box19942_12_start.bind (run row19942Orientation.signs 42 0x2153536260523210215353625021213032102153536221303210215353623210215353623210215321303210215321303210215365b2213032102153213032102153213032102153213032106375215321303210) = box19942_12_gram0_run32 :=
  run_from_eq row19942Orientation.signs 32 10 0x2153536260523210215353625021213032102153536221303210215353623210215353623210215321303210215321303210215365b2213032102153213032102153213032102153213032106375215321303210 box19942_12_gram0_run0_eq (box19942_12_gram0_run32_eq)

private def box19942_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_12_gram0_run32 0 0 3 11 (-131919912123289) false).map Grid.toRows)
private def box19942_12_gram0_left : Option (Grid 12) := box19942_12_gram0_leftRows.map Grid.ofRows
private theorem box19942_12_gram0_left_eq : splitChild? row19942Orientation.signs box19942_12_gram0_run32 0 0 3 11 (-131919912123289) false = box19942_12_gram0_left := by decide +kernel

private def box19942_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_12_gram0_run32 0 0 3 11 (-131919912123289) true).map Grid.toRows)
private def box19942_12_gram0_right : Option (Grid 12) := box19942_12_gram0_rightRows.map Grid.ofRows
private theorem box19942_12_gram0_right_eq : splitChild? row19942Orientation.signs box19942_12_gram0_run32 0 0 3 11 (-131919912123289) true = box19942_12_gram0_right := by decide +kernel

private def box19942_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_12_gram0_left.bind (run row19942Orientation.signs 6 0x536265325321213063203210))).map Grid.toRows)
private def box19942_12_gram1_run0 : Option (Grid 12) := box19942_12_gram1_run0Rows.map Grid.ofRows
private theorem box19942_12_gram1_run0_eq : (box19942_12_gram0_left.bind (run row19942Orientation.signs 6 0x536265325321213063203210)) = box19942_12_gram1_run0 := by decide +kernel

private theorem box19942_12_gram1_run : box19942_12_gram0_left.bind (run row19942Orientation.signs 6 0x536265325321213063203210) = box19942_12_gram1_run0 :=
  box19942_12_gram1_run0_eq

def box19942_12_gram1 : Tree 12 := .close 6 0x536265325321213063203210
private theorem box19942_12_gram1_checked : box19942_12_gram1.checkToFrom row19942Orientation.signs (fun _ => false) box19942_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box19942_12_gram1_run (by decide +kernel)

private def box19942_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_12_gram0_right.bind (run row19942Orientation.signs 6 0x536265325321213063203210))).map Grid.toRows)
private def box19942_12_gram2_run0 : Option (Grid 12) := box19942_12_gram2_run0Rows.map Grid.ofRows
private theorem box19942_12_gram2_run0_eq : (box19942_12_gram0_right.bind (run row19942Orientation.signs 6 0x536265325321213063203210)) = box19942_12_gram2_run0 := by decide +kernel

private theorem box19942_12_gram2_run : box19942_12_gram0_right.bind (run row19942Orientation.signs 6 0x536265325321213063203210) = box19942_12_gram2_run0 :=
  box19942_12_gram2_run0_eq

def box19942_12_gram2 : Tree 12 := .close 6 0x536265325321213063203210
private theorem box19942_12_gram2_checked : box19942_12_gram2.checkToFrom row19942Orientation.signs (fun _ => false) box19942_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box19942_12_gram2_run (by decide +kernel)

def box19942_12_gram0 : Tree 12 := .split 42 0x2153536260523210215353625021213032102153536221303210215353623210215353623210215321303210215321303210215365b2213032102153213032102153213032102153213032106375215321303210 3 11 (-131919912123289) box19942_12_gram1 box19942_12_gram2
private theorem box19942_12_gram0_checked : box19942_12_gram0.checkToFrom row19942Orientation.signs (fun _ => false) box19942_12_start = true :=
  Tree.checkToFrom_split_eq box19942_12_gram0_run box19942_12_gram0_left_eq box19942_12_gram0_right_eq box19942_12_gram1_checked box19942_12_gram2_checked

def box19942_12 : CoherenceTree 12 := .box box19942_12_gram0

theorem box19942_12_checked : box19942_12.withAngles row19942Pattern row19942Orientation.signs row19942Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19942Pattern) (s := row19942Orientation.signs) (cuts := row19942Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19942_12_gram0)
    box19942_12_start_eq box19942_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
