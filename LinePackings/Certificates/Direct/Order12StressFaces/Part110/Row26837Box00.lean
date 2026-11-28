module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box26837_0_start : Option (Grid 12) := box26837_0_startRows.map Grid.ofRows
private theorem box26837_0_start_eq : (some (angleStart row26837Pattern row26837Cuts (203787883138514, 204526754952379))) = box26837_0_start := by decide +kernel

private def box26837_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_0_start.bind (run row26837Orientation.signs 20 0x92533210213032102130321021303210504190312130321091545491915390438043804185312130))).map Grid.toRows)
private def box26837_0_gram0_run0 : Option (Grid 12) := box26837_0_gram0_run0Rows.map Grid.ofRows
private theorem box26837_0_gram0_run0_eq : (box26837_0_start.bind (run row26837Orientation.signs 20 0x92533210213032102130321021303210504190312130321091545491915390438043804185312130)) = box26837_0_gram0_run0 := by decide +kernel

private theorem box26837_0_gram0_run : box26837_0_start.bind (run row26837Orientation.signs 20 0x92533210213032102130321021303210504190312130321091545491915390438043804185312130) = box26837_0_gram0_run0 :=
  box26837_0_gram0_run0_eq

private def box26837_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_0_gram0_run0 0 0 0 6 (109068316513144) false).map Grid.toRows)
private def box26837_0_gram0_left : Option (Grid 12) := box26837_0_gram0_leftRows.map Grid.ofRows
private theorem box26837_0_gram0_left_eq : splitChild? row26837Orientation.signs box26837_0_gram0_run0 0 0 0 6 (109068316513144) false = box26837_0_gram0_left := by decide +kernel

private def box26837_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_0_gram0_run0 0 0 0 6 (109068316513144) true).map Grid.toRows)
private def box26837_0_gram0_right : Option (Grid 12) := box26837_0_gram0_rightRows.map Grid.ofRows
private theorem box26837_0_gram0_right_eq : splitChild? row26837Orientation.signs box26837_0_gram0_run0 0 0 0 6 (109068316513144) true = box26837_0_gram0_right := by decide +kernel

private def box26837_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_0_gram0_left.bind (run row26837Orientation.signs 10 0x9084986490626051648086406410509390626180))).map Grid.toRows)
private def box26837_0_gram1_run0 : Option (Grid 12) := box26837_0_gram1_run0Rows.map Grid.ofRows
private theorem box26837_0_gram1_run0_eq : (box26837_0_gram0_left.bind (run row26837Orientation.signs 10 0x9084986490626051648086406410509390626180)) = box26837_0_gram1_run0 := by decide +kernel

private theorem box26837_0_gram1_run : box26837_0_gram0_left.bind (run row26837Orientation.signs 10 0x9084986490626051648086406410509390626180) = box26837_0_gram1_run0 :=
  box26837_0_gram1_run0_eq

def box26837_0_gram1 : Tree 12 := .close 10 0x9084986490626051648086406410509390626180
private theorem box26837_0_gram1_checked : box26837_0_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box26837_0_gram1_run (by decide +kernel)

private def box26837_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_0_gram0_right.bind (run row26837Orientation.signs 21 0x954054105094906292819081218082305410509882969854915485105410509891849840851050939062))).map Grid.toRows)
private def box26837_0_gram2_run0 : Option (Grid 12) := box26837_0_gram2_run0Rows.map Grid.ofRows
private theorem box26837_0_gram2_run0_eq : (box26837_0_gram0_right.bind (run row26837Orientation.signs 21 0x954054105094906292819081218082305410509882969854915485105410509891849840851050939062)) = box26837_0_gram2_run0 := by decide +kernel

private theorem box26837_0_gram2_run : box26837_0_gram0_right.bind (run row26837Orientation.signs 21 0x954054105094906292819081218082305410509882969854915485105410509891849840851050939062) = box26837_0_gram2_run0 :=
  box26837_0_gram2_run0_eq

def box26837_0_gram2 : Tree 12 := .close 21 0x954054105094906292819081218082305410509882969854915485105410509891849840851050939062
private theorem box26837_0_gram2_checked : box26837_0_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box26837_0_gram2_run (by decide +kernel)

def box26837_0_gram0 : Tree 12 := .split 20 0x92533210213032102130321021303210504190312130321091545491915390438043804185312130 0 6 (109068316513144) box26837_0_gram1 box26837_0_gram2
private theorem box26837_0_gram0_checked : box26837_0_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_0_start = true :=
  Tree.checkToFrom_split_eq box26837_0_gram0_run box26837_0_gram0_left_eq box26837_0_gram0_right_eq box26837_0_gram1_checked box26837_0_gram2_checked

def box26837_0 : CoherenceTree 12 := .box box26837_0_gram0

theorem box26837_0_checked : box26837_0.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box26837_0_gram0)
    box26837_0_start_eq box26837_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
