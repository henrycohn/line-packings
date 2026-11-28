module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19793_2_start : Option (Grid 12) := box19793_2_startRows.map Grid.ofRows
private theorem box19793_2_start_eq : (some (angleStart row19793Pattern row19793Cuts (204526754952379, 204896190859312))) = box19793_2_start := by decide +kernel

private def box19793_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_2_start.bind (run row19793Orientation.signs 25 0x2153605265715021618021306120321081b32153605260325021213032107253215321303210215321303210215321303210))).map Grid.toRows)
private def box19793_2_gram0_run0 : Option (Grid 12) := box19793_2_gram0_run0Rows.map Grid.ofRows
private theorem box19793_2_gram0_run0_eq : (box19793_2_start.bind (run row19793Orientation.signs 25 0x2153605265715021618021306120321081b32153605260325021213032107253215321303210215321303210215321303210)) = box19793_2_gram0_run0 := by decide +kernel

private theorem box19793_2_gram0_run : box19793_2_start.bind (run row19793Orientation.signs 25 0x2153605265715021618021306120321081b32153605260325021213032107253215321303210215321303210215321303210) = box19793_2_gram0_run0 :=
  box19793_2_gram0_run0_eq

private def box19793_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_2_gram0_run0 0 0 3 6 (104363973777072) false).map Grid.toRows)
private def box19793_2_gram0_left : Option (Grid 12) := box19793_2_gram0_leftRows.map Grid.ofRows
private theorem box19793_2_gram0_left_eq : splitChild? row19793Orientation.signs box19793_2_gram0_run0 0 0 3 6 (104363973777072) false = box19793_2_gram0_left := by decide +kernel

private def box19793_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_2_gram0_run0 0 0 3 6 (104363973777072) true).map Grid.toRows)
private def box19793_2_gram0_right : Option (Grid 12) := box19793_2_gram0_rightRows.map Grid.ofRows
private theorem box19793_2_gram0_right_eq : splitChild? row19793Orientation.signs box19793_2_gram0_run0 0 0 3 6 (104363973777072) true = box19793_2_gram0_right := by decide +kernel

private def box19793_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_2_gram0_left.bind (run row19793Orientation.signs 6 0xb2656532a132603232108273))).map Grid.toRows)
private def box19793_2_gram1_run0 : Option (Grid 12) := box19793_2_gram1_run0Rows.map Grid.ofRows
private theorem box19793_2_gram1_run0_eq : (box19793_2_gram0_left.bind (run row19793Orientation.signs 6 0xb2656532a132603232108273)) = box19793_2_gram1_run0 := by decide +kernel

private theorem box19793_2_gram1_run : box19793_2_gram0_left.bind (run row19793Orientation.signs 6 0xb2656532a132603232108273) = box19793_2_gram1_run0 :=
  box19793_2_gram1_run0_eq

private def box19793_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_2_gram1_run0 0 0 0 6 (114416006393298) false).map Grid.toRows)
private def box19793_2_gram1_left : Option (Grid 12) := box19793_2_gram1_leftRows.map Grid.ofRows
private theorem box19793_2_gram1_left_eq : splitChild? row19793Orientation.signs box19793_2_gram1_run0 0 0 0 6 (114416006393298) false = box19793_2_gram1_left := by decide +kernel

private def box19793_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_2_gram1_run0 0 0 0 6 (114416006393298) true).map Grid.toRows)
private def box19793_2_gram1_right : Option (Grid 12) := box19793_2_gram1_rightRows.map Grid.ofRows
private theorem box19793_2_gram1_right_eq : splitChild? row19793Orientation.signs box19793_2_gram1_run0 0 0 0 6 (114416006393298) true = box19793_2_gram1_right := by decide +kernel

private def box19793_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_2_gram1_left.bind (run row19793Orientation.signs 25 0x5362325153212180812082b58563b2818561613082b56375b265816585636153215365328561635161308263615363516130))).map Grid.toRows)
private def box19793_2_gram2_run0 : Option (Grid 12) := box19793_2_gram2_run0Rows.map Grid.ofRows
private theorem box19793_2_gram2_run0_eq : (box19793_2_gram1_left.bind (run row19793Orientation.signs 25 0x5362325153212180812082b58563b2818561613082b56375b265816585636153215365328561635161308263615363516130)) = box19793_2_gram2_run0 := by decide +kernel

private theorem box19793_2_gram2_run : box19793_2_gram1_left.bind (run row19793Orientation.signs 25 0x5362325153212180812082b58563b2818561613082b56375b265816585636153215365328561635161308263615363516130) = box19793_2_gram2_run0 :=
  box19793_2_gram2_run0_eq

def box19793_2_gram2 : Tree 12 := .close 25 0x5362325153212180812082b58563b2818561613082b56375b265816585636153215365328561635161308263615363516130
private theorem box19793_2_gram2_checked : box19793_2_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_2_gram2_run (by decide +kernel)

private theorem box19793_2_gram3_run : box19793_2_gram1_right.bind (run row19793Orientation.signs 0 0x0) = box19793_2_gram1_right :=
  run_from_zero row19793Orientation.signs 0 box19793_2_gram1_right

private def box19793_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_2_gram1_right 0 0 3 6 (62695535749608) false).map Grid.toRows)
private def box19793_2_gram3_left : Option (Grid 12) := box19793_2_gram3_leftRows.map Grid.ofRows
private theorem box19793_2_gram3_left_eq : splitChild? row19793Orientation.signs box19793_2_gram1_right 0 0 3 6 (62695535749608) false = box19793_2_gram3_left := by decide +kernel

private def box19793_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_2_gram1_right 0 0 3 6 (62695535749608) true).map Grid.toRows)
private def box19793_2_gram3_right : Option (Grid 12) := box19793_2_gram3_rightRows.map Grid.ofRows
private theorem box19793_2_gram3_right_eq : splitChild? row19793Orientation.signs box19793_2_gram1_right 0 0 3 6 (62695535749608) true = box19793_2_gram3_right := by decide +kernel

private def box19793_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_2_gram3_left.bind (run row19793Orientation.signs 18 0x10a77083a082806282b1a051502121808120821082b5b265a86385638163706361536532))).map Grid.toRows)
private def box19793_2_gram4_run0 : Option (Grid 12) := box19793_2_gram4_run0Rows.map Grid.ofRows
private theorem box19793_2_gram4_run0_eq : (box19793_2_gram3_left.bind (run row19793Orientation.signs 18 0x10a77083a082806282b1a051502121808120821082b5b265a86385638163706361536532)) = box19793_2_gram4_run0 := by decide +kernel

private theorem box19793_2_gram4_run : box19793_2_gram3_left.bind (run row19793Orientation.signs 18 0x10a77083a082806282b1a051502121808120821082b5b265a86385638163706361536532) = box19793_2_gram4_run0 :=
  box19793_2_gram4_run0_eq

def box19793_2_gram4 : Tree 12 := .close 18 0x10a77083a082806282b1a051502121808120821082b5b265a86385638163706361536532
private theorem box19793_2_gram4_checked : box19793_2_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_2_gram4_run (by decide +kernel)

private def box19793_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_2_gram3_right.bind (run row19793Orientation.signs 11 0xb281213081208210321082b585638163615321535362))).map Grid.toRows)
private def box19793_2_gram5_run0 : Option (Grid 12) := box19793_2_gram5_run0Rows.map Grid.ofRows
private theorem box19793_2_gram5_run0_eq : (box19793_2_gram3_right.bind (run row19793Orientation.signs 11 0xb281213081208210321082b585638163615321535362)) = box19793_2_gram5_run0 := by decide +kernel

private theorem box19793_2_gram5_run : box19793_2_gram3_right.bind (run row19793Orientation.signs 11 0xb281213081208210321082b585638163615321535362) = box19793_2_gram5_run0 :=
  box19793_2_gram5_run0_eq

def box19793_2_gram5 : Tree 12 := .close 11 0xb281213081208210321082b585638163615321535362
private theorem box19793_2_gram5_checked : box19793_2_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_2_gram5_run (by decide +kernel)

def box19793_2_gram3 : Tree 12 := .split 0 0x0 3 6 (62695535749608) box19793_2_gram4 box19793_2_gram5
private theorem box19793_2_gram3_checked : box19793_2_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_2_gram3_run box19793_2_gram3_left_eq box19793_2_gram3_right_eq box19793_2_gram4_checked box19793_2_gram5_checked

def box19793_2_gram1 : Tree 12 := .split 6 0xb2656532a132603232108273 0 6 (114416006393298) box19793_2_gram2 box19793_2_gram3
private theorem box19793_2_gram1_checked : box19793_2_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_2_gram1_run box19793_2_gram1_left_eq box19793_2_gram1_right_eq box19793_2_gram2_checked box19793_2_gram3_checked

private def box19793_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_2_gram0_right.bind (run row19793Orientation.signs 14 0x60526532536160516531612032106153215353626532603263203210))).map Grid.toRows)
private def box19793_2_gram6_run0 : Option (Grid 12) := box19793_2_gram6_run0Rows.map Grid.ofRows
private theorem box19793_2_gram6_run0_eq : (box19793_2_gram0_right.bind (run row19793Orientation.signs 14 0x60526532536160516531612032106153215353626532603263203210)) = box19793_2_gram6_run0 := by decide +kernel

private theorem box19793_2_gram6_run : box19793_2_gram0_right.bind (run row19793Orientation.signs 14 0x60526532536160516531612032106153215353626532603263203210) = box19793_2_gram6_run0 :=
  box19793_2_gram6_run0_eq

def box19793_2_gram6 : Tree 12 := .close 14 0x60526532536160516531612032106153215353626532603263203210
private theorem box19793_2_gram6_checked : box19793_2_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_2_gram6_run (by decide +kernel)

def box19793_2_gram0 : Tree 12 := .split 25 0x2153605265715021618021306120321081b32153605260325021213032107253215321303210215321303210215321303210 3 6 (104363973777072) box19793_2_gram1 box19793_2_gram6
private theorem box19793_2_gram0_checked : box19793_2_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_2_start = true :=
  Tree.checkToFrom_split_eq box19793_2_gram0_run box19793_2_gram0_left_eq box19793_2_gram0_right_eq box19793_2_gram1_checked box19793_2_gram6_checked

def box19793_2 : CoherenceTree 12 := .box box19793_2_gram0

theorem box19793_2_checked : box19793_2.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19793_2_gram0)
    box19793_2_start_eq box19793_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
