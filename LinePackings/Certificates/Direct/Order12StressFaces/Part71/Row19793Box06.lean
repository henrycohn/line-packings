module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19793_6_start : Option (Grid 12) := box19793_6_startRows.map Grid.ofRows
private theorem box19793_6_start_eq : (some (angleStart row19793Pattern row19793Cuts (206004498580110, 206373934487043))) = box19793_6_start := by decide +kernel

private def box19793_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_start.bind (run row19793Orientation.signs 18 0x605260325021213032102153321072532153213032102153213032106375215321303210))).map Grid.toRows)
private def box19793_6_gram0_run0 : Option (Grid 12) := box19793_6_gram0_run0Rows.map Grid.ofRows
private theorem box19793_6_gram0_run0_eq : (box19793_6_start.bind (run row19793Orientation.signs 18 0x605260325021213032102153321072532153213032102153213032106375215321303210)) = box19793_6_gram0_run0 := by decide +kernel

private theorem box19793_6_gram0_run : box19793_6_start.bind (run row19793Orientation.signs 18 0x605260325021213032102153321072532153213032102153213032106375215321303210) = box19793_6_gram0_run0 :=
  box19793_6_gram0_run0_eq

private def box19793_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_6_gram0_run0 0 0 3 6 (110318987303464) false).map Grid.toRows)
private def box19793_6_gram0_left : Option (Grid 12) := box19793_6_gram0_leftRows.map Grid.ofRows
private theorem box19793_6_gram0_left_eq : splitChild? row19793Orientation.signs box19793_6_gram0_run0 0 0 3 6 (110318987303464) false = box19793_6_gram0_left := by decide +kernel

private def box19793_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_6_gram0_run0 0 0 3 6 (110318987303464) true).map Grid.toRows)
private def box19793_6_gram0_right : Option (Grid 12) := box19793_6_gram0_rightRows.map Grid.ofRows
private theorem box19793_6_gram0_right_eq : splitChild? row19793Orientation.signs box19793_6_gram0_run0 0 0 3 6 (110318987303464) true = box19793_6_gram0_right := by decide +kernel

private def box19793_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram0_left.bind (run row19793Orientation.signs 13 0x603232108165215361526532b251213032108273215321303210))).map Grid.toRows)
private def box19793_6_gram1_run0 : Option (Grid 12) := box19793_6_gram1_run0Rows.map Grid.ofRows
private theorem box19793_6_gram1_run0_eq : (box19793_6_gram0_left.bind (run row19793Orientation.signs 13 0x603232108165215361526532b251213032108273215321303210)) = box19793_6_gram1_run0 := by decide +kernel

private theorem box19793_6_gram1_run : box19793_6_gram0_left.bind (run row19793Orientation.signs 13 0x603232108165215361526532b251213032108273215321303210) = box19793_6_gram1_run0 :=
  box19793_6_gram1_run0_eq

private def box19793_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_6_gram1_run0 0 0 0 6 (117864357160335) false).map Grid.toRows)
private def box19793_6_gram1_left : Option (Grid 12) := box19793_6_gram1_leftRows.map Grid.ofRows
private theorem box19793_6_gram1_left_eq : splitChild? row19793Orientation.signs box19793_6_gram1_run0 0 0 0 6 (117864357160335) false = box19793_6_gram1_left := by decide +kernel

private def box19793_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_6_gram1_run0 0 0 0 6 (117864357160335) true).map Grid.toRows)
private def box19793_6_gram1_right : Option (Grid 12) := box19793_6_gram1_rightRows.map Grid.ofRows
private theorem box19793_6_gram1_right_eq : splitChild? row19793Orientation.signs box19793_6_gram1_run0 0 0 0 6 (117864357160335) true = box19793_6_gram1_right := by decide +kernel

private def box19793_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram1_left.bind (run row19793Orientation.signs 32 0x532121808120328682b5637585638063215353626532b2818561536163512180536061308210321082b56375b26561532153653260325361635121806130321082b56375b265816585636153215365328561536163516130615363516130))).map Grid.toRows)
private def box19793_6_gram2_run0 : Option (Grid 12) := box19793_6_gram2_run0Rows.map Grid.ofRows
private theorem box19793_6_gram2_run0_eq : (box19793_6_gram1_left.bind (run row19793Orientation.signs 32 0x532121808120328682b5637585638063215353626532b2818561536163512180536061308210321082b56375b26561532153653260325361635121806130321082b56375b265816585636153215365328561536163516130615363516130)) = box19793_6_gram2_run0 := by decide +kernel

private def box19793_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram2_run0.bind (run row19793Orientation.signs 15 0x532121808120328682b5637585638063215353626532b281856153616351))).map Grid.toRows)
private def box19793_6_gram2_run32 : Option (Grid 12) := box19793_6_gram2_run32Rows.map Grid.ofRows
private theorem box19793_6_gram2_run32_eq : (box19793_6_gram2_run0.bind (run row19793Orientation.signs 15 0x532121808120328682b5637585638063215353626532b281856153616351)) = box19793_6_gram2_run32 := by decide +kernel

private theorem box19793_6_gram2_run : box19793_6_gram1_left.bind (run row19793Orientation.signs 47 0x532121808120328682b5637585638063215353626532b2818561536163512180536061308210321082b56375b26561532153653260325361635121806130321082b56375b265816585636153215365328561536163516130615363516130) = box19793_6_gram2_run32 :=
  run_from_eq row19793Orientation.signs 32 15 0x532121808120328682b5637585638063215353626532b2818561536163512180536061308210321082b56375b26561532153653260325361635121806130321082b56375b265816585636153215365328561536163516130615363516130 box19793_6_gram2_run0_eq (box19793_6_gram2_run32_eq)

def box19793_6_gram2 : Tree 12 := .close 47 0x532121808120328682b5637585638063215353626532b2818561536163512180536061308210321082b56375b26561532153653260325361635121806130321082b56375b265816585636153215365328561536163516130615363516130
private theorem box19793_6_gram2_checked : box19793_6_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_6_gram2_run (by decide +kernel)

private def box19793_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram1_right.bind (run row19793Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19793_6_gram3_run0 : Option (Grid 12) := box19793_6_gram3_run0Rows.map Grid.ofRows
private theorem box19793_6_gram3_run0_eq : (box19793_6_gram1_right.bind (run row19793Orientation.signs 1 0x5062)) = box19793_6_gram3_run0 := by decide +kernel

private theorem box19793_6_gram3_run : box19793_6_gram1_right.bind (run row19793Orientation.signs 1 0x5062) = box19793_6_gram3_run0 :=
  box19793_6_gram3_run0_eq

private def box19793_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_6_gram3_run0 0 0 3 6 (69503215996151) false).map Grid.toRows)
private def box19793_6_gram3_left : Option (Grid 12) := box19793_6_gram3_leftRows.map Grid.ofRows
private theorem box19793_6_gram3_left_eq : splitChild? row19793Orientation.signs box19793_6_gram3_run0 0 0 3 6 (69503215996151) false = box19793_6_gram3_left := by decide +kernel

private def box19793_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_6_gram3_run0 0 0 3 6 (69503215996151) true).map Grid.toRows)
private def box19793_6_gram3_right : Option (Grid 12) := box19793_6_gram3_rightRows.map Grid.ofRows
private theorem box19793_6_gram3_right_eq : splitChild? row19793Orientation.signs box19793_6_gram3_run0 0 0 3 6 (69503215996151) true = box19793_6_gram3_right := by decide +kernel

private def box19793_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram3_left.bind (run row19793Orientation.signs 17 0x5362325153212180536082b56052b2815021218082b5b26585638263816361536532))).map Grid.toRows)
private def box19793_6_gram4_run0 : Option (Grid 12) := box19793_6_gram4_run0Rows.map Grid.ofRows
private theorem box19793_6_gram4_run0_eq : (box19793_6_gram3_left.bind (run row19793Orientation.signs 17 0x5362325153212180536082b56052b2815021218082b5b26585638263816361536532)) = box19793_6_gram4_run0 := by decide +kernel

private theorem box19793_6_gram4_run : box19793_6_gram3_left.bind (run row19793Orientation.signs 17 0x5362325153212180536082b56052b2815021218082b5b26585638263816361536532) = box19793_6_gram4_run0 :=
  box19793_6_gram4_run0_eq

def box19793_6_gram4 : Tree 12 := .close 17 0x5362325153212180536082b56052b2815021218082b5b26585638263816361536532
private theorem box19793_6_gram4_checked : box19793_6_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_6_gram4_run (by decide +kernel)

private def box19793_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram3_right.bind (run row19793Orientation.signs 12 0x82b1b281b25121308210321082b585638163615321535362))).map Grid.toRows)
private def box19793_6_gram5_run0 : Option (Grid 12) := box19793_6_gram5_run0Rows.map Grid.ofRows
private theorem box19793_6_gram5_run0_eq : (box19793_6_gram3_right.bind (run row19793Orientation.signs 12 0x82b1b281b25121308210321082b585638163615321535362)) = box19793_6_gram5_run0 := by decide +kernel

private theorem box19793_6_gram5_run : box19793_6_gram3_right.bind (run row19793Orientation.signs 12 0x82b1b281b25121308210321082b585638163615321535362) = box19793_6_gram5_run0 :=
  box19793_6_gram5_run0_eq

def box19793_6_gram5 : Tree 12 := .close 12 0x82b1b281b25121308210321082b585638163615321535362
private theorem box19793_6_gram5_checked : box19793_6_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_6_gram5_run (by decide +kernel)

def box19793_6_gram3 : Tree 12 := .split 1 0x5062 3 6 (69503215996151) box19793_6_gram4 box19793_6_gram5
private theorem box19793_6_gram3_checked : box19793_6_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_6_gram3_run box19793_6_gram3_left_eq box19793_6_gram3_right_eq box19793_6_gram4_checked box19793_6_gram5_checked

def box19793_6_gram1 : Tree 12 := .split 13 0x603232108165215361526532b251213032108273215321303210 0 6 (117864357160335) box19793_6_gram2 box19793_6_gram3
private theorem box19793_6_gram1_checked : box19793_6_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_6_gram1_run box19793_6_gram1_left_eq box19793_6_gram1_right_eq box19793_6_gram2_checked box19793_6_gram3_checked

private def box19793_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_6_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210))).map Grid.toRows)
private def box19793_6_gram6_run0 : Option (Grid 12) := box19793_6_gram6_run0Rows.map Grid.ofRows
private theorem box19793_6_gram6_run0_eq : (box19793_6_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210)) = box19793_6_gram6_run0 := by decide +kernel

private theorem box19793_6_gram6_run : box19793_6_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210) = box19793_6_gram6_run0 :=
  box19793_6_gram6_run0_eq

def box19793_6_gram6 : Tree 12 := .close 17 0x60526532536160516531503150212130612032106153215353626032653161203210
private theorem box19793_6_gram6_checked : box19793_6_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_6_gram6_run (by decide +kernel)

def box19793_6_gram0 : Tree 12 := .split 18 0x605260325021213032102153321072532153213032102153213032106375215321303210 3 6 (110318987303464) box19793_6_gram1 box19793_6_gram6
private theorem box19793_6_gram0_checked : box19793_6_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_6_start = true :=
  Tree.checkToFrom_split_eq box19793_6_gram0_run box19793_6_gram0_left_eq box19793_6_gram0_right_eq box19793_6_gram1_checked box19793_6_gram6_checked

def box19793_6 : CoherenceTree 12 := .box box19793_6_gram0

theorem box19793_6_checked : box19793_6.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19793_6_gram0)
    box19793_6_start_eq box19793_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
