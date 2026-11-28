module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19793_4_start : Option (Grid 12) := box19793_4_startRows.map Grid.ofRows
private theorem box19793_4_start_eq : (some (angleStart row19793Pattern row19793Cuts (205265626766245, 205635062673177))) = box19793_4_start := by decide +kernel

private def box19793_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_start.bind (run row19793Orientation.signs 22 0x6571612021536052603250212130321021532130321072a32153213032102153213032106375215321303210))).map Grid.toRows)
private def box19793_4_gram0_run0 : Option (Grid 12) := box19793_4_gram0_run0Rows.map Grid.ofRows
private theorem box19793_4_gram0_run0_eq : (box19793_4_start.bind (run row19793Orientation.signs 22 0x6571612021536052603250212130321021532130321072a32153213032102153213032106375215321303210)) = box19793_4_gram0_run0 := by decide +kernel

private theorem box19793_4_gram0_run : box19793_4_start.bind (run row19793Orientation.signs 22 0x6571612021536052603250212130321021532130321072a32153213032102153213032106375215321303210) = box19793_4_gram0_run0 :=
  box19793_4_gram0_run0_eq

private def box19793_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_4_gram0_run0 0 0 3 6 (107269587978823) false).map Grid.toRows)
private def box19793_4_gram0_left : Option (Grid 12) := box19793_4_gram0_leftRows.map Grid.ofRows
private theorem box19793_4_gram0_left_eq : splitChild? row19793Orientation.signs box19793_4_gram0_run0 0 0 3 6 (107269587978823) false = box19793_4_gram0_left := by decide +kernel

private def box19793_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_4_gram0_run0 0 0 3 6 (107269587978823) true).map Grid.toRows)
private def box19793_4_gram0_right : Option (Grid 12) := box19793_4_gram0_rightRows.map Grid.ofRows
private theorem box19793_4_gram0_right_eq : splitChild? row19793Orientation.signs box19793_4_gram0_run0 0 0 3 6 (107269587978823) true = box19793_4_gram0_right := by decide +kernel

private def box19793_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_gram0_left.bind (run row19793Orientation.signs 9 0x3210b2658165856321536532213032108273))).map Grid.toRows)
private def box19793_4_gram1_run0 : Option (Grid 12) := box19793_4_gram1_run0Rows.map Grid.ofRows
private theorem box19793_4_gram1_run0_eq : (box19793_4_gram0_left.bind (run row19793Orientation.signs 9 0x3210b2658165856321536532213032108273)) = box19793_4_gram1_run0 := by decide +kernel

private theorem box19793_4_gram1_run : box19793_4_gram0_left.bind (run row19793Orientation.signs 9 0x3210b2658165856321536532213032108273) = box19793_4_gram1_run0 :=
  box19793_4_gram1_run0_eq

private def box19793_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_4_gram1_run0 0 0 0 6 (116100082693577) false).map Grid.toRows)
private def box19793_4_gram1_left : Option (Grid 12) := box19793_4_gram1_leftRows.map Grid.ofRows
private theorem box19793_4_gram1_left_eq : splitChild? row19793Orientation.signs box19793_4_gram1_run0 0 0 0 6 (116100082693577) false = box19793_4_gram1_left := by decide +kernel

private def box19793_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_4_gram1_run0 0 0 0 6 (116100082693577) true).map Grid.toRows)
private def box19793_4_gram1_right : Option (Grid 12) := box19793_4_gram1_rightRows.map Grid.ofRows
private theorem box19793_4_gram1_right_eq : splitChild? row19793Orientation.signs box19793_4_gram1_run0 0 0 0 6 (116100082693577) true = box19793_4_gram1_right := by decide +kernel

private def box19793_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_gram1_left.bind (run row19793Orientation.signs 31 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b26581658563615365328561536163516130615363516130))).map Grid.toRows)
private def box19793_4_gram2_run0 : Option (Grid 12) := box19793_4_gram2_run0Rows.map Grid.ofRows
private theorem box19793_4_gram2_run0_eq : (box19793_4_gram1_left.bind (run row19793Orientation.signs 31 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b26581658563615365328561536163516130615363516130)) = box19793_4_gram2_run0 := by decide +kernel

private theorem box19793_4_gram2_run : box19793_4_gram1_left.bind (run row19793Orientation.signs 31 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b26581658563615365328561536163516130615363516130) = box19793_4_gram2_run0 :=
  box19793_4_gram2_run0_eq

def box19793_4_gram2 : Tree 12 := .close 31 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b26581658563615365328561536163516130615363516130
private theorem box19793_4_gram2_checked : box19793_4_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_4_gram2_run (by decide +kernel)

private def box19793_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_gram1_right.bind (run row19793Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19793_4_gram3_run0 : Option (Grid 12) := box19793_4_gram3_run0Rows.map Grid.ofRows
private theorem box19793_4_gram3_run0_eq : (box19793_4_gram1_right.bind (run row19793Orientation.signs 1 0x5062)) = box19793_4_gram3_run0 := by decide +kernel

private theorem box19793_4_gram3_run : box19793_4_gram1_right.bind (run row19793Orientation.signs 1 0x5062) = box19793_4_gram3_run0 :=
  box19793_4_gram3_run0_eq

private def box19793_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_4_gram3_run0 0 0 3 6 (66006919767258) false).map Grid.toRows)
private def box19793_4_gram3_left : Option (Grid 12) := box19793_4_gram3_leftRows.map Grid.ofRows
private theorem box19793_4_gram3_left_eq : splitChild? row19793Orientation.signs box19793_4_gram3_run0 0 0 3 6 (66006919767258) false = box19793_4_gram3_left := by decide +kernel

private def box19793_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_4_gram3_run0 0 0 3 6 (66006919767258) true).map Grid.toRows)
private def box19793_4_gram3_right : Option (Grid 12) := box19793_4_gram3_rightRows.map Grid.ofRows
private theorem box19793_4_gram3_right_eq : splitChild? row19793Orientation.signs box19793_4_gram3_run0 0 0 3 6 (66006919767258) true = box19793_4_gram3_right := by decide +kernel

private def box19793_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_gram3_left.bind (run row19793Orientation.signs 14 0x50212180812082b58563b2815321218082b5b2658563816361536532))).map Grid.toRows)
private def box19793_4_gram4_run0 : Option (Grid 12) := box19793_4_gram4_run0Rows.map Grid.ofRows
private theorem box19793_4_gram4_run0_eq : (box19793_4_gram3_left.bind (run row19793Orientation.signs 14 0x50212180812082b58563b2815321218082b5b2658563816361536532)) = box19793_4_gram4_run0 := by decide +kernel

private theorem box19793_4_gram4_run : box19793_4_gram3_left.bind (run row19793Orientation.signs 14 0x50212180812082b58563b2815321218082b5b2658563816361536532) = box19793_4_gram4_run0 :=
  box19793_4_gram4_run0_eq

def box19793_4_gram4 : Tree 12 := .close 14 0x50212180812082b58563b2815321218082b5b2658563816361536532
private theorem box19793_4_gram4_checked : box19793_4_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_4_gram4_run (by decide +kernel)

private def box19793_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_gram3_right.bind (run row19793Orientation.signs 15 0x72b1b781b28172612130812061208210321082b585638163615321535362))).map Grid.toRows)
private def box19793_4_gram5_run0 : Option (Grid 12) := box19793_4_gram5_run0Rows.map Grid.ofRows
private theorem box19793_4_gram5_run0_eq : (box19793_4_gram3_right.bind (run row19793Orientation.signs 15 0x72b1b781b28172612130812061208210321082b585638163615321535362)) = box19793_4_gram5_run0 := by decide +kernel

private theorem box19793_4_gram5_run : box19793_4_gram3_right.bind (run row19793Orientation.signs 15 0x72b1b781b28172612130812061208210321082b585638163615321535362) = box19793_4_gram5_run0 :=
  box19793_4_gram5_run0_eq

def box19793_4_gram5 : Tree 12 := .close 15 0x72b1b781b28172612130812061208210321082b585638163615321535362
private theorem box19793_4_gram5_checked : box19793_4_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_4_gram5_run (by decide +kernel)

def box19793_4_gram3 : Tree 12 := .split 1 0x5062 3 6 (66006919767258) box19793_4_gram4 box19793_4_gram5
private theorem box19793_4_gram3_checked : box19793_4_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_4_gram3_run box19793_4_gram3_left_eq box19793_4_gram3_right_eq box19793_4_gram4_checked box19793_4_gram5_checked

def box19793_4_gram1 : Tree 12 := .split 9 0x3210b2658165856321536532213032108273 0 6 (116100082693577) box19793_4_gram2 box19793_4_gram3
private theorem box19793_4_gram1_checked : box19793_4_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_4_gram1_run box19793_4_gram1_left_eq box19793_4_gram1_right_eq box19793_4_gram2_checked box19793_4_gram3_checked

private def box19793_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_4_gram0_right.bind (run row19793Orientation.signs 15 0x605265325361605165315031612032106153215353626532603263203210))).map Grid.toRows)
private def box19793_4_gram6_run0 : Option (Grid 12) := box19793_4_gram6_run0Rows.map Grid.ofRows
private theorem box19793_4_gram6_run0_eq : (box19793_4_gram0_right.bind (run row19793Orientation.signs 15 0x605265325361605165315031612032106153215353626532603263203210)) = box19793_4_gram6_run0 := by decide +kernel

private theorem box19793_4_gram6_run : box19793_4_gram0_right.bind (run row19793Orientation.signs 15 0x605265325361605165315031612032106153215353626532603263203210) = box19793_4_gram6_run0 :=
  box19793_4_gram6_run0_eq

def box19793_4_gram6 : Tree 12 := .close 15 0x605265325361605165315031612032106153215353626532603263203210
private theorem box19793_4_gram6_checked : box19793_4_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_4_gram6_run (by decide +kernel)

def box19793_4_gram0 : Tree 12 := .split 22 0x6571612021536052603250212130321021532130321072a32153213032102153213032106375215321303210 3 6 (107269587978823) box19793_4_gram1 box19793_4_gram6
private theorem box19793_4_gram0_checked : box19793_4_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_4_start = true :=
  Tree.checkToFrom_split_eq box19793_4_gram0_run box19793_4_gram0_left_eq box19793_4_gram0_right_eq box19793_4_gram1_checked box19793_4_gram6_checked

def box19793_4 : CoherenceTree 12 := .box box19793_4_gram0

theorem box19793_4_checked : box19793_4.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19793_4_gram0)
    box19793_4_start_eq box19793_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
