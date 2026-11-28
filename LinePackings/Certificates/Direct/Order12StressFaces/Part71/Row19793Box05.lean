module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19793_5_start : Option (Grid 12) := box19793_5_startRows.map Grid.ofRows
private theorem box19793_5_start_eq : (some (angleStart row19793Pattern row19793Cuts (205635062673177, 206004498580110))) = box19793_5_start := by decide +kernel

private def box19793_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_start.bind (run row19793Orientation.signs 20 0x2130321072a321536052603232105021213032102153213032102153213032106375215321303210))).map Grid.toRows)
private def box19793_5_gram0_run0 : Option (Grid 12) := box19793_5_gram0_run0Rows.map Grid.ofRows
private theorem box19793_5_gram0_run0_eq : (box19793_5_start.bind (run row19793Orientation.signs 20 0x2130321072a321536052603232105021213032102153213032102153213032106375215321303210)) = box19793_5_gram0_run0 := by decide +kernel

private theorem box19793_5_gram0_run : box19793_5_start.bind (run row19793Orientation.signs 20 0x2130321072a321536052603232105021213032102153213032102153213032106375215321303210) = box19793_5_gram0_run0 :=
  box19793_5_gram0_run0_eq

private def box19793_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_5_gram0_run0 0 0 3 6 (108776082017961) false).map Grid.toRows)
private def box19793_5_gram0_left : Option (Grid 12) := box19793_5_gram0_leftRows.map Grid.ofRows
private theorem box19793_5_gram0_left_eq : splitChild? row19793Orientation.signs box19793_5_gram0_run0 0 0 3 6 (108776082017961) false = box19793_5_gram0_left := by decide +kernel

private def box19793_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_5_gram0_run0 0 0 3 6 (108776082017961) true).map Grid.toRows)
private def box19793_5_gram0_right : Option (Grid 12) := box19793_5_gram0_rightRows.map Grid.ofRows
private theorem box19793_5_gram0_right_eq : splitChild? row19793Orientation.signs box19793_5_gram0_run0 0 0 3 6 (108776082017961) true = box19793_5_gram0_right := by decide +kernel

private def box19793_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_gram0_left.bind (run row19793Orientation.signs 15 0x85613210b265816521536152653260322130321082736153215321303210))).map Grid.toRows)
private def box19793_5_gram1_run0 : Option (Grid 12) := box19793_5_gram1_run0Rows.map Grid.ofRows
private theorem box19793_5_gram1_run0_eq : (box19793_5_gram0_left.bind (run row19793Orientation.signs 15 0x85613210b265816521536152653260322130321082736153215321303210)) = box19793_5_gram1_run0 := by decide +kernel

private theorem box19793_5_gram1_run : box19793_5_gram0_left.bind (run row19793Orientation.signs 15 0x85613210b265816521536152653260322130321082736153215321303210) = box19793_5_gram1_run0 :=
  box19793_5_gram1_run0_eq

private def box19793_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_5_gram1_run0 0 0 0 6 (116972087618336) false).map Grid.toRows)
private def box19793_5_gram1_left : Option (Grid 12) := box19793_5_gram1_leftRows.map Grid.ofRows
private theorem box19793_5_gram1_left_eq : splitChild? row19793Orientation.signs box19793_5_gram1_run0 0 0 0 6 (116972087618336) false = box19793_5_gram1_left := by decide +kernel

private def box19793_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_5_gram1_run0 0 0 0 6 (116972087618336) true).map Grid.toRows)
private def box19793_5_gram1_right : Option (Grid 12) := box19793_5_gram1_rightRows.map Grid.ofRows
private theorem box19793_5_gram1_right_eq : splitChild? row19793Orientation.signs box19793_5_gram1_run0 0 0 0 6 (116972087618336) true = box19793_5_gram1_right := by decide +kernel

private def box19793_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_gram1_left.bind (run row19793Orientation.signs 30 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b2658165856361536532856163516130615363516130))).map Grid.toRows)
private def box19793_5_gram2_run0 : Option (Grid 12) := box19793_5_gram2_run0Rows.map Grid.ofRows
private theorem box19793_5_gram2_run0_eq : (box19793_5_gram1_left.bind (run row19793Orientation.signs 30 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b2658165856361536532856163516130615363516130)) = box19793_5_gram2_run0 := by decide +kernel

private theorem box19793_5_gram2_run : box19793_5_gram1_left.bind (run row19793Orientation.signs 30 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b2658165856361536532856163516130615363516130) = box19793_5_gram2_run0 :=
  box19793_5_gram2_run0_eq

def box19793_5_gram2 : Tree 12 := .close 30 0x5362325153212180812082b56375856321536532b281856153616351b25121806130821082b5b2658165856361536532856163516130615363516130
private theorem box19793_5_gram2_checked : box19793_5_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_5_gram2_run (by decide +kernel)

private def box19793_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_gram1_right.bind (run row19793Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19793_5_gram3_run0 : Option (Grid 12) := box19793_5_gram3_run0Rows.map Grid.ofRows
private theorem box19793_5_gram3_run0_eq : (box19793_5_gram1_right.bind (run row19793Orientation.signs 1 0x5062)) = box19793_5_gram3_run0 := by decide +kernel

private theorem box19793_5_gram3_run : box19793_5_gram1_right.bind (run row19793Orientation.signs 1 0x5062) = box19793_5_gram3_run0 :=
  box19793_5_gram3_run0_eq

private def box19793_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_5_gram3_run0 0 0 3 6 (67731671691774) false).map Grid.toRows)
private def box19793_5_gram3_left : Option (Grid 12) := box19793_5_gram3_leftRows.map Grid.ofRows
private theorem box19793_5_gram3_left_eq : splitChild? row19793Orientation.signs box19793_5_gram3_run0 0 0 3 6 (67731671691774) false = box19793_5_gram3_left := by decide +kernel

private def box19793_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_5_gram3_run0 0 0 3 6 (67731671691774) true).map Grid.toRows)
private def box19793_5_gram3_right : Option (Grid 12) := box19793_5_gram3_rightRows.map Grid.ofRows
private theorem box19793_5_gram3_right_eq : splitChild? row19793Orientation.signs box19793_5_gram3_run0 0 0 3 6 (67731671691774) true = box19793_5_gram3_right := by decide +kernel

private def box19793_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_gram3_left.bind (run row19793Orientation.signs 28 0xb081802181b021802150812082b5b07385632153b352b052b781b381b281b761532150212180821082b5b265856381637063615361526532))).map Grid.toRows)
private def box19793_5_gram4_run0 : Option (Grid 12) := box19793_5_gram4_run0Rows.map Grid.ofRows
private theorem box19793_5_gram4_run0_eq : (box19793_5_gram3_left.bind (run row19793Orientation.signs 28 0xb081802181b021802150812082b5b07385632153b352b052b781b381b281b761532150212180821082b5b265856381637063615361526532)) = box19793_5_gram4_run0 := by decide +kernel

private theorem box19793_5_gram4_run : box19793_5_gram3_left.bind (run row19793Orientation.signs 28 0xb081802181b021802150812082b5b07385632153b352b052b781b381b281b761532150212180821082b5b265856381637063615361526532) = box19793_5_gram4_run0 :=
  box19793_5_gram4_run0_eq

def box19793_5_gram4 : Tree 12 := .close 28 0xb081802181b021802150812082b5b07385632153b352b052b781b381b281b761532150212180821082b5b265856381637063615361526532
private theorem box19793_5_gram4_checked : box19793_5_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_5_gram4_run (by decide +kernel)

private def box19793_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_gram3_right.bind (run row19793Orientation.signs 14 0x72b1b781b2817261213081208210321082b585638163615321535362))).map Grid.toRows)
private def box19793_5_gram5_run0 : Option (Grid 12) := box19793_5_gram5_run0Rows.map Grid.ofRows
private theorem box19793_5_gram5_run0_eq : (box19793_5_gram3_right.bind (run row19793Orientation.signs 14 0x72b1b781b2817261213081208210321082b585638163615321535362)) = box19793_5_gram5_run0 := by decide +kernel

private theorem box19793_5_gram5_run : box19793_5_gram3_right.bind (run row19793Orientation.signs 14 0x72b1b781b2817261213081208210321082b585638163615321535362) = box19793_5_gram5_run0 :=
  box19793_5_gram5_run0_eq

def box19793_5_gram5 : Tree 12 := .close 14 0x72b1b781b2817261213081208210321082b585638163615321535362
private theorem box19793_5_gram5_checked : box19793_5_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_5_gram5_run (by decide +kernel)

def box19793_5_gram3 : Tree 12 := .split 1 0x5062 3 6 (67731671691774) box19793_5_gram4 box19793_5_gram5
private theorem box19793_5_gram3_checked : box19793_5_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_5_gram3_run box19793_5_gram3_left_eq box19793_5_gram3_right_eq box19793_5_gram4_checked box19793_5_gram5_checked

def box19793_5_gram1 : Tree 12 := .split 15 0x85613210b265816521536152653260322130321082736153215321303210 0 6 (116972087618336) box19793_5_gram2 box19793_5_gram3
private theorem box19793_5_gram1_checked : box19793_5_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_5_gram1_run box19793_5_gram1_left_eq box19793_5_gram1_right_eq box19793_5_gram2_checked box19793_5_gram3_checked

private def box19793_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_5_gram0_right.bind (run row19793Orientation.signs 21 0x605265325361635160516531503150212130612032106153215353626052603265315021213061203210))).map Grid.toRows)
private def box19793_5_gram6_run0 : Option (Grid 12) := box19793_5_gram6_run0Rows.map Grid.ofRows
private theorem box19793_5_gram6_run0_eq : (box19793_5_gram0_right.bind (run row19793Orientation.signs 21 0x605265325361635160516531503150212130612032106153215353626052603265315021213061203210)) = box19793_5_gram6_run0 := by decide +kernel

private theorem box19793_5_gram6_run : box19793_5_gram0_right.bind (run row19793Orientation.signs 21 0x605265325361635160516531503150212130612032106153215353626052603265315021213061203210) = box19793_5_gram6_run0 :=
  box19793_5_gram6_run0_eq

def box19793_5_gram6 : Tree 12 := .close 21 0x605265325361635160516531503150212130612032106153215353626052603265315021213061203210
private theorem box19793_5_gram6_checked : box19793_5_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_5_gram6_run (by decide +kernel)

def box19793_5_gram0 : Tree 12 := .split 20 0x2130321072a321536052603232105021213032102153213032102153213032106375215321303210 3 6 (108776082017961) box19793_5_gram1 box19793_5_gram6
private theorem box19793_5_gram0_checked : box19793_5_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_5_start = true :=
  Tree.checkToFrom_split_eq box19793_5_gram0_run box19793_5_gram0_left_eq box19793_5_gram0_right_eq box19793_5_gram1_checked box19793_5_gram6_checked

def box19793_5 : CoherenceTree 12 := .box box19793_5_gram0

theorem box19793_5_checked : box19793_5.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19793_5_gram0)
    box19793_5_start_eq box19793_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
