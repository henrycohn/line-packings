module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.Bounds

/-! # Gram checks for row 21110 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram0_left.bind (run row21110Orientation.signs 22 0x8475745054105021213073203210715321532130732032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box21110_15_gram1_run0 : Option (Grid 12) := box21110_15_gram1_run0Rows.map Grid.ofRows
private theorem box21110_15_gram1_run0_eq : (box21110_15_gram0_left.bind (run row21110Orientation.signs 22 0x8475745054105021213073203210715321532130732032102153213032102153213032102153213032102153)) = box21110_15_gram1_run0 := by decide +kernel

private theorem box21110_15_gram1_run : box21110_15_gram0_left.bind (run row21110Orientation.signs 22 0x8475745054105021213073203210715321532130732032102153213032102153213032102153213032102153) = box21110_15_gram1_run0 :=
  box21110_15_gram1_run0_eq

private def box21110_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram1_run0 0 0 0 7 (90313360953993) false).map Grid.toRows)
private def box21110_15_gram1_left : Option (Grid 12) := box21110_15_gram1_leftRows.map Grid.ofRows
private theorem box21110_15_gram1_left_eq : splitChild? row21110Orientation.signs box21110_15_gram1_run0 0 0 0 7 (90313360953993) false = box21110_15_gram1_left := by decide +kernel

private def box21110_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram1_run0 0 0 0 7 (90313360953993) true).map Grid.toRows)
private def box21110_15_gram1_right : Option (Grid 12) := box21110_15_gram1_rightRows.map Grid.ofRows
private theorem box21110_15_gram1_right_eq : splitChild? row21110Orientation.signs box21110_15_gram1_run0 0 0 0 7 (90313360953993) true = box21110_15_gram1_right := by decide +kernel

private def box21110_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram1_left.bind (run row21110Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box21110_15_gram2_run0 : Option (Grid 12) := box21110_15_gram2_run0Rows.map Grid.ofRows
private theorem box21110_15_gram2_run0_eq : (box21110_15_gram1_left.bind (run row21110Orientation.signs 4 0x7531537071307320)) = box21110_15_gram2_run0 := by decide +kernel

private theorem box21110_15_gram2_run : box21110_15_gram1_left.bind (run row21110Orientation.signs 4 0x7531537071307320) = box21110_15_gram2_run0 :=
  box21110_15_gram2_run0_eq

def box21110_15_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box21110_15_gram2_checked : box21110_15_gram2.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box21110_15_gram2_run (by decide +kernel)

private def box21110_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram1_right.bind (run row21110Orientation.signs 25 0x7540748585717130705474537153735153415041547075407130748550737532548185717351713084537153857173517130))).map Grid.toRows)
private def box21110_15_gram3_run0 : Option (Grid 12) := box21110_15_gram3_run0Rows.map Grid.ofRows
private theorem box21110_15_gram3_run0_eq : (box21110_15_gram1_right.bind (run row21110Orientation.signs 25 0x7540748585717130705474537153735153415041547075407130748550737532548185717351713084537153857173517130)) = box21110_15_gram3_run0 := by decide +kernel

private theorem box21110_15_gram3_run : box21110_15_gram1_right.bind (run row21110Orientation.signs 25 0x7540748585717130705474537153735153415041547075407130748550737532548185717351713084537153857173517130) = box21110_15_gram3_run0 :=
  box21110_15_gram3_run0_eq

def box21110_15_gram3 : Tree 12 := .close 25 0x7540748585717130705474537153735153415041547075407130748550737532548185717351713084537153857173517130
private theorem box21110_15_gram3_checked : box21110_15_gram3.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box21110_15_gram3_run (by decide +kernel)

def box21110_15_gram1 : Tree 12 := .split 22 0x8475745054105021213073203210715321532130732032102153213032102153213032102153213032102153 0 7 (90313360953993) box21110_15_gram2 box21110_15_gram3
theorem box21110_15_gram1_checked : box21110_15_gram1.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram1_run box21110_15_gram1_left_eq box21110_15_gram1_right_eq box21110_15_gram2_checked box21110_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
