module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram0_left.bind (run row14881Orientation.signs 6 0x70b9b097b093b980b097b093))).map Grid.toRows)
private def box14881_13_gram1_run0 : Option (Grid 12) := box14881_13_gram1_run0Rows.map Grid.ofRows
private theorem box14881_13_gram1_run0_eq : (box14881_13_gram0_left.bind (run row14881Orientation.signs 6 0x70b9b097b093b980b097b093)) = box14881_13_gram1_run0 := by decide +kernel

private theorem box14881_13_gram1_run : box14881_13_gram0_left.bind (run row14881Orientation.signs 6 0x70b9b097b093b980b097b093) = box14881_13_gram1_run0 :=
  box14881_13_gram1_run0_eq

private def box14881_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram1_run0 0 0 1 11 (68019126044427) false).map Grid.toRows)
private def box14881_13_gram1_left : Option (Grid 12) := box14881_13_gram1_leftRows.map Grid.ofRows
private theorem box14881_13_gram1_left_eq : splitChild? row14881Orientation.signs box14881_13_gram1_run0 0 0 1 11 (68019126044427) false = box14881_13_gram1_left := by decide +kernel

private def box14881_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram1_run0 0 0 1 11 (68019126044427) true).map Grid.toRows)
private def box14881_13_gram1_right : Option (Grid 12) := box14881_13_gram1_rightRows.map Grid.ofRows
private theorem box14881_13_gram1_right_eq : splitChild? row14881Orientation.signs box14881_13_gram1_run0 0 0 1 11 (68019126044427) true = box14881_13_gram1_right := by decide +kernel

private def box14881_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram1_left.bind (run row14881Orientation.signs 19 0xb0858073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081))).map Grid.toRows)
private def box14881_13_gram2_run0 : Option (Grid 12) := box14881_13_gram2_run0Rows.map Grid.ofRows
private theorem box14881_13_gram2_run0_eq : (box14881_13_gram1_left.bind (run row14881Orientation.signs 19 0xb0858073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081)) = box14881_13_gram2_run0 := by decide +kernel

private theorem box14881_13_gram2_run : box14881_13_gram1_left.bind (run row14881Orientation.signs 19 0xb0858073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081) = box14881_13_gram2_run0 :=
  box14881_13_gram2_run0_eq

def box14881_13_gram2 : Tree 12 := .close 19 0xb0858073705350b2b052b081b25075b853b850b8b097b987b38797838173807350b287b1b081
private theorem box14881_13_gram2_checked : box14881_13_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram2_run (by decide +kernel)

private def box14881_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram1_right.bind (run row14881Orientation.signs 21 0x312032b882b521b5b28551b3b183821053b8b38787b38193807321303210b38787b391b321b3b980b310))).map Grid.toRows)
private def box14881_13_gram3_run0 : Option (Grid 12) := box14881_13_gram3_run0Rows.map Grid.ofRows
private theorem box14881_13_gram3_run0_eq : (box14881_13_gram1_right.bind (run row14881Orientation.signs 21 0x312032b882b521b5b28551b3b183821053b8b38787b38193807321303210b38787b391b321b3b980b310)) = box14881_13_gram3_run0 := by decide +kernel

private theorem box14881_13_gram3_run : box14881_13_gram1_right.bind (run row14881Orientation.signs 21 0x312032b882b521b5b28551b3b183821053b8b38787b38193807321303210b38787b391b321b3b980b310) = box14881_13_gram3_run0 :=
  box14881_13_gram3_run0_eq

def box14881_13_gram3 : Tree 12 := .close 21 0x312032b882b521b5b28551b3b183821053b8b38787b38193807321303210b38787b391b321b3b980b310
private theorem box14881_13_gram3_checked : box14881_13_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram3_run (by decide +kernel)

def box14881_13_gram1 : Tree 12 := .split 6 0x70b9b097b093b980b097b093 1 11 (68019126044427) box14881_13_gram2 box14881_13_gram3
theorem box14881_13_gram1_checked : box14881_13_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram1_run box14881_13_gram1_left_eq box14881_13_gram1_right_eq box14881_13_gram2_checked box14881_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
