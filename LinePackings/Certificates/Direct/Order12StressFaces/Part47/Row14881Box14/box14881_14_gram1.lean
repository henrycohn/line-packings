module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram0_left.bind (run row14881Orientation.signs 4 0x70b9b980b097b093))).map Grid.toRows)
private def box14881_14_gram1_run0 : Option (Grid 12) := box14881_14_gram1_run0Rows.map Grid.ofRows
private theorem box14881_14_gram1_run0_eq : (box14881_14_gram0_left.bind (run row14881Orientation.signs 4 0x70b9b980b097b093)) = box14881_14_gram1_run0 := by decide +kernel

private theorem box14881_14_gram1_run : box14881_14_gram0_left.bind (run row14881Orientation.signs 4 0x70b9b980b097b093) = box14881_14_gram1_run0 :=
  box14881_14_gram1_run0_eq

private def box14881_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram1_run0 0 0 1 11 (67953959346749) false).map Grid.toRows)
private def box14881_14_gram1_left : Option (Grid 12) := box14881_14_gram1_leftRows.map Grid.ofRows
private theorem box14881_14_gram1_left_eq : splitChild? row14881Orientation.signs box14881_14_gram1_run0 0 0 1 11 (67953959346749) false = box14881_14_gram1_left := by decide +kernel

private def box14881_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram1_run0 0 0 1 11 (67953959346749) true).map Grid.toRows)
private def box14881_14_gram1_right : Option (Grid 12) := box14881_14_gram1_rightRows.map Grid.ofRows
private theorem box14881_14_gram1_right_eq : splitChild? row14881Orientation.signs box14881_14_gram1_run0 0 0 1 11 (67953959346749) true = box14881_14_gram1_right := by decide +kernel

private def box14881_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram1_left.bind (run row14881Orientation.signs 25 0x20b882b5b285b08580735073705350b2b052b08182b0b25075b853b850b8b097b987b387709397838173807350b287b1b081))).map Grid.toRows)
private def box14881_14_gram2_run0 : Option (Grid 12) := box14881_14_gram2_run0Rows.map Grid.ofRows
private theorem box14881_14_gram2_run0_eq : (box14881_14_gram1_left.bind (run row14881Orientation.signs 25 0x20b882b5b285b08580735073705350b2b052b08182b0b25075b853b850b8b097b987b387709397838173807350b287b1b081)) = box14881_14_gram2_run0 := by decide +kernel

private theorem box14881_14_gram2_run : box14881_14_gram1_left.bind (run row14881Orientation.signs 25 0x20b882b5b285b08580735073705350b2b052b08182b0b25075b853b850b8b097b987b387709397838173807350b287b1b081) = box14881_14_gram2_run0 :=
  box14881_14_gram2_run0_eq

def box14881_14_gram2 : Tree 12 := .close 25 0x20b882b5b285b08580735073705350b2b052b08182b0b25075b853b850b8b097b987b387709397838173807350b287b1b081
private theorem box14881_14_gram2_checked : box14881_14_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram2_run (by decide +kernel)

private def box14881_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram1_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram3_run0 : Option (Grid 12) := box14881_14_gram3_run0Rows.map Grid.ofRows
private theorem box14881_14_gram3_run0_eq : (box14881_14_gram1_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram3_run0 := by decide +kernel

private theorem box14881_14_gram3_run : box14881_14_gram1_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram3_run0 :=
  box14881_14_gram3_run0_eq

def box14881_14_gram3 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram3_checked : box14881_14_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram3_run (by decide +kernel)

def box14881_14_gram1 : Tree 12 := .split 4 0x70b9b980b097b093 1 11 (67953959346749) box14881_14_gram2 box14881_14_gram3
theorem box14881_14_gram1_checked : box14881_14_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram1_run box14881_14_gram1_left_eq box14881_14_gram1_right_eq box14881_14_gram2_checked box14881_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
