module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds

/-! # Gram checks for row 12184 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram0_left.bind (run row12184Orientation.signs 2 0x85a35320))).map Grid.toRows)
private def box12184_0_gram1_run0 : Option (Grid 12) := box12184_0_gram1_run0Rows.map Grid.ofRows
private theorem box12184_0_gram1_run0_eq : (box12184_0_gram0_left.bind (run row12184Orientation.signs 2 0x85a35320)) = box12184_0_gram1_run0 := by decide +kernel

private theorem box12184_0_gram1_run : box12184_0_gram0_left.bind (run row12184Orientation.signs 2 0x85a35320) = box12184_0_gram1_run0 :=
  box12184_0_gram1_run0_eq

private def box12184_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram1_run0 0 0 0 7 (111320701832466) false).map Grid.toRows)
private def box12184_0_gram1_left : Option (Grid 12) := box12184_0_gram1_leftRows.map Grid.ofRows
private theorem box12184_0_gram1_left_eq : splitChild? row12184Orientation.signs box12184_0_gram1_run0 0 0 0 7 (111320701832466) false = box12184_0_gram1_left := by decide +kernel

private def box12184_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram1_run0 0 0 0 7 (111320701832466) true).map Grid.toRows)
private def box12184_0_gram1_right : Option (Grid 12) := box12184_0_gram1_rightRows.map Grid.ofRows
private theorem box12184_0_gram1_right_eq : splitChild? row12184Orientation.signs box12184_0_gram1_run0 0 0 0 7 (111320701832466) true = box12184_0_gram1_right := by decide +kernel

private def box12184_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram1_left.bind (run row12184Orientation.signs 4 0x87b587a585708750))).map Grid.toRows)
private def box12184_0_gram2_run0 : Option (Grid 12) := box12184_0_gram2_run0Rows.map Grid.ofRows
private theorem box12184_0_gram2_run0_eq : (box12184_0_gram1_left.bind (run row12184Orientation.signs 4 0x87b587a585708750)) = box12184_0_gram2_run0 := by decide +kernel

private theorem box12184_0_gram2_run : box12184_0_gram1_left.bind (run row12184Orientation.signs 4 0x87b587a585708750) = box12184_0_gram2_run0 :=
  box12184_0_gram2_run0_eq

def box12184_0_gram2 : Tree 12 := .close 4 0x87b587a585708750
private theorem box12184_0_gram2_checked : box12184_0_gram2.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram2_run (by decide +kernel)

private def box12184_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram1_right.bind (run row12184Orientation.signs 2 0x50737053))).map Grid.toRows)
private def box12184_0_gram3_run0 : Option (Grid 12) := box12184_0_gram3_run0Rows.map Grid.ofRows
private theorem box12184_0_gram3_run0_eq : (box12184_0_gram1_right.bind (run row12184Orientation.signs 2 0x50737053)) = box12184_0_gram3_run0 := by decide +kernel

private theorem box12184_0_gram3_run : box12184_0_gram1_right.bind (run row12184Orientation.signs 2 0x50737053) = box12184_0_gram3_run0 :=
  box12184_0_gram3_run0_eq

private def box12184_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram3_run0 0 0 0 5 (85011773501671) false).map Grid.toRows)
private def box12184_0_gram3_left : Option (Grid 12) := box12184_0_gram3_leftRows.map Grid.ofRows
private theorem box12184_0_gram3_left_eq : splitChild? row12184Orientation.signs box12184_0_gram3_run0 0 0 0 5 (85011773501671) false = box12184_0_gram3_left := by decide +kernel

private def box12184_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram3_run0 0 0 0 5 (85011773501671) true).map Grid.toRows)
private def box12184_0_gram3_right : Option (Grid 12) := box12184_0_gram3_rightRows.map Grid.ofRows
private theorem box12184_0_gram3_right_eq : splitChild? row12184Orientation.signs box12184_0_gram3_run0 0 0 0 5 (85011773501671) true = box12184_0_gram3_right := by decide +kernel

private def box12184_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram3_left.bind (run row12184Orientation.signs 2 0x75305320))).map Grid.toRows)
private def box12184_0_gram4_run0 : Option (Grid 12) := box12184_0_gram4_run0Rows.map Grid.ofRows
private theorem box12184_0_gram4_run0_eq : (box12184_0_gram3_left.bind (run row12184Orientation.signs 2 0x75305320)) = box12184_0_gram4_run0 := by decide +kernel

private theorem box12184_0_gram4_run : box12184_0_gram3_left.bind (run row12184Orientation.signs 2 0x75305320) = box12184_0_gram4_run0 :=
  box12184_0_gram4_run0_eq

def box12184_0_gram4 : Tree 12 := .close 2 0x75305320
private theorem box12184_0_gram4_checked : box12184_0_gram4.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram4_run (by decide +kernel)

private def box12184_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram3_right.bind (run row12184Orientation.signs 3 0x753053203250))).map Grid.toRows)
private def box12184_0_gram5_run0 : Option (Grid 12) := box12184_0_gram5_run0Rows.map Grid.ofRows
private theorem box12184_0_gram5_run0_eq : (box12184_0_gram3_right.bind (run row12184Orientation.signs 3 0x753053203250)) = box12184_0_gram5_run0 := by decide +kernel

private theorem box12184_0_gram5_run : box12184_0_gram3_right.bind (run row12184Orientation.signs 3 0x753053203250) = box12184_0_gram5_run0 :=
  box12184_0_gram5_run0_eq

def box12184_0_gram5 : Tree 12 := .close 3 0x753053203250
private theorem box12184_0_gram5_checked : box12184_0_gram5.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram5_run (by decide +kernel)

def box12184_0_gram3 : Tree 12 := .split 2 0x50737053 0 5 (85011773501671) box12184_0_gram4 box12184_0_gram5
private theorem box12184_0_gram3_checked : box12184_0_gram3.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram3_run box12184_0_gram3_left_eq box12184_0_gram3_right_eq box12184_0_gram4_checked box12184_0_gram5_checked

def box12184_0_gram1 : Tree 12 := .split 2 0x85a35320 0 7 (111320701832466) box12184_0_gram2 box12184_0_gram3
theorem box12184_0_gram1_checked : box12184_0_gram1.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram1_run box12184_0_gram1_left_eq box12184_0_gram1_right_eq box12184_0_gram2_checked box12184_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
