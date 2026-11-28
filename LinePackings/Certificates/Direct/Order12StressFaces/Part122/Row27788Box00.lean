module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27788_0_start : Option (Grid 12) := box27788_0_startRows.map Grid.ofRows
private theorem box27788_0_start_eq : (some (angleStart row27788Pattern row27788Cuts (203787883138514, 204157319045446))) = box27788_0_start := by decide +kernel

private def box27788_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_0_start.bind (run row27788Orientation.signs 4 0x3210b18343902130))).map Grid.toRows)
private def box27788_0_gram0_run0 : Option (Grid 12) := box27788_0_gram0_run0Rows.map Grid.ofRows
private theorem box27788_0_gram0_run0_eq : (box27788_0_start.bind (run row27788Orientation.signs 4 0x3210b18343902130)) = box27788_0_gram0_run0 := by decide +kernel

private theorem box27788_0_gram0_run : box27788_0_start.bind (run row27788Orientation.signs 4 0x3210b18343902130) = box27788_0_gram0_run0 :=
  box27788_0_gram0_run0_eq

private def box27788_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_0_gram0_run0 0 0 4 8 (-107058927849766) false).map Grid.toRows)
private def box27788_0_gram0_left : Option (Grid 12) := box27788_0_gram0_leftRows.map Grid.ofRows
private theorem box27788_0_gram0_left_eq : splitChild? row27788Orientation.signs box27788_0_gram0_run0 0 0 4 8 (-107058927849766) false = box27788_0_gram0_left := by decide +kernel

private def box27788_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_0_gram0_run0 0 0 4 8 (-107058927849766) true).map Grid.toRows)
private def box27788_0_gram0_right : Option (Grid 12) := box27788_0_gram0_rightRows.map Grid.ofRows
private theorem box27788_0_gram0_right_eq : splitChild? row27788Orientation.signs box27788_0_gram0_run0 0 0 4 8 (-107058927849766) true = box27788_0_gram0_right := by decide +kernel

private def box27788_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_0_gram0_left.bind (run row27788Orientation.signs 23 0x429092b7b294409297429042429092b79742b28182719240213092313240432192302130b1943240b49891434381))).map Grid.toRows)
private def box27788_0_gram1_run0 : Option (Grid 12) := box27788_0_gram1_run0Rows.map Grid.ofRows
private theorem box27788_0_gram1_run0_eq : (box27788_0_gram0_left.bind (run row27788Orientation.signs 23 0x429092b7b294409297429042429092b79742b28182719240213092313240432192302130b1943240b49891434381)) = box27788_0_gram1_run0 := by decide +kernel

private theorem box27788_0_gram1_run : box27788_0_gram0_left.bind (run row27788Orientation.signs 23 0x429092b7b294409297429042429092b79742b28182719240213092313240432192302130b1943240b49891434381) = box27788_0_gram1_run0 :=
  box27788_0_gram1_run0_eq

def box27788_0_gram1 : Tree 12 := .close 23 0x429092b7b294409297429042429092b79742b28182719240213092313240432192302130b1943240b49891434381
private theorem box27788_0_gram1_checked : box27788_0_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27788_0_gram1_run (by decide +kernel)

private def box27788_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_0_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274))).map Grid.toRows)
private def box27788_0_gram2_run0 : Option (Grid 12) := box27788_0_gram2_run0Rows.map Grid.ofRows
private theorem box27788_0_gram2_run0_eq : (box27788_0_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274)) = box27788_0_gram2_run0 := by decide +kernel

private theorem box27788_0_gram2_run : box27788_0_gram0_right.bind (run row27788Orientation.signs 2 0xb4878274) = box27788_0_gram2_run0 :=
  box27788_0_gram2_run0_eq

private def box27788_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_0_gram2_run0 0 0 3 4 (122461523356815) false).map Grid.toRows)
private def box27788_0_gram2_left : Option (Grid 12) := box27788_0_gram2_leftRows.map Grid.ofRows
private theorem box27788_0_gram2_left_eq : splitChild? row27788Orientation.signs box27788_0_gram2_run0 0 0 3 4 (122461523356815) false = box27788_0_gram2_left := by decide +kernel

private def box27788_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_0_gram2_run0 0 0 3 4 (122461523356815) true).map Grid.toRows)
private def box27788_0_gram2_right : Option (Grid 12) := box27788_0_gram2_rightRows.map Grid.ofRows
private theorem box27788_0_gram2_right_eq : splitChild? row27788Orientation.signs box27788_0_gram2_run0 0 0 3 4 (122461523356815) true = box27788_0_gram2_right := by decide +kernel

private def box27788_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_0_gram2_left.bind (run row27788Orientation.signs 21 0x40b94092b482b072827142902130321092b74287709421849742b2818271924092302130b19491433240))).map Grid.toRows)
private def box27788_0_gram3_run0 : Option (Grid 12) := box27788_0_gram3_run0Rows.map Grid.ofRows
private theorem box27788_0_gram3_run0_eq : (box27788_0_gram2_left.bind (run row27788Orientation.signs 21 0x40b94092b482b072827142902130321092b74287709421849742b2818271924092302130b19491433240)) = box27788_0_gram3_run0 := by decide +kernel

private theorem box27788_0_gram3_run : box27788_0_gram2_left.bind (run row27788Orientation.signs 21 0x40b94092b482b072827142902130321092b74287709421849742b2818271924092302130b19491433240) = box27788_0_gram3_run0 :=
  box27788_0_gram3_run0_eq

def box27788_0_gram3 : Tree 12 := .close 21 0x40b94092b482b072827142902130321092b74287709421849742b2818271924092302130b19491433240
private theorem box27788_0_gram3_checked : box27788_0_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_0_gram3_run (by decide +kernel)

private theorem box27788_0_gram4_run : box27788_0_gram2_right.bind (run row27788Orientation.signs 0 0x0) = box27788_0_gram2_right :=
  run_from_zero row27788Orientation.signs 0 box27788_0_gram2_right

private def box27788_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_0_gram2_right 0 0 4 8 (-62771506234626) false).map Grid.toRows)
private def box27788_0_gram4_left : Option (Grid 12) := box27788_0_gram4_leftRows.map Grid.ofRows
private theorem box27788_0_gram4_left_eq : splitChild? row27788Orientation.signs box27788_0_gram2_right 0 0 4 8 (-62771506234626) false = box27788_0_gram4_left := by decide +kernel

private def box27788_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_0_gram2_right 0 0 4 8 (-62771506234626) true).map Grid.toRows)
private def box27788_0_gram4_right : Option (Grid 12) := box27788_0_gram4_rightRows.map Grid.ofRows
private theorem box27788_0_gram4_right_eq : splitChild? row27788Orientation.signs box27788_0_gram2_right 0 0 4 8 (-62771506234626) true = box27788_0_gram4_right := by decide +kernel

private def box27788_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_0_gram4_left.bind (run row27788Orientation.signs 19 0x431040b9b0727042b281423170312130b1732143734232403210b19491402140403191434381))).map Grid.toRows)
private def box27788_0_gram5_run0 : Option (Grid 12) := box27788_0_gram5_run0Rows.map Grid.ofRows
private theorem box27788_0_gram5_run0_eq : (box27788_0_gram4_left.bind (run row27788Orientation.signs 19 0x431040b9b0727042b281423170312130b1732143734232403210b19491402140403191434381)) = box27788_0_gram5_run0 := by decide +kernel

private theorem box27788_0_gram5_run : box27788_0_gram4_left.bind (run row27788Orientation.signs 19 0x431040b9b0727042b281423170312130b1732143734232403210b19491402140403191434381) = box27788_0_gram5_run0 :=
  box27788_0_gram5_run0_eq

def box27788_0_gram5 : Tree 12 := .close 19 0x431040b9b0727042b281423170312130b1732143734232403210b19491402140403191434381
private theorem box27788_0_gram5_checked : box27788_0_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_0_gram5_run (by decide +kernel)

private def box27788_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_0_gram4_right.bind (run row27788Orientation.signs 7 0x43212130321043b9b48721878274))).map Grid.toRows)
private def box27788_0_gram6_run0 : Option (Grid 12) := box27788_0_gram6_run0Rows.map Grid.ofRows
private theorem box27788_0_gram6_run0_eq : (box27788_0_gram4_right.bind (run row27788Orientation.signs 7 0x43212130321043b9b48721878274)) = box27788_0_gram6_run0 := by decide +kernel

private theorem box27788_0_gram6_run : box27788_0_gram4_right.bind (run row27788Orientation.signs 7 0x43212130321043b9b48721878274) = box27788_0_gram6_run0 :=
  box27788_0_gram6_run0_eq

def box27788_0_gram6 : Tree 12 := .close 7 0x43212130321043b9b48721878274
private theorem box27788_0_gram6_checked : box27788_0_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_0_gram6_run (by decide +kernel)

def box27788_0_gram4 : Tree 12 := .split 0 0x0 4 8 (-62771506234626) box27788_0_gram5 box27788_0_gram6
private theorem box27788_0_gram4_checked : box27788_0_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_0_gram4_run box27788_0_gram4_left_eq box27788_0_gram4_right_eq box27788_0_gram5_checked box27788_0_gram6_checked

def box27788_0_gram2 : Tree 12 := .split 2 0xb4878274 3 4 (122461523356815) box27788_0_gram3 box27788_0_gram4
private theorem box27788_0_gram2_checked : box27788_0_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_0_gram2_run box27788_0_gram2_left_eq box27788_0_gram2_right_eq box27788_0_gram3_checked box27788_0_gram4_checked

def box27788_0_gram0 : Tree 12 := .split 4 0x3210b18343902130 4 8 (-107058927849766) box27788_0_gram1 box27788_0_gram2
private theorem box27788_0_gram0_checked : box27788_0_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_0_start = true :=
  Tree.checkToFrom_split_eq box27788_0_gram0_run box27788_0_gram0_left_eq box27788_0_gram0_right_eq box27788_0_gram1_checked box27788_0_gram2_checked

def box27788_0 : CoherenceTree 12 := .box box27788_0_gram0

theorem box27788_0_checked : box27788_0.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27788_0_gram0)
    box27788_0_start_eq box27788_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
