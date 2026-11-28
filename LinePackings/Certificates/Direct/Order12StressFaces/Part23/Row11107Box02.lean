module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11107_2_start : Option (Grid 12) := box11107_2_startRows.map Grid.ofRows
private theorem box11107_2_start_eq : (some (angleStart row11107Pattern row11107Cuts (204896190859312, 205265626766245))) = box11107_2_start := by decide +kernel

private def box11107_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_start.bind (run row11107Orientation.signs 11 0xa197b387b196b873b387a387b8a791a7a897a197a7b9))).map Grid.toRows)
private def box11107_2_gram0_run0 : Option (Grid 12) := box11107_2_gram0_run0Rows.map Grid.ofRows
private theorem box11107_2_gram0_run0_eq : (box11107_2_start.bind (run row11107Orientation.signs 11 0xa197b387b196b873b387a387b8a791a7a897a197a7b9)) = box11107_2_gram0_run0 := by decide +kernel

private theorem box11107_2_gram0_run : box11107_2_start.bind (run row11107Orientation.signs 11 0xa197b387b196b873b387a387b8a791a7a897a197a7b9) = box11107_2_gram0_run0 :=
  box11107_2_gram0_run0_eq

private def box11107_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_2_gram0_run0 0 0 3 9 (113378073571005) false).map Grid.toRows)
private def box11107_2_gram0_left : Option (Grid 12) := box11107_2_gram0_leftRows.map Grid.ofRows
private theorem box11107_2_gram0_left_eq : splitChild? row11107Orientation.signs box11107_2_gram0_run0 0 0 3 9 (113378073571005) false = box11107_2_gram0_left := by decide +kernel

private def box11107_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_2_gram0_run0 0 0 3 9 (113378073571005) true).map Grid.toRows)
private def box11107_2_gram0_right : Option (Grid 12) := box11107_2_gram0_rightRows.map Grid.ofRows
private theorem box11107_2_gram0_right_eq : splitChild? row11107Orientation.signs box11107_2_gram0_run0 0 0 3 9 (113378073571005) true = box11107_2_gram0_right := by decide +kernel

private def box11107_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_gram0_left.bind (run row11107Orientation.signs 18 0xb971b96171b9b197b1a4b183b173b45343a1a34154baa397b387b593b4938193b8734391))).map Grid.toRows)
private def box11107_2_gram1_run0 : Option (Grid 12) := box11107_2_gram1_run0Rows.map Grid.ofRows
private theorem box11107_2_gram1_run0_eq : (box11107_2_gram0_left.bind (run row11107Orientation.signs 18 0xb971b96171b9b197b1a4b183b173b45343a1a34154baa397b387b593b4938193b8734391)) = box11107_2_gram1_run0 := by decide +kernel

private theorem box11107_2_gram1_run : box11107_2_gram0_left.bind (run row11107Orientation.signs 18 0xb971b96171b9b197b1a4b183b173b45343a1a34154baa397b387b593b4938193b8734391) = box11107_2_gram1_run0 :=
  box11107_2_gram1_run0_eq

def box11107_2_gram1 : Tree 12 := .close 18 0xb971b96171b9b197b1a4b183b173b45343a1a34154baa397b387b593b4938193b8734391
private theorem box11107_2_gram1_checked : box11107_2_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box11107_2_gram1_run (by decide +kernel)

private def box11107_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_gram0_right.bind (run row11107Orientation.signs 5 0xb173b387b873b387b873))).map Grid.toRows)
private def box11107_2_gram2_run0 : Option (Grid 12) := box11107_2_gram2_run0Rows.map Grid.ofRows
private theorem box11107_2_gram2_run0_eq : (box11107_2_gram0_right.bind (run row11107Orientation.signs 5 0xb173b387b873b387b873)) = box11107_2_gram2_run0 := by decide +kernel

private theorem box11107_2_gram2_run : box11107_2_gram0_right.bind (run row11107Orientation.signs 5 0xb173b387b873b387b873) = box11107_2_gram2_run0 :=
  box11107_2_gram2_run0_eq

private def box11107_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_2_gram2_run0 0 0 3 9 (159321850168625) false).map Grid.toRows)
private def box11107_2_gram2_left : Option (Grid 12) := box11107_2_gram2_leftRows.map Grid.ofRows
private theorem box11107_2_gram2_left_eq : splitChild? row11107Orientation.signs box11107_2_gram2_run0 0 0 3 9 (159321850168625) false = box11107_2_gram2_left := by decide +kernel

private def box11107_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_2_gram2_run0 0 0 3 9 (159321850168625) true).map Grid.toRows)
private def box11107_2_gram2_right : Option (Grid 12) := box11107_2_gram2_rightRows.map Grid.ofRows
private theorem box11107_2_gram2_right_eq : splitChild? row11107Orientation.signs box11107_2_gram2_run0 0 0 3 9 (159321850168625) true = box11107_2_gram2_right := by decide +kernel

private def box11107_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_gram2_left.bind (run row11107Orientation.signs 5 0xb931b197b19691b3b193))).map Grid.toRows)
private def box11107_2_gram3_run0 : Option (Grid 12) := box11107_2_gram3_run0Rows.map Grid.ofRows
private theorem box11107_2_gram3_run0_eq : (box11107_2_gram2_left.bind (run row11107Orientation.signs 5 0xb931b197b19691b3b193)) = box11107_2_gram3_run0 := by decide +kernel

private theorem box11107_2_gram3_run : box11107_2_gram2_left.bind (run row11107Orientation.signs 5 0xb931b197b19691b3b193) = box11107_2_gram3_run0 :=
  box11107_2_gram3_run0_eq

def box11107_2_gram3 : Tree 12 := .close 5 0xb931b197b19691b3b193
private theorem box11107_2_gram3_checked : box11107_2_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11107_2_gram3_run (by decide +kernel)

private def box11107_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_gram2_right.bind (run row11107Orientation.signs 2 0xb387b873))).map Grid.toRows)
private def box11107_2_gram4_run0 : Option (Grid 12) := box11107_2_gram4_run0Rows.map Grid.ofRows
private theorem box11107_2_gram4_run0_eq : (box11107_2_gram2_right.bind (run row11107Orientation.signs 2 0xb387b873)) = box11107_2_gram4_run0 := by decide +kernel

private theorem box11107_2_gram4_run : box11107_2_gram2_right.bind (run row11107Orientation.signs 2 0xb387b873) = box11107_2_gram4_run0 :=
  box11107_2_gram4_run0_eq

private def box11107_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_2_gram4_run0 0 0 1 9 (175751951869821) false).map Grid.toRows)
private def box11107_2_gram4_left : Option (Grid 12) := box11107_2_gram4_leftRows.map Grid.ofRows
private theorem box11107_2_gram4_left_eq : splitChild? row11107Orientation.signs box11107_2_gram4_run0 0 0 1 9 (175751951869821) false = box11107_2_gram4_left := by decide +kernel

private def box11107_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_2_gram4_run0 0 0 1 9 (175751951869821) true).map Grid.toRows)
private def box11107_2_gram4_right : Option (Grid 12) := box11107_2_gram4_rightRows.map Grid.ofRows
private theorem box11107_2_gram4_right_eq : splitChild? row11107Orientation.signs box11107_2_gram4_run0 0 0 1 9 (175751951869821) true = box11107_2_gram4_right := by decide +kernel

private def box11107_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1))).map Grid.toRows)
private def box11107_2_gram5_run0 : Option (Grid 12) := box11107_2_gram5_run0Rows.map Grid.ofRows
private theorem box11107_2_gram5_run0_eq : (box11107_2_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1)) = box11107_2_gram5_run0 := by decide +kernel

private theorem box11107_2_gram5_run : box11107_2_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1) = box11107_2_gram5_run0 :=
  box11107_2_gram5_run0_eq

def box11107_2_gram5 : Tree 12 := .close 2 0x938797a1
private theorem box11107_2_gram5_checked : box11107_2_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_2_gram5_run (by decide +kernel)

private def box11107_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_2_gram4_right.bind (run row11107Orientation.signs 7 0xb19691b3b19393b1b971b196b173))).map Grid.toRows)
private def box11107_2_gram6_run0 : Option (Grid 12) := box11107_2_gram6_run0Rows.map Grid.ofRows
private theorem box11107_2_gram6_run0_eq : (box11107_2_gram4_right.bind (run row11107Orientation.signs 7 0xb19691b3b19393b1b971b196b173)) = box11107_2_gram6_run0 := by decide +kernel

private theorem box11107_2_gram6_run : box11107_2_gram4_right.bind (run row11107Orientation.signs 7 0xb19691b3b19393b1b971b196b173) = box11107_2_gram6_run0 :=
  box11107_2_gram6_run0_eq

def box11107_2_gram6 : Tree 12 := .close 7 0xb19691b3b19393b1b971b196b173
private theorem box11107_2_gram6_checked : box11107_2_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11107_2_gram6_run (by decide +kernel)

def box11107_2_gram4 : Tree 12 := .split 2 0xb387b873 1 9 (175751951869821) box11107_2_gram5 box11107_2_gram6
private theorem box11107_2_gram4_checked : box11107_2_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11107_2_gram4_run box11107_2_gram4_left_eq box11107_2_gram4_right_eq box11107_2_gram5_checked box11107_2_gram6_checked

def box11107_2_gram2 : Tree 12 := .split 5 0xb173b387b873b387b873 3 9 (159321850168625) box11107_2_gram3 box11107_2_gram4
private theorem box11107_2_gram2_checked : box11107_2_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_2_gram2_run box11107_2_gram2_left_eq box11107_2_gram2_right_eq box11107_2_gram3_checked box11107_2_gram4_checked

def box11107_2_gram0 : Tree 12 := .split 11 0xa197b387b196b873b387a387b8a791a7a897a197a7b9 3 9 (113378073571005) box11107_2_gram1 box11107_2_gram2
private theorem box11107_2_gram0_checked : box11107_2_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_2_start = true :=
  Tree.checkToFrom_split_eq box11107_2_gram0_run box11107_2_gram0_left_eq box11107_2_gram0_right_eq box11107_2_gram1_checked box11107_2_gram2_checked

def box11107_2 : CoherenceTree 12 := .box box11107_2_gram0

theorem box11107_2_checked : box11107_2.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11107_2_gram0)
    box11107_2_start_eq box11107_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
