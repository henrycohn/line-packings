module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11107_1_start : Option (Grid 12) := box11107_1_startRows.map Grid.ofRows
private theorem box11107_1_start_eq : (some (angleStart row11107Pattern row11107Cuts (204526754952379, 204896190859312))) = box11107_1_start := by decide +kernel

private def box11107_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_1_start.bind (run row11107Orientation.signs 13 0xb387b1966194a3b7b8a791a7a197b387a97191a7a19791a7a7b9))).map Grid.toRows)
private def box11107_1_gram0_run0 : Option (Grid 12) := box11107_1_gram0_run0Rows.map Grid.ofRows
private theorem box11107_1_gram0_run0_eq : (box11107_1_start.bind (run row11107Orientation.signs 13 0xb387b1966194a3b7b8a791a7a197b387a97191a7a19791a7a7b9)) = box11107_1_gram0_run0 := by decide +kernel

private theorem box11107_1_gram0_run : box11107_1_start.bind (run row11107Orientation.signs 13 0xb387b1966194a3b7b8a791a7a197b387a97191a7a19791a7a7b9) = box11107_1_gram0_run0 :=
  box11107_1_gram0_run0_eq

private def box11107_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_1_gram0_run0 0 0 3 9 (112690954108126) false).map Grid.toRows)
private def box11107_1_gram0_left : Option (Grid 12) := box11107_1_gram0_leftRows.map Grid.ofRows
private theorem box11107_1_gram0_left_eq : splitChild? row11107Orientation.signs box11107_1_gram0_run0 0 0 3 9 (112690954108126) false = box11107_1_gram0_left := by decide +kernel

private def box11107_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_1_gram0_run0 0 0 3 9 (112690954108126) true).map Grid.toRows)
private def box11107_1_gram0_right : Option (Grid 12) := box11107_1_gram0_rightRows.map Grid.ofRows
private theorem box11107_1_gram0_right_eq : splitChild? row11107Orientation.signs box11107_1_gram0_run0 0 0 3 9 (112690954108126) true = box11107_1_gram0_right := by decide +kernel

private def box11107_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_1_gram0_left.bind (run row11107Orientation.signs 18 0xb971b961b197b1a4b183b873b173b45343a1a34154baa397b387b593b4938193b8734391))).map Grid.toRows)
private def box11107_1_gram1_run0 : Option (Grid 12) := box11107_1_gram1_run0Rows.map Grid.ofRows
private theorem box11107_1_gram1_run0_eq : (box11107_1_gram0_left.bind (run row11107Orientation.signs 18 0xb971b961b197b1a4b183b873b173b45343a1a34154baa397b387b593b4938193b8734391)) = box11107_1_gram1_run0 := by decide +kernel

private theorem box11107_1_gram1_run : box11107_1_gram0_left.bind (run row11107Orientation.signs 18 0xb971b961b197b1a4b183b873b173b45343a1a34154baa397b387b593b4938193b8734391) = box11107_1_gram1_run0 :=
  box11107_1_gram1_run0_eq

def box11107_1_gram1 : Tree 12 := .close 18 0xb971b961b197b1a4b183b873b173b45343a1a34154baa397b387b593b4938193b8734391
private theorem box11107_1_gram1_checked : box11107_1_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box11107_1_gram1_run (by decide +kernel)

private def box11107_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_1_gram0_right.bind (run row11107Orientation.signs 9 0xb173b387b873b387b873b387b873b387b873))).map Grid.toRows)
private def box11107_1_gram2_run0 : Option (Grid 12) := box11107_1_gram2_run0Rows.map Grid.ofRows
private theorem box11107_1_gram2_run0_eq : (box11107_1_gram0_right.bind (run row11107Orientation.signs 9 0xb173b387b873b387b873b387b873b387b873)) = box11107_1_gram2_run0 := by decide +kernel

private theorem box11107_1_gram2_run : box11107_1_gram0_right.bind (run row11107Orientation.signs 9 0xb173b387b873b387b873b387b873b387b873) = box11107_1_gram2_run0 :=
  box11107_1_gram2_run0_eq

private def box11107_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_1_gram2_run0 0 0 3 9 (158793572483719) false).map Grid.toRows)
private def box11107_1_gram2_left : Option (Grid 12) := box11107_1_gram2_leftRows.map Grid.ofRows
private theorem box11107_1_gram2_left_eq : splitChild? row11107Orientation.signs box11107_1_gram2_run0 0 0 3 9 (158793572483719) false = box11107_1_gram2_left := by decide +kernel

private def box11107_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_1_gram2_run0 0 0 3 9 (158793572483719) true).map Grid.toRows)
private def box11107_1_gram2_right : Option (Grid 12) := box11107_1_gram2_rightRows.map Grid.ofRows
private theorem box11107_1_gram2_right_eq : splitChild? row11107Orientation.signs box11107_1_gram2_run0 0 0 3 9 (158793572483719) true = box11107_1_gram2_right := by decide +kernel

private def box11107_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_1_gram2_left.bind (run row11107Orientation.signs 6 0xb197b19691b3b19393b1b931))).map Grid.toRows)
private def box11107_1_gram3_run0 : Option (Grid 12) := box11107_1_gram3_run0Rows.map Grid.ofRows
private theorem box11107_1_gram3_run0_eq : (box11107_1_gram2_left.bind (run row11107Orientation.signs 6 0xb197b19691b3b19393b1b931)) = box11107_1_gram3_run0 := by decide +kernel

private theorem box11107_1_gram3_run : box11107_1_gram2_left.bind (run row11107Orientation.signs 6 0xb197b19691b3b19393b1b931) = box11107_1_gram3_run0 :=
  box11107_1_gram3_run0_eq

def box11107_1_gram3 : Tree 12 := .close 6 0xb197b19691b3b19393b1b931
private theorem box11107_1_gram3_checked : box11107_1_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11107_1_gram3_run (by decide +kernel)

private def box11107_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_1_gram2_right.bind (run row11107Orientation.signs 8 0xb971b96171b991a7b197a197b1939783))).map Grid.toRows)
private def box11107_1_gram4_run0 : Option (Grid 12) := box11107_1_gram4_run0Rows.map Grid.ofRows
private theorem box11107_1_gram4_run0_eq : (box11107_1_gram2_right.bind (run row11107Orientation.signs 8 0xb971b96171b991a7b197a197b1939783)) = box11107_1_gram4_run0 := by decide +kernel

private theorem box11107_1_gram4_run : box11107_1_gram2_right.bind (run row11107Orientation.signs 8 0xb971b96171b991a7b197a197b1939783) = box11107_1_gram4_run0 :=
  box11107_1_gram4_run0_eq

def box11107_1_gram4 : Tree 12 := .close 8 0xb971b96171b991a7b197a197b1939783
private theorem box11107_1_gram4_checked : box11107_1_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box11107_1_gram4_run (by decide +kernel)

def box11107_1_gram2 : Tree 12 := .split 9 0xb173b387b873b387b873b387b873b387b873 3 9 (158793572483719) box11107_1_gram3 box11107_1_gram4
private theorem box11107_1_gram2_checked : box11107_1_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_1_gram2_run box11107_1_gram2_left_eq box11107_1_gram2_right_eq box11107_1_gram3_checked box11107_1_gram4_checked

def box11107_1_gram0 : Tree 12 := .split 13 0xb387b1966194a3b7b8a791a7a197b387a97191a7a19791a7a7b9 3 9 (112690954108126) box11107_1_gram1 box11107_1_gram2
private theorem box11107_1_gram0_checked : box11107_1_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_1_start = true :=
  Tree.checkToFrom_split_eq box11107_1_gram0_run box11107_1_gram0_left_eq box11107_1_gram0_right_eq box11107_1_gram1_checked box11107_1_gram2_checked

def box11107_1 : CoherenceTree 12 := .box box11107_1_gram0

theorem box11107_1_checked : box11107_1.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11107_1_gram0)
    box11107_1_start_eq box11107_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
