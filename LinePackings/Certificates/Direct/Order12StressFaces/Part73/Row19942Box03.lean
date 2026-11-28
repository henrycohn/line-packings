module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19942 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19942_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19942Pattern row19942Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box19942_3_start : Option (Grid 12) := box19942_3_startRows.map Grid.ofRows
private theorem box19942_3_start_eq : (some (angleStart row19942Pattern row19942Cuts (204896190859312, 205265626766245))) = box19942_3_start := by decide +kernel

private def box19942_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_start.bind (run row19942Orientation.signs 18 0x215321303210b265215321303210215365b221303210215321303210b3a86375b2652153))).map Grid.toRows)
private def box19942_3_gram0_run0 : Option (Grid 12) := box19942_3_gram0_run0Rows.map Grid.ofRows
private theorem box19942_3_gram0_run0_eq : (box19942_3_start.bind (run row19942Orientation.signs 18 0x215321303210b265215321303210215365b221303210215321303210b3a86375b2652153)) = box19942_3_gram0_run0 := by decide +kernel

private theorem box19942_3_gram0_run : box19942_3_start.bind (run row19942Orientation.signs 18 0x215321303210b265215321303210215365b221303210215321303210b3a86375b2652153) = box19942_3_gram0_run0 :=
  box19942_3_gram0_run0_eq

private def box19942_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram0_run0 0 0 1 11 (111046945961443) false).map Grid.toRows)
private def box19942_3_gram0_left : Option (Grid 12) := box19942_3_gram0_leftRows.map Grid.ofRows
private theorem box19942_3_gram0_left_eq : splitChild? row19942Orientation.signs box19942_3_gram0_run0 0 0 1 11 (111046945961443) false = box19942_3_gram0_left := by decide +kernel

private def box19942_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram0_run0 0 0 1 11 (111046945961443) true).map Grid.toRows)
private def box19942_3_gram0_right : Option (Grid 12) := box19942_3_gram0_rightRows.map Grid.ofRows
private theorem box19942_3_gram0_right_eq : splitChild? row19942Orientation.signs box19942_3_gram0_run0 0 0 1 11 (111046945961443) true = box19942_3_gram0_right := by decide +kernel

private def box19942_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_gram0_left.bind (run row19942Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19942_3_gram1_run0 : Option (Grid 12) := box19942_3_gram1_run0Rows.map Grid.ofRows
private theorem box19942_3_gram1_run0_eq : (box19942_3_gram0_left.bind (run row19942Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box19942_3_gram1_run0 := by decide +kernel

private theorem box19942_3_gram1_run : box19942_3_gram0_left.bind (run row19942Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box19942_3_gram1_run0 :=
  box19942_3_gram1_run0_eq

private def box19942_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram1_run0 0 0 3 11 (-126192800193955) false).map Grid.toRows)
private def box19942_3_gram1_left : Option (Grid 12) := box19942_3_gram1_leftRows.map Grid.ofRows
private theorem box19942_3_gram1_left_eq : splitChild? row19942Orientation.signs box19942_3_gram1_run0 0 0 3 11 (-126192800193955) false = box19942_3_gram1_left := by decide +kernel

private def box19942_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram1_run0 0 0 3 11 (-126192800193955) true).map Grid.toRows)
private def box19942_3_gram1_right : Option (Grid 12) := box19942_3_gram1_rightRows.map Grid.ofRows
private theorem box19942_3_gram1_right_eq : splitChild? row19942Orientation.signs box19942_3_gram1_run0 0 0 3 11 (-126192800193955) true = box19942_3_gram1_right := by decide +kernel

private theorem box19942_3_gram2_run : box19942_3_gram1_left.bind (run row19942Orientation.signs 0 0x0) = box19942_3_gram1_left :=
  run_from_zero row19942Orientation.signs 0 box19942_3_gram1_left

private def box19942_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram1_left 0 0 1 11 (63937605559042) false).map Grid.toRows)
private def box19942_3_gram2_left : Option (Grid 12) := box19942_3_gram2_leftRows.map Grid.ofRows
private theorem box19942_3_gram2_left_eq : splitChild? row19942Orientation.signs box19942_3_gram1_left 0 0 1 11 (63937605559042) false = box19942_3_gram2_left := by decide +kernel

private def box19942_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram1_left 0 0 1 11 (63937605559042) true).map Grid.toRows)
private def box19942_3_gram2_right : Option (Grid 12) := box19942_3_gram2_rightRows.map Grid.ofRows
private theorem box19942_3_gram2_right_eq : splitChild? row19942Orientation.signs box19942_3_gram1_left 0 0 1 11 (63937605559042) true = box19942_3_gram2_right := by decide +kernel

private def box19942_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_gram2_left.bind (run row19942Orientation.signs 16 0x21535362213032102153536221303210215353622130321021b5b26565b2b251))).map Grid.toRows)
private def box19942_3_gram3_run0 : Option (Grid 12) := box19942_3_gram3_run0Rows.map Grid.ofRows
private theorem box19942_3_gram3_run0_eq : (box19942_3_gram2_left.bind (run row19942Orientation.signs 16 0x21535362213032102153536221303210215353622130321021b5b26565b2b251)) = box19942_3_gram3_run0 := by decide +kernel

private theorem box19942_3_gram3_run : box19942_3_gram2_left.bind (run row19942Orientation.signs 16 0x21535362213032102153536221303210215353622130321021b5b26565b2b251) = box19942_3_gram3_run0 :=
  box19942_3_gram3_run0_eq

def box19942_3_gram3 : Tree 12 := .close 16 0x21535362213032102153536221303210215353622130321021b5b26565b2b251
private theorem box19942_3_gram3_checked : box19942_3_gram3.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box19942_3_gram3_run (by decide +kernel)

private theorem box19942_3_gram4_run : box19942_3_gram2_right.bind (run row19942Orientation.signs 0 0x0) = box19942_3_gram2_right :=
  run_from_zero row19942Orientation.signs 0 box19942_3_gram2_right

private def box19942_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram2_right 0 0 3 11 (-160136072541630) false).map Grid.toRows)
private def box19942_3_gram4_left : Option (Grid 12) := box19942_3_gram4_leftRows.map Grid.ofRows
private theorem box19942_3_gram4_left_eq : splitChild? row19942Orientation.signs box19942_3_gram2_right 0 0 3 11 (-160136072541630) false = box19942_3_gram4_left := by decide +kernel

private def box19942_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_3_gram2_right 0 0 3 11 (-160136072541630) true).map Grid.toRows)
private def box19942_3_gram4_right : Option (Grid 12) := box19942_3_gram4_rightRows.map Grid.ofRows
private theorem box19942_3_gram4_right_eq : splitChild? row19942Orientation.signs box19942_3_gram2_right 0 0 3 11 (-160136072541630) true = box19942_3_gram4_right := by decide +kernel

private def box19942_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_gram4_left.bind (run row19942Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19942_3_gram5_run0 : Option (Grid 12) := box19942_3_gram5_run0Rows.map Grid.ofRows
private theorem box19942_3_gram5_run0_eq : (box19942_3_gram4_left.bind (run row19942Orientation.signs 1 0xb031)) = box19942_3_gram5_run0 := by decide +kernel

private theorem box19942_3_gram5_run : box19942_3_gram4_left.bind (run row19942Orientation.signs 1 0xb031) = box19942_3_gram5_run0 :=
  box19942_3_gram5_run0_eq

def box19942_3_gram5 : Tree 12 := .close 1 0xb031
private theorem box19942_3_gram5_checked : box19942_3_gram5.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box19942_3_gram5_run (by decide +kernel)

private def box19942_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_gram4_right.bind (run row19942Orientation.signs 10 0x31202153536232102153536232102153536263b7))).map Grid.toRows)
private def box19942_3_gram6_run0 : Option (Grid 12) := box19942_3_gram6_run0Rows.map Grid.ofRows
private theorem box19942_3_gram6_run0_eq : (box19942_3_gram4_right.bind (run row19942Orientation.signs 10 0x31202153536232102153536232102153536263b7)) = box19942_3_gram6_run0 := by decide +kernel

private theorem box19942_3_gram6_run : box19942_3_gram4_right.bind (run row19942Orientation.signs 10 0x31202153536232102153536232102153536263b7) = box19942_3_gram6_run0 :=
  box19942_3_gram6_run0_eq

def box19942_3_gram6 : Tree 12 := .close 10 0x31202153536232102153536232102153536263b7
private theorem box19942_3_gram6_checked : box19942_3_gram6.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box19942_3_gram6_run (by decide +kernel)

def box19942_3_gram4 : Tree 12 := .split 0 0x0 3 11 (-160136072541630) box19942_3_gram5 box19942_3_gram6
private theorem box19942_3_gram4_checked : box19942_3_gram4.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box19942_3_gram4_run box19942_3_gram4_left_eq box19942_3_gram4_right_eq box19942_3_gram5_checked box19942_3_gram6_checked

def box19942_3_gram2 : Tree 12 := .split 0 0x0 1 11 (63937605559042) box19942_3_gram3 box19942_3_gram4
private theorem box19942_3_gram2_checked : box19942_3_gram2.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box19942_3_gram2_run box19942_3_gram2_left_eq box19942_3_gram2_right_eq box19942_3_gram3_checked box19942_3_gram4_checked

private def box19942_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_gram1_right.bind (run row19942Orientation.signs 11 0xb632b3212130632032b66375b2535362653263b863b7))).map Grid.toRows)
private def box19942_3_gram7_run0 : Option (Grid 12) := box19942_3_gram7_run0Rows.map Grid.ofRows
private theorem box19942_3_gram7_run0_eq : (box19942_3_gram1_right.bind (run row19942Orientation.signs 11 0xb632b3212130632032b66375b2535362653263b863b7)) = box19942_3_gram7_run0 := by decide +kernel

private theorem box19942_3_gram7_run : box19942_3_gram1_right.bind (run row19942Orientation.signs 11 0xb632b3212130632032b66375b2535362653263b863b7) = box19942_3_gram7_run0 :=
  box19942_3_gram7_run0_eq

def box19942_3_gram7 : Tree 12 := .close 11 0xb632b3212130632032b66375b2535362653263b863b7
private theorem box19942_3_gram7_checked : box19942_3_gram7.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box19942_3_gram7_run (by decide +kernel)

def box19942_3_gram1 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 3 11 (-126192800193955) box19942_3_gram2 box19942_3_gram7
private theorem box19942_3_gram1_checked : box19942_3_gram1.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19942_3_gram1_run box19942_3_gram1_left_eq box19942_3_gram1_right_eq box19942_3_gram2_checked box19942_3_gram7_checked

private def box19942_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_3_gram0_right.bind (run row19942Orientation.signs 16 0x1053536265325021213063203210215353626052321063b7b351502121303210))).map Grid.toRows)
private def box19942_3_gram8_run0 : Option (Grid 12) := box19942_3_gram8_run0Rows.map Grid.ofRows
private theorem box19942_3_gram8_run0_eq : (box19942_3_gram0_right.bind (run row19942Orientation.signs 16 0x1053536265325021213063203210215353626052321063b7b351502121303210)) = box19942_3_gram8_run0 := by decide +kernel

private theorem box19942_3_gram8_run : box19942_3_gram0_right.bind (run row19942Orientation.signs 16 0x1053536265325021213063203210215353626052321063b7b351502121303210) = box19942_3_gram8_run0 :=
  box19942_3_gram8_run0_eq

def box19942_3_gram8 : Tree 12 := .close 16 0x1053536265325021213063203210215353626052321063b7b351502121303210
private theorem box19942_3_gram8_checked : box19942_3_gram8.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box19942_3_gram8_run (by decide +kernel)

def box19942_3_gram0 : Tree 12 := .split 18 0x215321303210b265215321303210215365b221303210215321303210b3a86375b2652153 1 11 (111046945961443) box19942_3_gram1 box19942_3_gram8
private theorem box19942_3_gram0_checked : box19942_3_gram0.checkToFrom row19942Orientation.signs (fun _ => false) box19942_3_start = true :=
  Tree.checkToFrom_split_eq box19942_3_gram0_run box19942_3_gram0_left_eq box19942_3_gram0_right_eq box19942_3_gram1_checked box19942_3_gram8_checked

def box19942_3 : CoherenceTree 12 := .box box19942_3_gram0

theorem box19942_3_checked : box19942_3.withAngles row19942Pattern row19942Orientation.signs row19942Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19942Pattern) (s := row19942Orientation.signs) (cuts := row19942Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box19942_3_gram0)
    box19942_3_start_eq box19942_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
