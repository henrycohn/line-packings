module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11175_3_start : Option (Grid 12) := box11175_3_startRows.map Grid.ofRows
private theorem box11175_3_start_eq : (some (angleStart row11175Pattern row11175Cuts (204896190859312, 205265626766245))) = box11175_3_start := by decide +kernel

private def box11175_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_start.bind (run row11175Orientation.signs 13 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b173b7a9))).map Grid.toRows)
private def box11175_3_gram0_run0 : Option (Grid 12) := box11175_3_gram0_run0Rows.map Grid.ofRows
private theorem box11175_3_gram0_run0_eq : (box11175_3_start.bind (run row11175Orientation.signs 13 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b173b7a9)) = box11175_3_gram0_run0 := by decide +kernel

private theorem box11175_3_gram0_run : box11175_3_start.bind (run row11175Orientation.signs 13 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b173b7a9) = box11175_3_gram0_run0 :=
  box11175_3_gram0_run0_eq

private def box11175_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram0_run0 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11175_3_gram0_left : Option (Grid 12) := box11175_3_gram0_leftRows.map Grid.ofRows
private theorem box11175_3_gram0_left_eq : splitChild? row11175Orientation.signs box11175_3_gram0_run0 0 0 3 4 (100172743658291) false = box11175_3_gram0_left := by decide +kernel

private def box11175_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram0_run0 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11175_3_gram0_right : Option (Grid 12) := box11175_3_gram0_rightRows.map Grid.ofRows
private theorem box11175_3_gram0_right_eq : splitChild? row11175Orientation.signs box11175_3_gram0_run0 0 0 3 4 (100172743658291) true = box11175_3_gram0_right := by decide +kernel

private def box11175_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram0_left.bind (run row11175Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11175_3_gram1_run0 : Option (Grid 12) := box11175_3_gram1_run0Rows.map Grid.ofRows
private theorem box11175_3_gram1_run0_eq : (box11175_3_gram0_left.bind (run row11175Orientation.signs 3 0x321021404031)) = box11175_3_gram1_run0 := by decide +kernel

private theorem box11175_3_gram1_run : box11175_3_gram0_left.bind (run row11175Orientation.signs 3 0x321021404031) = box11175_3_gram1_run0 :=
  box11175_3_gram1_run0_eq

private def box11175_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram1_run0 0 0 3 6 (91254492208479) false).map Grid.toRows)
private def box11175_3_gram1_left : Option (Grid 12) := box11175_3_gram1_leftRows.map Grid.ofRows
private theorem box11175_3_gram1_left_eq : splitChild? row11175Orientation.signs box11175_3_gram1_run0 0 0 3 6 (91254492208479) false = box11175_3_gram1_left := by decide +kernel

private def box11175_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram1_run0 0 0 3 6 (91254492208479) true).map Grid.toRows)
private def box11175_3_gram1_right : Option (Grid 12) := box11175_3_gram1_rightRows.map Grid.ofRows
private theorem box11175_3_gram1_right_eq : splitChild? row11175Orientation.signs box11175_3_gram1_run0 0 0 3 6 (91254492208479) true = box11175_3_gram1_right := by decide +kernel

private def box11175_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram1_left.bind (run row11175Orientation.signs 1 0xb673))).map Grid.toRows)
private def box11175_3_gram2_run0 : Option (Grid 12) := box11175_3_gram2_run0Rows.map Grid.ofRows
private theorem box11175_3_gram2_run0_eq : (box11175_3_gram1_left.bind (run row11175Orientation.signs 1 0xb673)) = box11175_3_gram2_run0 := by decide +kernel

private theorem box11175_3_gram2_run : box11175_3_gram1_left.bind (run row11175Orientation.signs 1 0xb673) = box11175_3_gram2_run0 :=
  box11175_3_gram2_run0_eq

private def box11175_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram2_run0 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11175_3_gram2_left : Option (Grid 12) := box11175_3_gram2_leftRows.map Grid.ofRows
private theorem box11175_3_gram2_left_eq : splitChild? row11175Orientation.signs box11175_3_gram2_run0 0 0 3 4 (58500504407466) false = box11175_3_gram2_left := by decide +kernel

private def box11175_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram2_run0 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11175_3_gram2_right : Option (Grid 12) := box11175_3_gram2_rightRows.map Grid.ofRows
private theorem box11175_3_gram2_right_eq : splitChild? row11175Orientation.signs box11175_3_gram2_run0 0 0 3 4 (58500504407466) true = box11175_3_gram2_right := by decide +kernel

private def box11175_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram2_left.bind (run row11175Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11175_3_gram3_run0 : Option (Grid 12) := box11175_3_gram3_run0Rows.map Grid.ofRows
private theorem box11175_3_gram3_run0_eq : (box11175_3_gram2_left.bind (run row11175Orientation.signs 2 0x32404031)) = box11175_3_gram3_run0 := by decide +kernel

private theorem box11175_3_gram3_run : box11175_3_gram2_left.bind (run row11175Orientation.signs 2 0x32404031) = box11175_3_gram3_run0 :=
  box11175_3_gram3_run0_eq

private def box11175_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram3_run0 0 0 3 6 (54041378682560) false).map Grid.toRows)
private def box11175_3_gram3_left : Option (Grid 12) := box11175_3_gram3_leftRows.map Grid.ofRows
private theorem box11175_3_gram3_left_eq : splitChild? row11175Orientation.signs box11175_3_gram3_run0 0 0 3 6 (54041378682560) false = box11175_3_gram3_left := by decide +kernel

private def box11175_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_3_gram3_run0 0 0 3 6 (54041378682560) true).map Grid.toRows)
private def box11175_3_gram3_right : Option (Grid 12) := box11175_3_gram3_rightRows.map Grid.ofRows
private theorem box11175_3_gram3_right_eq : splitChild? row11175Orientation.signs box11175_3_gram3_run0 0 0 3 6 (54041378682560) true = box11175_3_gram3_right := by decide +kernel

private def box11175_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram3_left.bind (run row11175Orientation.signs 14 0xb653b65265323210216321303210216332102163b6713210b6732163))).map Grid.toRows)
private def box11175_3_gram4_run0 : Option (Grid 12) := box11175_3_gram4_run0Rows.map Grid.ofRows
private theorem box11175_3_gram4_run0_eq : (box11175_3_gram3_left.bind (run row11175Orientation.signs 14 0xb653b65265323210216321303210216332102163b6713210b6732163)) = box11175_3_gram4_run0 := by decide +kernel

private theorem box11175_3_gram4_run : box11175_3_gram3_left.bind (run row11175Orientation.signs 14 0xb653b65265323210216321303210216332102163b6713210b6732163) = box11175_3_gram4_run0 :=
  box11175_3_gram4_run0_eq

def box11175_3_gram4 : Tree 12 := .close 14 0xb653b65265323210216321303210216332102163b6713210b6732163
private theorem box11175_3_gram4_checked : box11175_3_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11175_3_gram4_run (by decide +kernel)

private def box11175_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram3_right.bind (run row11175Orientation.signs 7 0x8296862092b782b5b27172636031))).map Grid.toRows)
private def box11175_3_gram5_run0 : Option (Grid 12) := box11175_3_gram5_run0Rows.map Grid.ofRows
private theorem box11175_3_gram5_run0_eq : (box11175_3_gram3_right.bind (run row11175Orientation.signs 7 0x8296862092b782b5b27172636031)) = box11175_3_gram5_run0 := by decide +kernel

private theorem box11175_3_gram5_run : box11175_3_gram3_right.bind (run row11175Orientation.signs 7 0x8296862092b782b5b27172636031) = box11175_3_gram5_run0 :=
  box11175_3_gram5_run0_eq

def box11175_3_gram5 : Tree 12 := .close 7 0x8296862092b782b5b27172636031
private theorem box11175_3_gram5_checked : box11175_3_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_3_gram5_run (by decide +kernel)

def box11175_3_gram3 : Tree 12 := .split 2 0x32404031 3 6 (54041378682560) box11175_3_gram4 box11175_3_gram5
private theorem box11175_3_gram3_checked : box11175_3_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_3_gram3_run box11175_3_gram3_left_eq box11175_3_gram3_right_eq box11175_3_gram4_checked box11175_3_gram5_checked

private def box11175_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram2_right.bind (run row11175Orientation.signs 17 0x21b771b6b176b28572b37263b653b2538243b6528452653254323240214054204031))).map Grid.toRows)
private def box11175_3_gram6_run0 : Option (Grid 12) := box11175_3_gram6_run0Rows.map Grid.ofRows
private theorem box11175_3_gram6_run0_eq : (box11175_3_gram2_right.bind (run row11175Orientation.signs 17 0x21b771b6b176b28572b37263b653b2538243b6528452653254323240214054204031)) = box11175_3_gram6_run0 := by decide +kernel

private theorem box11175_3_gram6_run : box11175_3_gram2_right.bind (run row11175Orientation.signs 17 0x21b771b6b176b28572b37263b653b2538243b6528452653254323240214054204031) = box11175_3_gram6_run0 :=
  box11175_3_gram6_run0_eq

def box11175_3_gram6 : Tree 12 := .close 17 0x21b771b6b176b28572b37263b653b2538243b6528452653254323240214054204031
private theorem box11175_3_gram6_checked : box11175_3_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11175_3_gram6_run (by decide +kernel)

def box11175_3_gram2 : Tree 12 := .split 1 0xb673 3 4 (58500504407466) box11175_3_gram3 box11175_3_gram6
private theorem box11175_3_gram2_checked : box11175_3_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_3_gram2_run box11175_3_gram2_left_eq box11175_3_gram2_right_eq box11175_3_gram3_checked box11175_3_gram6_checked

private def box11175_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram1_right.bind (run row11175Orientation.signs 8 0xb17371b2b372b172b271726121303276))).map Grid.toRows)
private def box11175_3_gram7_run0 : Option (Grid 12) := box11175_3_gram7_run0Rows.map Grid.ofRows
private theorem box11175_3_gram7_run0_eq : (box11175_3_gram1_right.bind (run row11175Orientation.signs 8 0xb17371b2b372b172b271726121303276)) = box11175_3_gram7_run0 := by decide +kernel

private theorem box11175_3_gram7_run : box11175_3_gram1_right.bind (run row11175Orientation.signs 8 0xb17371b2b372b172b271726121303276) = box11175_3_gram7_run0 :=
  box11175_3_gram7_run0_eq

def box11175_3_gram7 : Tree 12 := .close 8 0xb17371b2b372b172b271726121303276
private theorem box11175_3_gram7_checked : box11175_3_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_3_gram7_run (by decide +kernel)

def box11175_3_gram1 : Tree 12 := .split 3 0x321021404031 3 6 (91254492208479) box11175_3_gram2 box11175_3_gram7
private theorem box11175_3_gram1_checked : box11175_3_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_3_gram1_run box11175_3_gram1_left_eq box11175_3_gram1_right_eq box11175_3_gram2_checked box11175_3_gram7_checked

private def box11175_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_3_gram0_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_3_gram8_run0 : Option (Grid 12) := box11175_3_gram8_run0Rows.map Grid.ofRows
private theorem box11175_3_gram8_run0_eq : (box11175_3_gram0_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_3_gram8_run0 := by decide +kernel

private theorem box11175_3_gram8_run : box11175_3_gram0_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_3_gram8_run0 :=
  box11175_3_gram8_run0_eq

def box11175_3_gram8 : Tree 12 := .close 1 0x3041
private theorem box11175_3_gram8_checked : box11175_3_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_3_gram8_run (by decide +kernel)

def box11175_3_gram0 : Tree 12 := .split 13 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b173b7a9 3 4 (100172743658291) box11175_3_gram1 box11175_3_gram8
private theorem box11175_3_gram0_checked : box11175_3_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_3_start = true :=
  Tree.checkToFrom_split_eq box11175_3_gram0_run box11175_3_gram0_left_eq box11175_3_gram0_right_eq box11175_3_gram1_checked box11175_3_gram8_checked

def box11175_3 : CoherenceTree 12 := .box box11175_3_gram0

theorem box11175_3_checked : box11175_3.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11175_3_gram0)
    box11175_3_start_eq box11175_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
