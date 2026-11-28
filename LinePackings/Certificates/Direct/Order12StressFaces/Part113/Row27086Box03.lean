module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27086_3_start : Option (Grid 12) := box27086_3_startRows.map Grid.ofRows
private theorem box27086_3_start_eq : (some (angleStart row27086Pattern row27086Cuts (204896190859312, 205265626766245))) = box27086_3_start := by decide +kernel

private def box27086_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_start.bind (run row27086Orientation.signs 9 0xa2533210215064baa0b4a0438091b0419041))).map Grid.toRows)
private def box27086_3_gram0_run0 : Option (Grid 12) := box27086_3_gram0_run0Rows.map Grid.ofRows
private theorem box27086_3_gram0_run0_eq : (box27086_3_start.bind (run row27086Orientation.signs 9 0xa2533210215064baa0b4a0438091b0419041)) = box27086_3_gram0_run0 := by decide +kernel

private theorem box27086_3_gram0_run : box27086_3_start.bind (run row27086Orientation.signs 9 0xa2533210215064baa0b4a0438091b0419041) = box27086_3_gram0_run0 :=
  box27086_3_gram0_run0_eq

private def box27086_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram0_run0 0 0 0 6 (111297902517916) false).map Grid.toRows)
private def box27086_3_gram0_left : Option (Grid 12) := box27086_3_gram0_leftRows.map Grid.ofRows
private theorem box27086_3_gram0_left_eq : splitChild? row27086Orientation.signs box27086_3_gram0_run0 0 0 0 6 (111297902517916) false = box27086_3_gram0_left := by decide +kernel

private def box27086_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram0_run0 0 0 0 6 (111297902517916) true).map Grid.toRows)
private def box27086_3_gram0_right : Option (Grid 12) := box27086_3_gram0_rightRows.map Grid.ofRows
private theorem box27086_3_gram0_right_eq : splitChild? row27086Orientation.signs box27086_3_gram0_run0 0 0 0 6 (111297902517916) true = box27086_3_gram0_right := by decide +kernel

private def box27086_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram0_left.bind (run row27086Orientation.signs 11 0x30a880a6a08680a3a083a06260a880a6a08380a6a062))).map Grid.toRows)
private def box27086_3_gram1_run0 : Option (Grid 12) := box27086_3_gram1_run0Rows.map Grid.ofRows
private theorem box27086_3_gram1_run0_eq : (box27086_3_gram0_left.bind (run row27086Orientation.signs 11 0x30a880a6a08680a3a083a06260a880a6a08380a6a062)) = box27086_3_gram1_run0 := by decide +kernel

private theorem box27086_3_gram1_run : box27086_3_gram0_left.bind (run row27086Orientation.signs 11 0x30a880a6a08680a3a083a06260a880a6a08380a6a062) = box27086_3_gram1_run0 :=
  box27086_3_gram1_run0_eq

def box27086_3_gram1 : Tree 12 := .close 11 0x30a880a6a08680a3a083a06260a880a6a08380a6a062
private theorem box27086_3_gram1_checked : box27086_3_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27086_3_gram1_run (by decide +kernel)

private def box27086_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062))).map Grid.toRows)
private def box27086_3_gram2_run0 : Option (Grid 12) := box27086_3_gram2_run0Rows.map Grid.ofRows
private theorem box27086_3_gram2_run0_eq : (box27086_3_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062)) = box27086_3_gram2_run0 := by decide +kernel

private theorem box27086_3_gram2_run : box27086_3_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062) = box27086_3_gram2_run0 :=
  box27086_3_gram2_run0_eq

private def box27086_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram2_run0 0 0 4 6 (-126192800193955) false).map Grid.toRows)
private def box27086_3_gram2_left : Option (Grid 12) := box27086_3_gram2_leftRows.map Grid.ofRows
private theorem box27086_3_gram2_left_eq : splitChild? row27086Orientation.signs box27086_3_gram2_run0 0 0 4 6 (-126192800193955) false = box27086_3_gram2_left := by decide +kernel

private def box27086_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram2_run0 0 0 4 6 (-126192800193955) true).map Grid.toRows)
private def box27086_3_gram2_right : Option (Grid 12) := box27086_3_gram2_rightRows.map Grid.ofRows
private theorem box27086_3_gram2_right_eq : splitChild? row27086Orientation.signs box27086_3_gram2_run0 0 0 4 6 (-126192800193955) true = box27086_3_gram2_right := by decide +kernel

private def box27086_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram2_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_3_gram3_run0 : Option (Grid 12) := box27086_3_gram3_run0Rows.map Grid.ofRows
private theorem box27086_3_gram3_run0_eq : (box27086_3_gram2_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_3_gram3_run0 := by decide +kernel

private theorem box27086_3_gram3_run : box27086_3_gram2_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_3_gram3_run0 :=
  box27086_3_gram3_run0_eq

private def box27086_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram3_run0 0 0 0 6 (158281764642080) false).map Grid.toRows)
private def box27086_3_gram3_left : Option (Grid 12) := box27086_3_gram3_leftRows.map Grid.ofRows
private theorem box27086_3_gram3_left_eq : splitChild? row27086Orientation.signs box27086_3_gram3_run0 0 0 0 6 (158281764642080) false = box27086_3_gram3_left := by decide +kernel

private def box27086_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram3_run0 0 0 0 6 (158281764642080) true).map Grid.toRows)
private def box27086_3_gram3_right : Option (Grid 12) := box27086_3_gram3_rightRows.map Grid.ofRows
private theorem box27086_3_gram3_right_eq : splitChild? row27086Orientation.signs box27086_3_gram3_run0 0 0 0 6 (158281764642080) true = box27086_3_gram3_right := by decide +kernel

private def box27086_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram3_left.bind (run row27086Orientation.signs 9 0xa983a940a3409340931090b6b0a460a4a062))).map Grid.toRows)
private def box27086_3_gram4_run0 : Option (Grid 12) := box27086_3_gram4_run0Rows.map Grid.ofRows
private theorem box27086_3_gram4_run0_eq : (box27086_3_gram3_left.bind (run row27086Orientation.signs 9 0xa983a940a3409340931090b6b0a460a4a062)) = box27086_3_gram4_run0 := by decide +kernel

private theorem box27086_3_gram4_run : box27086_3_gram3_left.bind (run row27086Orientation.signs 9 0xa983a940a3409340931090b6b0a460a4a062) = box27086_3_gram4_run0 :=
  box27086_3_gram4_run0_eq

def box27086_3_gram4 : Tree 12 := .close 9 0xa983a940a3409340931090b6b0a460a4a062
private theorem box27086_3_gram4_checked : box27086_3_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27086_3_gram4_run (by decide +kernel)

private def box27086_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram3_right.bind (run row27086Orientation.signs 26 0x96b565a3a54242319521652154216321214042303210329442319321213032103294423193212190321063a890b6216061406120))).map Grid.toRows)
private def box27086_3_gram5_run0 : Option (Grid 12) := box27086_3_gram5_run0Rows.map Grid.ofRows
private theorem box27086_3_gram5_run0_eq : (box27086_3_gram3_right.bind (run row27086Orientation.signs 26 0x96b565a3a54242319521652154216321214042303210329442319321213032103294423193212190321063a890b6216061406120)) = box27086_3_gram5_run0 := by decide +kernel

private theorem box27086_3_gram5_run : box27086_3_gram3_right.bind (run row27086Orientation.signs 26 0x96b565a3a54242319521652154216321214042303210329442319321213032103294423193212190321063a890b6216061406120) = box27086_3_gram5_run0 :=
  box27086_3_gram5_run0_eq

def box27086_3_gram5 : Tree 12 := .close 26 0x96b565a3a54242319521652154216321214042303210329442319321213032103294423193212190321063a890b6216061406120
private theorem box27086_3_gram5_checked : box27086_3_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27086_3_gram5_run (by decide +kernel)

def box27086_3_gram3 : Tree 12 := .split 1 0x42a6 0 6 (158281764642080) box27086_3_gram4 box27086_3_gram5
private theorem box27086_3_gram3_checked : box27086_3_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27086_3_gram3_run box27086_3_gram3_left_eq box27086_3_gram3_right_eq box27086_3_gram4_checked box27086_3_gram5_checked

private def box27086_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram2_right.bind (run row27086Orientation.signs 3 0x42a690a4a964))).map Grid.toRows)
private def box27086_3_gram6_run0 : Option (Grid 12) := box27086_3_gram6_run0Rows.map Grid.ofRows
private theorem box27086_3_gram6_run0_eq : (box27086_3_gram2_right.bind (run row27086Orientation.signs 3 0x42a690a4a964)) = box27086_3_gram6_run0 := by decide +kernel

private theorem box27086_3_gram6_run : box27086_3_gram2_right.bind (run row27086Orientation.signs 3 0x42a690a4a964) = box27086_3_gram6_run0 :=
  box27086_3_gram6_run0_eq

private def box27086_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram6_run0 0 0 0 6 (164531452320736) false).map Grid.toRows)
private def box27086_3_gram6_left : Option (Grid 12) := box27086_3_gram6_leftRows.map Grid.ofRows
private theorem box27086_3_gram6_left_eq : splitChild? row27086Orientation.signs box27086_3_gram6_run0 0 0 0 6 (164531452320736) false = box27086_3_gram6_left := by decide +kernel

private def box27086_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_3_gram6_run0 0 0 0 6 (164531452320736) true).map Grid.toRows)
private def box27086_3_gram6_right : Option (Grid 12) := box27086_3_gram6_rightRows.map Grid.ofRows
private theorem box27086_3_gram6_right_eq : splitChild? row27086Orientation.signs box27086_3_gram6_run0 0 0 0 6 (164531452320736) true = box27086_3_gram6_right := by decide +kernel

private def box27086_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram6_left.bind (run row27086Orientation.signs 3 0x60b4b0a4a062))).map Grid.toRows)
private def box27086_3_gram7_run0 : Option (Grid 12) := box27086_3_gram7_run0Rows.map Grid.ofRows
private theorem box27086_3_gram7_run0_eq : (box27086_3_gram6_left.bind (run row27086Orientation.signs 3 0x60b4b0a4a062)) = box27086_3_gram7_run0 := by decide +kernel

private theorem box27086_3_gram7_run : box27086_3_gram6_left.bind (run row27086Orientation.signs 3 0x60b4b0a4a062) = box27086_3_gram7_run0 :=
  box27086_3_gram7_run0_eq

def box27086_3_gram7 : Tree 12 := .close 3 0x60b4b0a4a062
private theorem box27086_3_gram7_checked : box27086_3_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27086_3_gram7_run (by decide +kernel)

private def box27086_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_3_gram6_right.bind (run row27086Orientation.signs 19 0x4230321042baa2943294b26442319321219093404210321064ba92a6ba962190a94090b6b260))).map Grid.toRows)
private def box27086_3_gram8_run0 : Option (Grid 12) := box27086_3_gram8_run0Rows.map Grid.ofRows
private theorem box27086_3_gram8_run0_eq : (box27086_3_gram6_right.bind (run row27086Orientation.signs 19 0x4230321042baa2943294b26442319321219093404210321064ba92a6ba962190a94090b6b260)) = box27086_3_gram8_run0 := by decide +kernel

private theorem box27086_3_gram8_run : box27086_3_gram6_right.bind (run row27086Orientation.signs 19 0x4230321042baa2943294b26442319321219093404210321064ba92a6ba962190a94090b6b260) = box27086_3_gram8_run0 :=
  box27086_3_gram8_run0_eq

def box27086_3_gram8 : Tree 12 := .close 19 0x4230321042baa2943294b26442319321219093404210321064ba92a6ba962190a94090b6b260
private theorem box27086_3_gram8_checked : box27086_3_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27086_3_gram8_run (by decide +kernel)

def box27086_3_gram6 : Tree 12 := .split 3 0x42a690a4a964 0 6 (164531452320736) box27086_3_gram7 box27086_3_gram8
private theorem box27086_3_gram6_checked : box27086_3_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27086_3_gram6_run box27086_3_gram6_left_eq box27086_3_gram6_right_eq box27086_3_gram7_checked box27086_3_gram8_checked

def box27086_3_gram2 : Tree 12 := .split 3 0xb0a4b062a062 4 6 (-126192800193955) box27086_3_gram3 box27086_3_gram6
private theorem box27086_3_gram2_checked : box27086_3_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_3_gram2_run box27086_3_gram2_left_eq box27086_3_gram2_right_eq box27086_3_gram3_checked box27086_3_gram6_checked

def box27086_3_gram0 : Tree 12 := .split 9 0xa2533210215064baa0b4a0438091b0419041 0 6 (111297902517916) box27086_3_gram1 box27086_3_gram2
private theorem box27086_3_gram0_checked : box27086_3_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_3_start = true :=
  Tree.checkToFrom_split_eq box27086_3_gram0_run box27086_3_gram0_left_eq box27086_3_gram0_right_eq box27086_3_gram1_checked box27086_3_gram2_checked

def box27086_3 : CoherenceTree 12 := .box box27086_3_gram0

theorem box27086_3_checked : box27086_3.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27086_3_gram0)
    box27086_3_start_eq box27086_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
