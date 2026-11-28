module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27086_4_start : Option (Grid 12) := box27086_4_startRows.map Grid.ofRows
private theorem box27086_4_start_eq : (some (angleStart row27086Pattern row27086Cuts (205265626766245, 205635062673177))) = box27086_4_start := by decide +kernel

private def box27086_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_start.bind (run row27086Orientation.signs 10 0xa2533210215064baa0b4a04384918091b0419041))).map Grid.toRows)
private def box27086_4_gram0_run0 : Option (Grid 12) := box27086_4_gram0_run0Rows.map Grid.ofRows
private theorem box27086_4_gram0_run0_eq : (box27086_4_start.bind (run row27086Orientation.signs 10 0xa2533210215064baa0b4a04384918091b0419041)) = box27086_4_gram0_run0 := by decide +kernel

private theorem box27086_4_gram0_run : box27086_4_start.bind (run row27086Orientation.signs 10 0xa2533210215064baa0b4a04384918091b0419041) = box27086_4_gram0_run0 :=
  box27086_4_gram0_run0_eq

private def box27086_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram0_run0 0 0 0 6 (112404814258896) false).map Grid.toRows)
private def box27086_4_gram0_left : Option (Grid 12) := box27086_4_gram0_leftRows.map Grid.ofRows
private theorem box27086_4_gram0_left_eq : splitChild? row27086Orientation.signs box27086_4_gram0_run0 0 0 0 6 (112404814258896) false = box27086_4_gram0_left := by decide +kernel

private def box27086_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram0_run0 0 0 0 6 (112404814258896) true).map Grid.toRows)
private def box27086_4_gram0_right : Option (Grid 12) := box27086_4_gram0_rightRows.map Grid.ofRows
private theorem box27086_4_gram0_right_eq : splitChild? row27086Orientation.signs box27086_4_gram0_run0 0 0 0 6 (112404814258896) true = box27086_4_gram0_right := by decide +kernel

private def box27086_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram0_left.bind (run row27086Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27086_4_gram1_run0 : Option (Grid 12) := box27086_4_gram1_run0Rows.map Grid.ofRows
private theorem box27086_4_gram1_run0_eq : (box27086_4_gram0_left.bind (run row27086Orientation.signs 1 0x9062)) = box27086_4_gram1_run0 := by decide +kernel

private theorem box27086_4_gram1_run : box27086_4_gram0_left.bind (run row27086Orientation.signs 1 0x9062) = box27086_4_gram1_run0 :=
  box27086_4_gram1_run0_eq

private def box27086_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram1_run0 0 0 4 6 (-126825762067799) false).map Grid.toRows)
private def box27086_4_gram1_left : Option (Grid 12) := box27086_4_gram1_leftRows.map Grid.ofRows
private theorem box27086_4_gram1_left_eq : splitChild? row27086Orientation.signs box27086_4_gram1_run0 0 0 4 6 (-126825762067799) false = box27086_4_gram1_left := by decide +kernel

private def box27086_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram1_run0 0 0 4 6 (-126825762067799) true).map Grid.toRows)
private def box27086_4_gram1_right : Option (Grid 12) := box27086_4_gram1_rightRows.map Grid.ofRows
private theorem box27086_4_gram1_right_eq : splitChild? row27086Orientation.signs box27086_4_gram1_run0 0 0 4 6 (-126825762067799) true = box27086_4_gram1_right := by decide +kernel

private def box27086_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram1_left.bind (run row27086Orientation.signs 3 0x60a4a0626094))).map Grid.toRows)
private def box27086_4_gram2_run0 : Option (Grid 12) := box27086_4_gram2_run0Rows.map Grid.ofRows
private theorem box27086_4_gram2_run0_eq : (box27086_4_gram1_left.bind (run row27086Orientation.signs 3 0x60a4a0626094)) = box27086_4_gram2_run0 := by decide +kernel

private theorem box27086_4_gram2_run : box27086_4_gram1_left.bind (run row27086Orientation.signs 3 0x60a4a0626094) = box27086_4_gram2_run0 :=
  box27086_4_gram2_run0_eq

def box27086_4_gram2 : Tree 12 := .close 3 0x60a4a0626094
private theorem box27086_4_gram2_checked : box27086_4_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_4_gram2_run (by decide +kernel)

private def box27086_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram1_right.bind (run row27086Orientation.signs 3 0x806480438460))).map Grid.toRows)
private def box27086_4_gram3_run0 : Option (Grid 12) := box27086_4_gram3_run0Rows.map Grid.ofRows
private theorem box27086_4_gram3_run0_eq : (box27086_4_gram1_right.bind (run row27086Orientation.signs 3 0x806480438460)) = box27086_4_gram3_run0 := by decide +kernel

private theorem box27086_4_gram3_run : box27086_4_gram1_right.bind (run row27086Orientation.signs 3 0x806480438460) = box27086_4_gram3_run0 :=
  box27086_4_gram3_run0_eq

def box27086_4_gram3 : Tree 12 := .close 3 0x806480438460
private theorem box27086_4_gram3_checked : box27086_4_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_4_gram3_run (by decide +kernel)

def box27086_4_gram1 : Tree 12 := .split 1 0x9062 4 6 (-126825762067799) box27086_4_gram2 box27086_4_gram3
private theorem box27086_4_gram1_checked : box27086_4_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_4_gram1_run box27086_4_gram1_left_eq box27086_4_gram1_right_eq box27086_4_gram2_checked box27086_4_gram3_checked

private def box27086_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062))).map Grid.toRows)
private def box27086_4_gram4_run0 : Option (Grid 12) := box27086_4_gram4_run0Rows.map Grid.ofRows
private theorem box27086_4_gram4_run0_eq : (box27086_4_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062)) = box27086_4_gram4_run0 := by decide +kernel

private theorem box27086_4_gram4_run : box27086_4_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062) = box27086_4_gram4_run0 :=
  box27086_4_gram4_run0_eq

private def box27086_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram4_run0 0 0 4 6 (-126825762067799) false).map Grid.toRows)
private def box27086_4_gram4_left : Option (Grid 12) := box27086_4_gram4_leftRows.map Grid.ofRows
private theorem box27086_4_gram4_left_eq : splitChild? row27086Orientation.signs box27086_4_gram4_run0 0 0 4 6 (-126825762067799) false = box27086_4_gram4_left := by decide +kernel

private def box27086_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram4_run0 0 0 4 6 (-126825762067799) true).map Grid.toRows)
private def box27086_4_gram4_right : Option (Grid 12) := box27086_4_gram4_rightRows.map Grid.ofRows
private theorem box27086_4_gram4_right_eq : splitChild? row27086Orientation.signs box27086_4_gram4_run0 0 0 4 6 (-126825762067799) true = box27086_4_gram4_right := by decide +kernel

private def box27086_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram4_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_4_gram5_run0 : Option (Grid 12) := box27086_4_gram5_run0Rows.map Grid.ofRows
private theorem box27086_4_gram5_run0_eq : (box27086_4_gram4_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_4_gram5_run0 := by decide +kernel

private theorem box27086_4_gram5_run : box27086_4_gram4_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_4_gram5_run0 :=
  box27086_4_gram5_run0_eq

private def box27086_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram5_run0 0 0 0 6 (159019938466036) false).map Grid.toRows)
private def box27086_4_gram5_left : Option (Grid 12) := box27086_4_gram5_leftRows.map Grid.ofRows
private theorem box27086_4_gram5_left_eq : splitChild? row27086Orientation.signs box27086_4_gram5_run0 0 0 0 6 (159019938466036) false = box27086_4_gram5_left := by decide +kernel

private def box27086_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram5_run0 0 0 0 6 (159019938466036) true).map Grid.toRows)
private def box27086_4_gram5_right : Option (Grid 12) := box27086_4_gram5_rightRows.map Grid.ofRows
private theorem box27086_4_gram5_right_eq : splitChild? row27086Orientation.signs box27086_4_gram5_run0 0 0 0 6 (159019938466036) true = box27086_4_gram5_right := by decide +kernel

private def box27086_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram5_left.bind (run row27086Orientation.signs 14 0xa984a98384a0a8908490a940a3409340931090b6b0a460a480a3a062))).map Grid.toRows)
private def box27086_4_gram6_run0 : Option (Grid 12) := box27086_4_gram6_run0Rows.map Grid.ofRows
private theorem box27086_4_gram6_run0_eq : (box27086_4_gram5_left.bind (run row27086Orientation.signs 14 0xa984a98384a0a8908490a940a3409340931090b6b0a460a480a3a062)) = box27086_4_gram6_run0 := by decide +kernel

private theorem box27086_4_gram6_run : box27086_4_gram5_left.bind (run row27086Orientation.signs 14 0xa984a98384a0a8908490a940a3409340931090b6b0a460a480a3a062) = box27086_4_gram6_run0 :=
  box27086_4_gram6_run0_eq

def box27086_4_gram6 : Tree 12 := .close 14 0xa984a98384a0a8908490a940a3409340931090b6b0a460a480a3a062
private theorem box27086_4_gram6_checked : box27086_4_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_4_gram6_run (by decide +kernel)

private def box27086_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram5_right.bind (run row27086Orientation.signs 21 0x52b6b2a442316521213032103294423193212140213032103294423193212190321090b6216061406120))).map Grid.toRows)
private def box27086_4_gram7_run0 : Option (Grid 12) := box27086_4_gram7_run0Rows.map Grid.ofRows
private theorem box27086_4_gram7_run0_eq : (box27086_4_gram5_right.bind (run row27086Orientation.signs 21 0x52b6b2a442316521213032103294423193212140213032103294423193212190321090b6216061406120)) = box27086_4_gram7_run0 := by decide +kernel

private theorem box27086_4_gram7_run : box27086_4_gram5_right.bind (run row27086Orientation.signs 21 0x52b6b2a442316521213032103294423193212140213032103294423193212190321090b6216061406120) = box27086_4_gram7_run0 :=
  box27086_4_gram7_run0_eq

def box27086_4_gram7 : Tree 12 := .close 21 0x52b6b2a442316521213032103294423193212140213032103294423193212190321090b6216061406120
private theorem box27086_4_gram7_checked : box27086_4_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27086_4_gram7_run (by decide +kernel)

def box27086_4_gram5 : Tree 12 := .split 1 0x42a6 0 6 (159019938466036) box27086_4_gram6 box27086_4_gram7
private theorem box27086_4_gram5_checked : box27086_4_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_4_gram5_run box27086_4_gram5_left_eq box27086_4_gram5_right_eq box27086_4_gram6_checked box27086_4_gram7_checked

private def box27086_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram4_right.bind (run row27086Orientation.signs 3 0x42a690a4a964))).map Grid.toRows)
private def box27086_4_gram8_run0 : Option (Grid 12) := box27086_4_gram8_run0Rows.map Grid.ofRows
private theorem box27086_4_gram8_run0_eq : (box27086_4_gram4_right.bind (run row27086Orientation.signs 3 0x42a690a4a964)) = box27086_4_gram8_run0 := by decide +kernel

private theorem box27086_4_gram8_run : box27086_4_gram4_right.bind (run row27086Orientation.signs 3 0x42a690a4a964) = box27086_4_gram8_run0 :=
  box27086_4_gram8_run0_eq

private def box27086_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram8_run0 0 0 0 6 (161856148004512) false).map Grid.toRows)
private def box27086_4_gram8_left : Option (Grid 12) := box27086_4_gram8_leftRows.map Grid.ofRows
private theorem box27086_4_gram8_left_eq : splitChild? row27086Orientation.signs box27086_4_gram8_run0 0 0 0 6 (161856148004512) false = box27086_4_gram8_left := by decide +kernel

private def box27086_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_4_gram8_run0 0 0 0 6 (161856148004512) true).map Grid.toRows)
private def box27086_4_gram8_right : Option (Grid 12) := box27086_4_gram8_rightRows.map Grid.ofRows
private theorem box27086_4_gram8_right_eq : splitChild? row27086Orientation.signs box27086_4_gram8_run0 0 0 0 6 (161856148004512) true = box27086_4_gram8_right := by decide +kernel

private def box27086_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram8_left.bind (run row27086Orientation.signs 3 0x60b4b0a4a062))).map Grid.toRows)
private def box27086_4_gram9_run0 : Option (Grid 12) := box27086_4_gram9_run0Rows.map Grid.ofRows
private theorem box27086_4_gram9_run0_eq : (box27086_4_gram8_left.bind (run row27086Orientation.signs 3 0x60b4b0a4a062)) = box27086_4_gram9_run0 := by decide +kernel

private theorem box27086_4_gram9_run : box27086_4_gram8_left.bind (run row27086Orientation.signs 3 0x60b4b0a4a062) = box27086_4_gram9_run0 :=
  box27086_4_gram9_run0_eq

def box27086_4_gram9 : Tree 12 := .close 3 0x60b4b0a4a062
private theorem box27086_4_gram9_checked : box27086_4_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27086_4_gram9_run (by decide +kernel)

private def box27086_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_4_gram8_right.bind (run row27086Orientation.signs 15 0x3240423042a632944231932121904210321064ba92a6ba962190a94090b6))).map Grid.toRows)
private def box27086_4_gram10_run0 : Option (Grid 12) := box27086_4_gram10_run0Rows.map Grid.ofRows
private theorem box27086_4_gram10_run0_eq : (box27086_4_gram8_right.bind (run row27086Orientation.signs 15 0x3240423042a632944231932121904210321064ba92a6ba962190a94090b6)) = box27086_4_gram10_run0 := by decide +kernel

private theorem box27086_4_gram10_run : box27086_4_gram8_right.bind (run row27086Orientation.signs 15 0x3240423042a632944231932121904210321064ba92a6ba962190a94090b6) = box27086_4_gram10_run0 :=
  box27086_4_gram10_run0_eq

def box27086_4_gram10 : Tree 12 := .close 15 0x3240423042a632944231932121904210321064ba92a6ba962190a94090b6
private theorem box27086_4_gram10_checked : box27086_4_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27086_4_gram10_run (by decide +kernel)

def box27086_4_gram8 : Tree 12 := .split 3 0x42a690a4a964 0 6 (161856148004512) box27086_4_gram9 box27086_4_gram10
private theorem box27086_4_gram8_checked : box27086_4_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_4_gram8_run box27086_4_gram8_left_eq box27086_4_gram8_right_eq box27086_4_gram9_checked box27086_4_gram10_checked

def box27086_4_gram4 : Tree 12 := .split 3 0xb0a4b062a062 4 6 (-126825762067799) box27086_4_gram5 box27086_4_gram8
private theorem box27086_4_gram4_checked : box27086_4_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_4_gram4_run box27086_4_gram4_left_eq box27086_4_gram4_right_eq box27086_4_gram5_checked box27086_4_gram8_checked

def box27086_4_gram0 : Tree 12 := .split 10 0xa2533210215064baa0b4a04384918091b0419041 0 6 (112404814258896) box27086_4_gram1 box27086_4_gram4
private theorem box27086_4_gram0_checked : box27086_4_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_4_start = true :=
  Tree.checkToFrom_split_eq box27086_4_gram0_run box27086_4_gram0_left_eq box27086_4_gram0_right_eq box27086_4_gram1_checked box27086_4_gram4_checked

def box27086_4 : CoherenceTree 12 := .box box27086_4_gram0

theorem box27086_4_checked : box27086_4.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27086_4_gram0)
    box27086_4_start_eq box27086_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
