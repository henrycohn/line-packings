module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box14942_4_start : Option (Grid 12) := box14942_4_startRows.map Grid.ofRows
private theorem box14942_4_start_eq : (some (angleStart row14942Pattern row14942Cuts (205265626766245, 205635062673177))) = box14942_4_start := by decide +kernel

private def box14942_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_start.bind (run row14942Orientation.signs 4 0x3210b07121303210))).map Grid.toRows)
private def box14942_4_gram0_run0 : Option (Grid 12) := box14942_4_gram0_run0Rows.map Grid.ofRows
private theorem box14942_4_gram0_run0_eq : (box14942_4_start.bind (run row14942Orientation.signs 4 0x3210b07121303210)) = box14942_4_gram0_run0 := by decide +kernel

private theorem box14942_4_gram0_run : box14942_4_start.bind (run row14942Orientation.signs 4 0x3210b07121303210) = box14942_4_gram0_run0 :=
  box14942_4_gram0_run0_eq

private def box14942_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram0_run0 0 0 3 4 (84135642682708) false).map Grid.toRows)
private def box14942_4_gram0_left : Option (Grid 12) := box14942_4_gram0_leftRows.map Grid.ofRows
private theorem box14942_4_gram0_left_eq : splitChild? row14942Orientation.signs box14942_4_gram0_run0 0 0 3 4 (84135642682708) false = box14942_4_gram0_left := by decide +kernel

private def box14942_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram0_run0 0 0 3 4 (84135642682708) true).map Grid.toRows)
private def box14942_4_gram0_right : Option (Grid 12) := box14942_4_gram0_rightRows.map Grid.ofRows
private theorem box14942_4_gram0_right_eq : splitChild? row14942Orientation.signs box14942_4_gram0_run0 0 0 3 4 (84135642682708) true = box14942_4_gram0_right := by decide +kernel

private theorem box14942_4_gram1_run : box14942_4_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_4_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_4_gram0_left

private def box14942_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram0_left 0 0 3 4 (51020291305309) false).map Grid.toRows)
private def box14942_4_gram1_left : Option (Grid 12) := box14942_4_gram1_leftRows.map Grid.ofRows
private theorem box14942_4_gram1_left_eq : splitChild? row14942Orientation.signs box14942_4_gram0_left 0 0 3 4 (51020291305309) false = box14942_4_gram1_left := by decide +kernel

private def box14942_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram0_left 0 0 3 4 (51020291305309) true).map Grid.toRows)
private def box14942_4_gram1_right : Option (Grid 12) := box14942_4_gram1_rightRows.map Grid.ofRows
private theorem box14942_4_gram1_right_eq : splitChild? row14942Orientation.signs box14942_4_gram0_left 0 0 3 4 (51020291305309) true = box14942_4_gram1_right := by decide +kernel

private theorem box14942_4_gram2_run : box14942_4_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_4_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_4_gram1_left

private def box14942_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram1_left 0 0 1 7 (44130499665637) false).map Grid.toRows)
private def box14942_4_gram2_left : Option (Grid 12) := box14942_4_gram2_leftRows.map Grid.ofRows
private theorem box14942_4_gram2_left_eq : splitChild? row14942Orientation.signs box14942_4_gram1_left 0 0 1 7 (44130499665637) false = box14942_4_gram2_left := by decide +kernel

private def box14942_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram1_left 0 0 1 7 (44130499665637) true).map Grid.toRows)
private def box14942_4_gram2_right : Option (Grid 12) := box14942_4_gram2_rightRows.map Grid.ofRows
private theorem box14942_4_gram2_right_eq : splitChild? row14942Orientation.signs box14942_4_gram1_left 0 0 1 7 (44130499665637) true = box14942_4_gram2_right := by decide +kernel

private def box14942_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram2_left.bind (run row14942Orientation.signs 12 0xba54b543b387b971b871b98781939173b081b871b3717031))).map Grid.toRows)
private def box14942_4_gram3_run0 : Option (Grid 12) := box14942_4_gram3_run0Rows.map Grid.ofRows
private theorem box14942_4_gram3_run0_eq : (box14942_4_gram2_left.bind (run row14942Orientation.signs 12 0xba54b543b387b971b871b98781939173b081b871b3717031)) = box14942_4_gram3_run0 := by decide +kernel

private theorem box14942_4_gram3_run : box14942_4_gram2_left.bind (run row14942Orientation.signs 12 0xba54b543b387b971b871b98781939173b081b871b3717031) = box14942_4_gram3_run0 :=
  box14942_4_gram3_run0_eq

private def box14942_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram3_run0 0 0 3 4 (34462615616609) false).map Grid.toRows)
private def box14942_4_gram3_left : Option (Grid 12) := box14942_4_gram3_leftRows.map Grid.ofRows
private theorem box14942_4_gram3_left_eq : splitChild? row14942Orientation.signs box14942_4_gram3_run0 0 0 3 4 (34462615616609) false = box14942_4_gram3_left := by decide +kernel

private def box14942_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram3_run0 0 0 3 4 (34462615616609) true).map Grid.toRows)
private def box14942_4_gram3_right : Option (Grid 12) := box14942_4_gram3_rightRows.map Grid.ofRows
private theorem box14942_4_gram3_right_eq : splitChild? row14942Orientation.signs box14942_4_gram3_run0 0 0 3 4 (34462615616609) true = box14942_4_gram3_right := by decide +kernel

private def box14942_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram3_left.bind (run row14942Orientation.signs 6 0x83a9a8b5a3b4ba53b543a341))).map Grid.toRows)
private def box14942_4_gram4_run0 : Option (Grid 12) := box14942_4_gram4_run0Rows.map Grid.ofRows
private theorem box14942_4_gram4_run0_eq : (box14942_4_gram3_left.bind (run row14942Orientation.signs 6 0x83a9a8b5a3b4ba53b543a341)) = box14942_4_gram4_run0 := by decide +kernel

private theorem box14942_4_gram4_run : box14942_4_gram3_left.bind (run row14942Orientation.signs 6 0x83a9a8b5a3b4ba53b543a341) = box14942_4_gram4_run0 :=
  box14942_4_gram4_run0_eq

def box14942_4_gram4 : Tree 12 := .close 6 0x83a9a8b5a3b4ba53b543a341
private theorem box14942_4_gram4_checked : box14942_4_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box14942_4_gram4_run (by decide +kernel)

private def box14942_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram3_right.bind (run row14942Orientation.signs 32 0xa432a24132414231213043203210a2b6a3b5a3954253b543a143ba42a341403132402140b23021304320421095b8b398b897b097b9a494834253b543954394314031))).map Grid.toRows)
private def box14942_4_gram5_run0 : Option (Grid 12) := box14942_4_gram5_run0Rows.map Grid.ofRows
private theorem box14942_4_gram5_run0_eq : (box14942_4_gram3_right.bind (run row14942Orientation.signs 32 0xa432a24132414231213043203210a2b6a3b5a3954253b543a143ba42a341403132402140b23021304320421095b8b398b897b097b9a494834253b543954394314031)) = box14942_4_gram5_run0 := by decide +kernel

private def box14942_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram5_run0.bind (run row14942Orientation.signs 1 0xa432))).map Grid.toRows)
private def box14942_4_gram5_run32 : Option (Grid 12) := box14942_4_gram5_run32Rows.map Grid.ofRows
private theorem box14942_4_gram5_run32_eq : (box14942_4_gram5_run0.bind (run row14942Orientation.signs 1 0xa432)) = box14942_4_gram5_run32 := by decide +kernel

private theorem box14942_4_gram5_run : box14942_4_gram3_right.bind (run row14942Orientation.signs 33 0xa432a24132414231213043203210a2b6a3b5a3954253b543a143ba42a341403132402140b23021304320421095b8b398b897b097b9a494834253b543954394314031) = box14942_4_gram5_run32 :=
  run_from_eq row14942Orientation.signs 32 1 0xa432a24132414231213043203210a2b6a3b5a3954253b543a143ba42a341403132402140b23021304320421095b8b398b897b097b9a494834253b543954394314031 box14942_4_gram5_run0_eq (box14942_4_gram5_run32_eq)

def box14942_4_gram5 : Tree 12 := .close 33 0xa432a24132414231213043203210a2b6a3b5a3954253b543a143ba42a341403132402140b23021304320421095b8b398b897b097b9a494834253b543954394314031
private theorem box14942_4_gram5_checked : box14942_4_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_4_gram5_run (by decide +kernel)

def box14942_4_gram3 : Tree 12 := .split 12 0xba54b543b387b971b871b98781939173b081b871b3717031 3 4 (34462615616609) box14942_4_gram4 box14942_4_gram5
private theorem box14942_4_gram3_checked : box14942_4_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_4_gram3_run box14942_4_gram3_left_eq box14942_4_gram3_right_eq box14942_4_gram4_checked box14942_4_gram5_checked

private def box14942_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram2_right.bind (run row14942Orientation.signs 9 0xba54b54384b1b381b971b98781939173b871))).map Grid.toRows)
private def box14942_4_gram6_run0 : Option (Grid 12) := box14942_4_gram6_run0Rows.map Grid.ofRows
private theorem box14942_4_gram6_run0_eq : (box14942_4_gram2_right.bind (run row14942Orientation.signs 9 0xba54b54384b1b381b971b98781939173b871)) = box14942_4_gram6_run0 := by decide +kernel

private theorem box14942_4_gram6_run : box14942_4_gram2_right.bind (run row14942Orientation.signs 9 0xba54b54384b1b381b971b98781939173b871) = box14942_4_gram6_run0 :=
  box14942_4_gram6_run0_eq

private def box14942_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram6_run0 0 0 3 4 (34462615616609) false).map Grid.toRows)
private def box14942_4_gram6_left : Option (Grid 12) := box14942_4_gram6_leftRows.map Grid.ofRows
private theorem box14942_4_gram6_left_eq : splitChild? row14942Orientation.signs box14942_4_gram6_run0 0 0 3 4 (34462615616609) false = box14942_4_gram6_left := by decide +kernel

private def box14942_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_4_gram6_run0 0 0 3 4 (34462615616609) true).map Grid.toRows)
private def box14942_4_gram6_right : Option (Grid 12) := box14942_4_gram6_rightRows.map Grid.ofRows
private theorem box14942_4_gram6_right_eq : splitChild? row14942Orientation.signs box14942_4_gram6_run0 0 0 3 4 (34462615616609) true = box14942_4_gram6_right := by decide +kernel

private def box14942_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram6_left.bind (run row14942Orientation.signs 9 0x83a9a8b5a3b4b584b543ba81a841b3418431))).map Grid.toRows)
private def box14942_4_gram7_run0 : Option (Grid 12) := box14942_4_gram7_run0Rows.map Grid.ofRows
private theorem box14942_4_gram7_run0_eq : (box14942_4_gram6_left.bind (run row14942Orientation.signs 9 0x83a9a8b5a3b4b584b543ba81a841b3418431)) = box14942_4_gram7_run0 := by decide +kernel

private theorem box14942_4_gram7_run : box14942_4_gram6_left.bind (run row14942Orientation.signs 9 0x83a9a8b5a3b4b584b543ba81a841b3418431) = box14942_4_gram7_run0 :=
  box14942_4_gram7_run0_eq

def box14942_4_gram7 : Tree 12 := .close 9 0x83a9a8b5a3b4b584b543ba81a841b3418431
private theorem box14942_4_gram7_checked : box14942_4_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box14942_4_gram7_run (by decide +kernel)

private def box14942_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431))).map Grid.toRows)
private def box14942_4_gram8_run0 : Option (Grid 12) := box14942_4_gram8_run0Rows.map Grid.ofRows
private theorem box14942_4_gram8_run0_eq : (box14942_4_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431)) = box14942_4_gram8_run0 := by decide +kernel

private theorem box14942_4_gram8_run : box14942_4_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431) = box14942_4_gram8_run0 :=
  box14942_4_gram8_run0_eq

def box14942_4_gram8 : Tree 12 := .close 3 0xb197b9a49431
private theorem box14942_4_gram8_checked : box14942_4_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box14942_4_gram8_run (by decide +kernel)

def box14942_4_gram6 : Tree 12 := .split 9 0xba54b54384b1b381b971b98781939173b871 3 4 (34462615616609) box14942_4_gram7 box14942_4_gram8
private theorem box14942_4_gram6_checked : box14942_4_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_4_gram6_run box14942_4_gram6_left_eq box14942_4_gram6_right_eq box14942_4_gram7_checked box14942_4_gram8_checked

def box14942_4_gram2 : Tree 12 := .split 0 0x0 1 7 (44130499665637) box14942_4_gram3 box14942_4_gram6
private theorem box14942_4_gram2_checked : box14942_4_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_4_gram2_run box14942_4_gram2_left_eq box14942_4_gram2_right_eq box14942_4_gram3_checked box14942_4_gram6_checked

private def box14942_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_4_gram9_run0 : Option (Grid 12) := box14942_4_gram9_run0Rows.map Grid.ofRows
private theorem box14942_4_gram9_run0_eq : (box14942_4_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_4_gram9_run0 := by decide +kernel

private theorem box14942_4_gram9_run : box14942_4_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_4_gram9_run0 :=
  box14942_4_gram9_run0_eq

def box14942_4_gram9 : Tree 12 := .close 2 0x43204031
private theorem box14942_4_gram9_checked : box14942_4_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_4_gram9_run (by decide +kernel)

def box14942_4_gram1 : Tree 12 := .split 0 0x0 3 4 (51020291305309) box14942_4_gram2 box14942_4_gram9
private theorem box14942_4_gram1_checked : box14942_4_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_4_gram1_run box14942_4_gram1_left_eq box14942_4_gram1_right_eq box14942_4_gram2_checked box14942_4_gram9_checked

private def box14942_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_4_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box14942_4_gram10_run0 : Option (Grid 12) := box14942_4_gram10_run0Rows.map Grid.ofRows
private theorem box14942_4_gram10_run0_eq : (box14942_4_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031)) = box14942_4_gram10_run0 := by decide +kernel

private theorem box14942_4_gram10_run : box14942_4_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031) = box14942_4_gram10_run0 :=
  box14942_4_gram10_run0_eq

def box14942_4_gram10 : Tree 12 := .close 3 0x432042534031
private theorem box14942_4_gram10_checked : box14942_4_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_4_gram10_run (by decide +kernel)

def box14942_4_gram0 : Tree 12 := .split 4 0x3210b07121303210 3 4 (84135642682708) box14942_4_gram1 box14942_4_gram10
private theorem box14942_4_gram0_checked : box14942_4_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_4_start = true :=
  Tree.checkToFrom_split_eq box14942_4_gram0_run box14942_4_gram0_left_eq box14942_4_gram0_right_eq box14942_4_gram1_checked box14942_4_gram10_checked

def box14942_4 : CoherenceTree 12 := .box box14942_4_gram0

theorem box14942_4_checked : box14942_4.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box14942_4_gram0)
    box14942_4_start_eq box14942_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
