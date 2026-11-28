module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box14942_5_start : Option (Grid 12) := box14942_5_startRows.map Grid.ofRows
private theorem box14942_5_start_eq : (some (angleStart row14942Pattern row14942Cuts (205635062673177, 206004498580110))) = box14942_5_start := by decide +kernel

private def box14942_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_start.bind (run row14942Orientation.signs 5 0x321021303210b0712130))).map Grid.toRows)
private def box14942_5_gram0_run0 : Option (Grid 12) := box14942_5_gram0_run0Rows.map Grid.ofRows
private theorem box14942_5_gram0_run0_eq : (box14942_5_start.bind (run row14942Orientation.signs 5 0x321021303210b0712130)) = box14942_5_gram0_run0 := by decide +kernel

private theorem box14942_5_gram0_run : box14942_5_start.bind (run row14942Orientation.signs 5 0x321021303210b0712130) = box14942_5_gram0_run0 :=
  box14942_5_gram0_run0_eq

private def box14942_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram0_run0 0 0 3 4 (84681613267591) false).map Grid.toRows)
private def box14942_5_gram0_left : Option (Grid 12) := box14942_5_gram0_leftRows.map Grid.ofRows
private theorem box14942_5_gram0_left_eq : splitChild? row14942Orientation.signs box14942_5_gram0_run0 0 0 3 4 (84681613267591) false = box14942_5_gram0_left := by decide +kernel

private def box14942_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram0_run0 0 0 3 4 (84681613267591) true).map Grid.toRows)
private def box14942_5_gram0_right : Option (Grid 12) := box14942_5_gram0_rightRows.map Grid.ofRows
private theorem box14942_5_gram0_right_eq : splitChild? row14942Orientation.signs box14942_5_gram0_run0 0 0 3 4 (84681613267591) true = box14942_5_gram0_right := by decide +kernel

private theorem box14942_5_gram1_run : box14942_5_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_5_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_5_gram0_left

private def box14942_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram0_left 0 0 3 4 (51832583752638) false).map Grid.toRows)
private def box14942_5_gram1_left : Option (Grid 12) := box14942_5_gram1_leftRows.map Grid.ofRows
private theorem box14942_5_gram1_left_eq : splitChild? row14942Orientation.signs box14942_5_gram0_left 0 0 3 4 (51832583752638) false = box14942_5_gram1_left := by decide +kernel

private def box14942_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram0_left 0 0 3 4 (51832583752638) true).map Grid.toRows)
private def box14942_5_gram1_right : Option (Grid 12) := box14942_5_gram1_rightRows.map Grid.ofRows
private theorem box14942_5_gram1_right_eq : splitChild? row14942Orientation.signs box14942_5_gram0_left 0 0 3 4 (51832583752638) true = box14942_5_gram1_right := by decide +kernel

private theorem box14942_5_gram2_run : box14942_5_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_5_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_5_gram1_left

private def box14942_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram1_left 0 0 1 7 (45127895864831) false).map Grid.toRows)
private def box14942_5_gram2_left : Option (Grid 12) := box14942_5_gram2_leftRows.map Grid.ofRows
private theorem box14942_5_gram2_left_eq : splitChild? row14942Orientation.signs box14942_5_gram1_left 0 0 1 7 (45127895864831) false = box14942_5_gram2_left := by decide +kernel

private def box14942_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram1_left 0 0 1 7 (45127895864831) true).map Grid.toRows)
private def box14942_5_gram2_right : Option (Grid 12) := box14942_5_gram2_rightRows.map Grid.ofRows
private theorem box14942_5_gram2_right_eq : splitChild? row14942Orientation.signs box14942_5_gram1_left 0 0 1 7 (45127895864831) true = box14942_5_gram2_right := by decide +kernel

private def box14942_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram2_left.bind (run row14942Orientation.signs 11 0xba54b543b387b081b971b871b98781939173b8717031))).map Grid.toRows)
private def box14942_5_gram3_run0 : Option (Grid 12) := box14942_5_gram3_run0Rows.map Grid.ofRows
private theorem box14942_5_gram3_run0_eq : (box14942_5_gram2_left.bind (run row14942Orientation.signs 11 0xba54b543b387b081b971b871b98781939173b8717031)) = box14942_5_gram3_run0 := by decide +kernel

private theorem box14942_5_gram3_run : box14942_5_gram2_left.bind (run row14942Orientation.signs 11 0xba54b543b387b081b971b871b98781939173b8717031) = box14942_5_gram3_run0 :=
  box14942_5_gram3_run0_eq

private def box14942_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram3_run0 0 0 3 4 (35408068995162) false).map Grid.toRows)
private def box14942_5_gram3_left : Option (Grid 12) := box14942_5_gram3_leftRows.map Grid.ofRows
private theorem box14942_5_gram3_left_eq : splitChild? row14942Orientation.signs box14942_5_gram3_run0 0 0 3 4 (35408068995162) false = box14942_5_gram3_left := by decide +kernel

private def box14942_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram3_run0 0 0 3 4 (35408068995162) true).map Grid.toRows)
private def box14942_5_gram3_right : Option (Grid 12) := box14942_5_gram3_rightRows.map Grid.ofRows
private theorem box14942_5_gram3_right_eq : splitChild? row14942Orientation.signs box14942_5_gram3_run0 0 0 3 4 (35408068995162) true = box14942_5_gram3_right := by decide +kernel

private def box14942_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram3_left.bind (run row14942Orientation.signs 7 0x83a9a8b5a3b4ba53b543b341a341))).map Grid.toRows)
private def box14942_5_gram4_run0 : Option (Grid 12) := box14942_5_gram4_run0Rows.map Grid.ofRows
private theorem box14942_5_gram4_run0_eq : (box14942_5_gram3_left.bind (run row14942Orientation.signs 7 0x83a9a8b5a3b4ba53b543b341a341)) = box14942_5_gram4_run0 := by decide +kernel

private theorem box14942_5_gram4_run : box14942_5_gram3_left.bind (run row14942Orientation.signs 7 0x83a9a8b5a3b4ba53b543b341a341) = box14942_5_gram4_run0 :=
  box14942_5_gram4_run0_eq

def box14942_5_gram4 : Tree 12 := .close 7 0x83a9a8b5a3b4ba53b543b341a341
private theorem box14942_5_gram4_checked : box14942_5_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box14942_5_gram4_run (by decide +kernel)

private def box14942_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram3_right.bind (run row14942Orientation.signs 32 0xa084a05484b3a893a593a0435043a3425042a3413241a0414231403121304320321095b853b8b897b397a2b6b9a4ba5494834253b543b9714031954032402140b23043204210b398b897b197b097b9a49483425394314031))).map Grid.toRows)
private def box14942_5_gram5_run0 : Option (Grid 12) := box14942_5_gram5_run0Rows.map Grid.ofRows
private theorem box14942_5_gram5_run0_eq : (box14942_5_gram3_right.bind (run row14942Orientation.signs 32 0xa084a05484b3a893a593a0435043a3425042a3413241a0414231403121304320321095b853b8b897b397a2b6b9a4ba5494834253b543b9714031954032402140b23043204210b398b897b197b097b9a49483425394314031)) = box14942_5_gram5_run0 := by decide +kernel

private def box14942_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram5_run0.bind (run row14942Orientation.signs 12 0xa084a05484b3a893a593a0435043a3425042a3413241a041))).map Grid.toRows)
private def box14942_5_gram5_run32 : Option (Grid 12) := box14942_5_gram5_run32Rows.map Grid.ofRows
private theorem box14942_5_gram5_run32_eq : (box14942_5_gram5_run0.bind (run row14942Orientation.signs 12 0xa084a05484b3a893a593a0435043a3425042a3413241a041)) = box14942_5_gram5_run32 := by decide +kernel

private theorem box14942_5_gram5_run : box14942_5_gram3_right.bind (run row14942Orientation.signs 44 0xa084a05484b3a893a593a0435043a3425042a3413241a0414231403121304320321095b853b8b897b397a2b6b9a4ba5494834253b543b9714031954032402140b23043204210b398b897b197b097b9a49483425394314031) = box14942_5_gram5_run32 :=
  run_from_eq row14942Orientation.signs 32 12 0xa084a05484b3a893a593a0435043a3425042a3413241a0414231403121304320321095b853b8b897b397a2b6b9a4ba5494834253b543b9714031954032402140b23043204210b398b897b197b097b9a49483425394314031 box14942_5_gram5_run0_eq (box14942_5_gram5_run32_eq)

def box14942_5_gram5 : Tree 12 := .close 44 0xa084a05484b3a893a593a0435043a3425042a3413241a0414231403121304320321095b853b8b897b397a2b6b9a4ba5494834253b543b9714031954032402140b23043204210b398b897b197b097b9a49483425394314031
private theorem box14942_5_gram5_checked : box14942_5_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_5_gram5_run (by decide +kernel)

def box14942_5_gram3 : Tree 12 := .split 11 0xba54b543b387b081b971b871b98781939173b8717031 3 4 (35408068995162) box14942_5_gram4 box14942_5_gram5
private theorem box14942_5_gram3_checked : box14942_5_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_5_gram3_run box14942_5_gram3_left_eq box14942_5_gram3_right_eq box14942_5_gram4_checked box14942_5_gram5_checked

private def box14942_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram2_right.bind (run row14942Orientation.signs 8 0xba54b543b381b971b98781939173b871))).map Grid.toRows)
private def box14942_5_gram6_run0 : Option (Grid 12) := box14942_5_gram6_run0Rows.map Grid.ofRows
private theorem box14942_5_gram6_run0_eq : (box14942_5_gram2_right.bind (run row14942Orientation.signs 8 0xba54b543b381b971b98781939173b871)) = box14942_5_gram6_run0 := by decide +kernel

private theorem box14942_5_gram6_run : box14942_5_gram2_right.bind (run row14942Orientation.signs 8 0xba54b543b381b971b98781939173b871) = box14942_5_gram6_run0 :=
  box14942_5_gram6_run0_eq

private def box14942_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram6_run0 0 0 3 4 (35408068995162) false).map Grid.toRows)
private def box14942_5_gram6_left : Option (Grid 12) := box14942_5_gram6_leftRows.map Grid.ofRows
private theorem box14942_5_gram6_left_eq : splitChild? row14942Orientation.signs box14942_5_gram6_run0 0 0 3 4 (35408068995162) false = box14942_5_gram6_left := by decide +kernel

private def box14942_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_5_gram6_run0 0 0 3 4 (35408068995162) true).map Grid.toRows)
private def box14942_5_gram6_right : Option (Grid 12) := box14942_5_gram6_rightRows.map Grid.ofRows
private theorem box14942_5_gram6_right_eq : splitChild? row14942Orientation.signs box14942_5_gram6_run0 0 0 3 4 (35408068995162) true = box14942_5_gram6_right := by decide +kernel

private def box14942_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram6_left.bind (run row14942Orientation.signs 14 0x83a9a397a7b4a3b4a791ba81a7b47493a143ba81a841a34194318431))).map Grid.toRows)
private def box14942_5_gram7_run0 : Option (Grid 12) := box14942_5_gram7_run0Rows.map Grid.ofRows
private theorem box14942_5_gram7_run0_eq : (box14942_5_gram6_left.bind (run row14942Orientation.signs 14 0x83a9a397a7b4a3b4a791ba81a7b47493a143ba81a841a34194318431)) = box14942_5_gram7_run0 := by decide +kernel

private theorem box14942_5_gram7_run : box14942_5_gram6_left.bind (run row14942Orientation.signs 14 0x83a9a397a7b4a3b4a791ba81a7b47493a143ba81a841a34194318431) = box14942_5_gram7_run0 :=
  box14942_5_gram7_run0_eq

def box14942_5_gram7 : Tree 12 := .close 14 0x83a9a397a7b4a3b4a791ba81a7b47493a143ba81a841a34194318431
private theorem box14942_5_gram7_checked : box14942_5_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box14942_5_gram7_run (by decide +kernel)

private def box14942_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431))).map Grid.toRows)
private def box14942_5_gram8_run0 : Option (Grid 12) := box14942_5_gram8_run0Rows.map Grid.ofRows
private theorem box14942_5_gram8_run0_eq : (box14942_5_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431)) = box14942_5_gram8_run0 := by decide +kernel

private theorem box14942_5_gram8_run : box14942_5_gram6_right.bind (run row14942Orientation.signs 3 0xb197b9a49431) = box14942_5_gram8_run0 :=
  box14942_5_gram8_run0_eq

def box14942_5_gram8 : Tree 12 := .close 3 0xb197b9a49431
private theorem box14942_5_gram8_checked : box14942_5_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box14942_5_gram8_run (by decide +kernel)

def box14942_5_gram6 : Tree 12 := .split 8 0xba54b543b381b971b98781939173b871 3 4 (35408068995162) box14942_5_gram7 box14942_5_gram8
private theorem box14942_5_gram6_checked : box14942_5_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_5_gram6_run box14942_5_gram6_left_eq box14942_5_gram6_right_eq box14942_5_gram7_checked box14942_5_gram8_checked

def box14942_5_gram2 : Tree 12 := .split 0 0x0 1 7 (45127895864831) box14942_5_gram3 box14942_5_gram6
private theorem box14942_5_gram2_checked : box14942_5_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_5_gram2_run box14942_5_gram2_left_eq box14942_5_gram2_right_eq box14942_5_gram3_checked box14942_5_gram6_checked

private def box14942_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_5_gram9_run0 : Option (Grid 12) := box14942_5_gram9_run0Rows.map Grid.ofRows
private theorem box14942_5_gram9_run0_eq : (box14942_5_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_5_gram9_run0 := by decide +kernel

private theorem box14942_5_gram9_run : box14942_5_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_5_gram9_run0 :=
  box14942_5_gram9_run0_eq

def box14942_5_gram9 : Tree 12 := .close 2 0x43204031
private theorem box14942_5_gram9_checked : box14942_5_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_5_gram9_run (by decide +kernel)

def box14942_5_gram1 : Tree 12 := .split 0 0x0 3 4 (51832583752638) box14942_5_gram2 box14942_5_gram9
private theorem box14942_5_gram1_checked : box14942_5_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_5_gram1_run box14942_5_gram1_left_eq box14942_5_gram1_right_eq box14942_5_gram2_checked box14942_5_gram9_checked

private def box14942_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_5_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box14942_5_gram10_run0 : Option (Grid 12) := box14942_5_gram10_run0Rows.map Grid.ofRows
private theorem box14942_5_gram10_run0_eq : (box14942_5_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031)) = box14942_5_gram10_run0 := by decide +kernel

private theorem box14942_5_gram10_run : box14942_5_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031) = box14942_5_gram10_run0 :=
  box14942_5_gram10_run0_eq

def box14942_5_gram10 : Tree 12 := .close 3 0x432042534031
private theorem box14942_5_gram10_checked : box14942_5_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_5_gram10_run (by decide +kernel)

def box14942_5_gram0 : Tree 12 := .split 5 0x321021303210b0712130 3 4 (84681613267591) box14942_5_gram1 box14942_5_gram10
private theorem box14942_5_gram0_checked : box14942_5_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_5_start = true :=
  Tree.checkToFrom_split_eq box14942_5_gram0_run box14942_5_gram0_left_eq box14942_5_gram0_right_eq box14942_5_gram1_checked box14942_5_gram10_checked

def box14942_5 : CoherenceTree 12 := .box box14942_5_gram0

theorem box14942_5_checked : box14942_5.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box14942_5_gram0)
    box14942_5_start_eq box14942_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
