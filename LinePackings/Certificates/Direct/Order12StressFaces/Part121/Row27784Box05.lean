module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27784_5_start : Option (Grid 12) := box27784_5_startRows.map Grid.ofRows
private theorem box27784_5_start_eq : (some (angleStart row27784Pattern row27784Cuts (205635062673177, 206004498580110))) = box27784_5_start := by decide +kernel

private def box27784_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_start.bind (run row27784Orientation.signs 5 0x76b254a171a4a184a187))).map Grid.toRows)
private def box27784_5_gram0_run0 : Option (Grid 12) := box27784_5_gram0_run0Rows.map Grid.ofRows
private theorem box27784_5_gram0_run0_eq : (box27784_5_start.bind (run row27784Orientation.signs 5 0x76b254a171a4a184a187)) = box27784_5_gram0_run0 := by decide +kernel

private theorem box27784_5_gram0_run : box27784_5_start.bind (run row27784Orientation.signs 5 0x76b254a171a4a184a187) = box27784_5_gram0_run0 :=
  box27784_5_gram0_run0_eq

private def box27784_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram0_run0 0 0 3 4 (110394058745763) false).map Grid.toRows)
private def box27784_5_gram0_left : Option (Grid 12) := box27784_5_gram0_leftRows.map Grid.ofRows
private theorem box27784_5_gram0_left_eq : splitChild? row27784Orientation.signs box27784_5_gram0_run0 0 0 3 4 (110394058745763) false = box27784_5_gram0_left := by decide +kernel

private def box27784_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram0_run0 0 0 3 4 (110394058745763) true).map Grid.toRows)
private def box27784_5_gram0_right : Option (Grid 12) := box27784_5_gram0_rightRows.map Grid.ofRows
private theorem box27784_5_gram0_right_eq : splitChild? row27784Orientation.signs box27784_5_gram0_run0 0 0 3 4 (110394058745763) true = box27784_5_gram0_right := by decide +kernel

private def box27784_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram0_left.bind (run row27784Orientation.signs 3 0x4390a0515043))).map Grid.toRows)
private def box27784_5_gram1_run0 : Option (Grid 12) := box27784_5_gram1_run0Rows.map Grid.ofRows
private theorem box27784_5_gram1_run0_eq : (box27784_5_gram0_left.bind (run row27784Orientation.signs 3 0x4390a0515043)) = box27784_5_gram1_run0 := by decide +kernel

private theorem box27784_5_gram1_run : box27784_5_gram0_left.bind (run row27784Orientation.signs 3 0x4390a0515043) = box27784_5_gram1_run0 :=
  box27784_5_gram1_run0_eq

private def box27784_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram1_run0 0 0 3 4 (77541376978671) false).map Grid.toRows)
private def box27784_5_gram1_left : Option (Grid 12) := box27784_5_gram1_leftRows.map Grid.ofRows
private theorem box27784_5_gram1_left_eq : splitChild? row27784Orientation.signs box27784_5_gram1_run0 0 0 3 4 (77541376978671) false = box27784_5_gram1_left := by decide +kernel

private def box27784_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram1_run0 0 0 3 4 (77541376978671) true).map Grid.toRows)
private def box27784_5_gram1_right : Option (Grid 12) := box27784_5_gram1_rightRows.map Grid.ofRows
private theorem box27784_5_gram1_right_eq : splitChild? row27784Orientation.signs box27784_5_gram1_run0 0 0 3 4 (77541376978671) true = box27784_5_gram1_right := by decide +kernel

private def box27784_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431))).map Grid.toRows)
private def box27784_5_gram2_run0 : Option (Grid 12) := box27784_5_gram2_run0Rows.map Grid.ofRows
private theorem box27784_5_gram2_run0_eq : (box27784_5_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431)) = box27784_5_gram2_run0 := by decide +kernel

private theorem box27784_5_gram2_run : box27784_5_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431) = box27784_5_gram2_run0 :=
  box27784_5_gram2_run0_eq

def box27784_5_gram2 : Tree 12 := .close 3 0x85a485435431
private theorem box27784_5_gram2_checked : box27784_5_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_5_gram2_run (by decide +kernel)

private def box27784_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram1_right.bind (run row27784Orientation.signs 32 0x95b7b59797b6b5769576967575a4978495a354a1b78176212180a9409840b176617575a471a480a4a18454a3b193819354718271a0519541762121808270984061a571a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_5_gram3_run0 : Option (Grid 12) := box27784_5_gram3_run0Rows.map Grid.ofRows
private theorem box27784_5_gram3_run0_eq : (box27784_5_gram1_right.bind (run row27784Orientation.signs 32 0x95b7b59797b6b5769576967575a4978495a354a1b78176212180a9409840b176617575a471a480a4a18454a3b193819354718271a0519541762121808270984061a571a480a470a4b384a384a184a0849143814380434031)) = box27784_5_gram3_run0 := by decide +kernel

private def box27784_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram3_run0.bind (run row27784Orientation.signs 12 0x95b7b59797b6b5769576967575a4978495a354a1b7817621))).map Grid.toRows)
private def box27784_5_gram3_run32 : Option (Grid 12) := box27784_5_gram3_run32Rows.map Grid.ofRows
private theorem box27784_5_gram3_run32_eq : (box27784_5_gram3_run0.bind (run row27784Orientation.signs 12 0x95b7b59797b6b5769576967575a4978495a354a1b7817621)) = box27784_5_gram3_run32 := by decide +kernel

private theorem box27784_5_gram3_run : box27784_5_gram1_right.bind (run row27784Orientation.signs 44 0x95b7b59797b6b5769576967575a4978495a354a1b78176212180a9409840b176617575a471a480a4a18454a3b193819354718271a0519541762121808270984061a571a480a470a4b384a384a184a0849143814380434031) = box27784_5_gram3_run32 :=
  run_from_eq row27784Orientation.signs 32 12 0x95b7b59797b6b5769576967575a4978495a354a1b78176212180a9409840b176617575a471a480a4a18454a3b193819354718271a0519541762121808270984061a571a480a470a4b384a384a184a0849143814380434031 box27784_5_gram3_run0_eq (box27784_5_gram3_run32_eq)

def box27784_5_gram3 : Tree 12 := .close 44 0x95b7b59797b6b5769576967575a4978495a354a1b78176212180a9409840b176617575a471a480a4a18454a3b193819354718271a0519541762121808270984061a571a480a470a4b384a384a184a0849143814380434031
private theorem box27784_5_gram3_checked : box27784_5_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_5_gram3_run (by decide +kernel)

def box27784_5_gram1 : Tree 12 := .split 3 0x4390a0515043 3 4 (77541376978671) box27784_5_gram2 box27784_5_gram3
private theorem box27784_5_gram1_checked : box27784_5_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_5_gram1_run box27784_5_gram1_left_eq box27784_5_gram1_right_eq box27784_5_gram2_checked box27784_5_gram3_checked

private def box27784_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram0_right.bind (run row27784Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27784_5_gram4_run0 : Option (Grid 12) := box27784_5_gram4_run0Rows.map Grid.ofRows
private theorem box27784_5_gram4_run0_eq : (box27784_5_gram0_right.bind (run row27784Orientation.signs 1 0xb384)) = box27784_5_gram4_run0 := by decide +kernel

private theorem box27784_5_gram4_run : box27784_5_gram0_right.bind (run row27784Orientation.signs 1 0xb384) = box27784_5_gram4_run0 :=
  box27784_5_gram4_run0_eq

private def box27784_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram4_run0 0 0 3 4 (143339924634077) false).map Grid.toRows)
private def box27784_5_gram4_left : Option (Grid 12) := box27784_5_gram4_leftRows.map Grid.ofRows
private theorem box27784_5_gram4_left_eq : splitChild? row27784Orientation.signs box27784_5_gram4_run0 0 0 3 4 (143339924634077) false = box27784_5_gram4_left := by decide +kernel

private def box27784_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram4_run0 0 0 3 4 (143339924634077) true).map Grid.toRows)
private def box27784_5_gram4_right : Option (Grid 12) := box27784_5_gram4_rightRows.map Grid.ofRows
private theorem box27784_5_gram4_right_eq : splitChild? row27784Orientation.signs box27784_5_gram4_run0 0 0 3 4 (143339924634077) true = box27784_5_gram4_right := by decide +kernel

private def box27784_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram4_left.bind (run row27784Orientation.signs 1 0xa041))).map Grid.toRows)
private def box27784_5_gram5_run0 : Option (Grid 12) := box27784_5_gram5_run0Rows.map Grid.ofRows
private theorem box27784_5_gram5_run0_eq : (box27784_5_gram4_left.bind (run row27784Orientation.signs 1 0xa041)) = box27784_5_gram5_run0 := by decide +kernel

private theorem box27784_5_gram5_run : box27784_5_gram4_left.bind (run row27784Orientation.signs 1 0xa041) = box27784_5_gram5_run0 :=
  box27784_5_gram5_run0_eq

private def box27784_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram5_run0 0 0 3 4 (126866991689920) false).map Grid.toRows)
private def box27784_5_gram5_left : Option (Grid 12) := box27784_5_gram5_leftRows.map Grid.ofRows
private theorem box27784_5_gram5_left_eq : splitChild? row27784Orientation.signs box27784_5_gram5_run0 0 0 3 4 (126866991689920) false = box27784_5_gram5_left := by decide +kernel

private def box27784_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_5_gram5_run0 0 0 3 4 (126866991689920) true).map Grid.toRows)
private def box27784_5_gram5_right : Option (Grid 12) := box27784_5_gram5_rightRows.map Grid.ofRows
private theorem box27784_5_gram5_right_eq : splitChild? row27784Orientation.signs box27784_5_gram5_run0 0 0 3 4 (126866991689920) true = box27784_5_gram5_right := by decide +kernel

private def box27784_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram5_left.bind (run row27784Orientation.signs 31 0xa152214052b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384a184b084a084b193b08391438143a04390438043a3414031))).map Grid.toRows)
private def box27784_5_gram6_run0 : Option (Grid 12) := box27784_5_gram6_run0Rows.map Grid.ofRows
private theorem box27784_5_gram6_run0_eq : (box27784_5_gram5_left.bind (run row27784Orientation.signs 31 0xa152214052b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384a184b084a084b193b08391438143a04390438043a3414031)) = box27784_5_gram6_run0 := by decide +kernel

private theorem box27784_5_gram6_run : box27784_5_gram5_left.bind (run row27784Orientation.signs 31 0xa152214052b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384a184b084a084b193b08391438143a04390438043a3414031) = box27784_5_gram6_run0 :=
  box27784_5_gram6_run0_eq

def box27784_5_gram6 : Tree 12 := .close 31 0xa152214052b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384a184b084a084b193b08391438143a04390438043a3414031
private theorem box27784_5_gram6_checked : box27784_5_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_5_gram6_run (by decide +kernel)

private def box27784_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram5_right.bind (run row27784Orientation.signs 19 0x52b6b26552a3b273a273b57132a0b7a8ba847384a084b493b193ba7391438043a34173414031))).map Grid.toRows)
private def box27784_5_gram7_run0 : Option (Grid 12) := box27784_5_gram7_run0Rows.map Grid.ofRows
private theorem box27784_5_gram7_run0_eq : (box27784_5_gram5_right.bind (run row27784Orientation.signs 19 0x52b6b26552a3b273a273b57132a0b7a8ba847384a084b493b193ba7391438043a34173414031)) = box27784_5_gram7_run0 := by decide +kernel

private theorem box27784_5_gram7_run : box27784_5_gram5_right.bind (run row27784Orientation.signs 19 0x52b6b26552a3b273a273b57132a0b7a8ba847384a084b493b193ba7391438043a34173414031) = box27784_5_gram7_run0 :=
  box27784_5_gram7_run0_eq

def box27784_5_gram7 : Tree 12 := .close 19 0x52b6b26552a3b273a273b57132a0b7a8ba847384a084b493b193ba7391438043a34173414031
private theorem box27784_5_gram7_checked : box27784_5_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_5_gram7_run (by decide +kernel)

def box27784_5_gram5 : Tree 12 := .split 1 0xa041 3 4 (126866991689920) box27784_5_gram6 box27784_5_gram7
private theorem box27784_5_gram5_checked : box27784_5_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_5_gram5_run box27784_5_gram5_left_eq box27784_5_gram5_right_eq box27784_5_gram6_checked box27784_5_gram7_checked

private def box27784_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_5_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_5_gram8_run0 : Option (Grid 12) := box27784_5_gram8_run0Rows.map Grid.ofRows
private theorem box27784_5_gram8_run0_eq : (box27784_5_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_5_gram8_run0 := by decide +kernel

private theorem box27784_5_gram8_run : box27784_5_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_5_gram8_run0 :=
  box27784_5_gram8_run0_eq

def box27784_5_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_5_gram8_checked : box27784_5_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_5_gram8_run (by decide +kernel)

def box27784_5_gram4 : Tree 12 := .split 1 0xb384 3 4 (143339924634077) box27784_5_gram5 box27784_5_gram8
private theorem box27784_5_gram4_checked : box27784_5_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_5_gram4_run box27784_5_gram4_left_eq box27784_5_gram4_right_eq box27784_5_gram5_checked box27784_5_gram8_checked

def box27784_5_gram0 : Tree 12 := .split 5 0x76b254a171a4a184a187 3 4 (110394058745763) box27784_5_gram1 box27784_5_gram4
private theorem box27784_5_gram0_checked : box27784_5_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_5_start = true :=
  Tree.checkToFrom_split_eq box27784_5_gram0_run box27784_5_gram0_left_eq box27784_5_gram0_right_eq box27784_5_gram1_checked box27784_5_gram4_checked

def box27784_5 : CoherenceTree 12 := .box box27784_5_gram0

theorem box27784_5_checked : box27784_5.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27784_5_gram0)
    box27784_5_start_eq box27784_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
