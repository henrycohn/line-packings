module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27784_4_start : Option (Grid 12) := box27784_4_startRows.map Grid.ofRows
private theorem box27784_4_start_eq : (some (angleStart row27784Pattern row27784Cuts (205265626766245, 205635062673177))) = box27784_4_start := by decide +kernel

private def box27784_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_start.bind (run row27784Orientation.signs 4 0x76b254a1a184a187))).map Grid.toRows)
private def box27784_4_gram0_run0 : Option (Grid 12) := box27784_4_gram0_run0Rows.map Grid.ofRows
private theorem box27784_4_gram0_run0_eq : (box27784_4_start.bind (run row27784Orientation.signs 4 0x76b254a1a184a187)) = box27784_4_gram0_run0 := by decide +kernel

private theorem box27784_4_gram0_run : box27784_4_start.bind (run row27784Orientation.signs 4 0x76b254a1a184a187) = box27784_4_gram0_run0 :=
  box27784_4_gram0_run0_eq

private def box27784_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram0_run0 0 0 3 4 (111247725531393) false).map Grid.toRows)
private def box27784_4_gram0_left : Option (Grid 12) := box27784_4_gram0_leftRows.map Grid.ofRows
private theorem box27784_4_gram0_left_eq : splitChild? row27784Orientation.signs box27784_4_gram0_run0 0 0 3 4 (111247725531393) false = box27784_4_gram0_left := by decide +kernel

private def box27784_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram0_run0 0 0 3 4 (111247725531393) true).map Grid.toRows)
private def box27784_4_gram0_right : Option (Grid 12) := box27784_4_gram0_rightRows.map Grid.ofRows
private theorem box27784_4_gram0_right_eq : splitChild? row27784Orientation.signs box27784_4_gram0_run0 0 0 3 4 (111247725531393) true = box27784_4_gram0_right := by decide +kernel

private def box27784_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043))).map Grid.toRows)
private def box27784_4_gram1_run0 : Option (Grid 12) := box27784_4_gram1_run0Rows.map Grid.ofRows
private theorem box27784_4_gram1_run0_eq : (box27784_4_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043)) = box27784_4_gram1_run0 := by decide +kernel

private theorem box27784_4_gram1_run : box27784_4_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043) = box27784_4_gram1_run0 :=
  box27784_4_gram1_run0_eq

private def box27784_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram1_run0 0 0 3 4 (78269945722134) false).map Grid.toRows)
private def box27784_4_gram1_left : Option (Grid 12) := box27784_4_gram1_leftRows.map Grid.ofRows
private theorem box27784_4_gram1_left_eq : splitChild? row27784Orientation.signs box27784_4_gram1_run0 0 0 3 4 (78269945722134) false = box27784_4_gram1_left := by decide +kernel

private def box27784_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram1_run0 0 0 3 4 (78269945722134) true).map Grid.toRows)
private def box27784_4_gram1_right : Option (Grid 12) := box27784_4_gram1_rightRows.map Grid.ofRows
private theorem box27784_4_gram1_right_eq : splitChild? row27784Orientation.signs box27784_4_gram1_run0 0 0 3 4 (78269945722134) true = box27784_4_gram1_right := by decide +kernel

private def box27784_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431))).map Grid.toRows)
private def box27784_4_gram2_run0 : Option (Grid 12) := box27784_4_gram2_run0Rows.map Grid.ofRows
private theorem box27784_4_gram2_run0_eq : (box27784_4_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431)) = box27784_4_gram2_run0 := by decide +kernel

private theorem box27784_4_gram2_run : box27784_4_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431) = box27784_4_gram2_run0 :=
  box27784_4_gram2_run0_eq

def box27784_4_gram2 : Tree 12 := .close 4 0x85a454a385435431
private theorem box27784_4_gram2_checked : box27784_4_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_4_gram2_run (by decide +kernel)

private def box27784_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram1_right.bind (run row27784Orientation.signs 32 0xb59797b6b57695769675b7817621218096b7b176617575a471a49784a18495a354a3b19381939571547182719541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_4_gram3_run0 : Option (Grid 12) := box27784_4_gram3_run0Rows.map Grid.ofRows
private theorem box27784_4_gram3_run0_eq : (box27784_4_gram1_right.bind (run row27784Orientation.signs 32 0xb59797b6b57695769675b7817621218096b7b176617575a471a49784a18495a354a3b19381939571547182719541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031)) = box27784_4_gram3_run0 := by decide +kernel

private def box27784_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram3_run0.bind (run row27784Orientation.signs 8 0xb59797b6b57695769675b78176212180))).map Grid.toRows)
private def box27784_4_gram3_run32 : Option (Grid 12) := box27784_4_gram3_run32Rows.map Grid.ofRows
private theorem box27784_4_gram3_run32_eq : (box27784_4_gram3_run0.bind (run row27784Orientation.signs 8 0xb59797b6b57695769675b78176212180)) = box27784_4_gram3_run32 := by decide +kernel

private theorem box27784_4_gram3_run : box27784_4_gram1_right.bind (run row27784Orientation.signs 40 0xb59797b6b57695769675b7817621218096b7b176617575a471a49784a18495a354a3b19381939571547182719541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031) = box27784_4_gram3_run32 :=
  run_from_eq row27784Orientation.signs 32 8 0xb59797b6b57695769675b7817621218096b7b176617575a471a49784a18495a354a3b19381939571547182719541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031 box27784_4_gram3_run0_eq (box27784_4_gram3_run32_eq)

def box27784_4_gram3 : Tree 12 := .close 40 0xb59797b6b57695769675b7817621218096b7b176617575a471a49784a18495a354a3b19381939571547182719541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031
private theorem box27784_4_gram3_checked : box27784_4_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_4_gram3_run (by decide +kernel)

def box27784_4_gram1 : Tree 12 := .split 2 0xa0515043 3 4 (78269945722134) box27784_4_gram2 box27784_4_gram3
private theorem box27784_4_gram1_checked : box27784_4_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_4_gram1_run box27784_4_gram1_left_eq box27784_4_gram1_right_eq box27784_4_gram2_checked box27784_4_gram3_checked

private def box27784_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram0_right.bind (run row27784Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27784_4_gram4_run0 : Option (Grid 12) := box27784_4_gram4_run0Rows.map Grid.ofRows
private theorem box27784_4_gram4_run0_eq : (box27784_4_gram0_right.bind (run row27784Orientation.signs 1 0xb384)) = box27784_4_gram4_run0 := by decide +kernel

private theorem box27784_4_gram4_run : box27784_4_gram0_right.bind (run row27784Orientation.signs 1 0xb384) = box27784_4_gram4_run0 :=
  box27784_4_gram4_run0_eq

private def box27784_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram4_run0 0 0 3 4 (144255711301797) false).map Grid.toRows)
private def box27784_4_gram4_left : Option (Grid 12) := box27784_4_gram4_leftRows.map Grid.ofRows
private theorem box27784_4_gram4_left_eq : splitChild? row27784Orientation.signs box27784_4_gram4_run0 0 0 3 4 (144255711301797) false = box27784_4_gram4_left := by decide +kernel

private def box27784_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram4_run0 0 0 3 4 (144255711301797) true).map Grid.toRows)
private def box27784_4_gram4_right : Option (Grid 12) := box27784_4_gram4_rightRows.map Grid.ofRows
private theorem box27784_4_gram4_right_eq : splitChild? row27784Orientation.signs box27784_4_gram4_run0 0 0 3 4 (144255711301797) true = box27784_4_gram4_right := by decide +kernel

private def box27784_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram4_left.bind (run row27784Orientation.signs 1 0xa041))).map Grid.toRows)
private def box27784_4_gram5_run0 : Option (Grid 12) := box27784_4_gram5_run0Rows.map Grid.ofRows
private theorem box27784_4_gram5_run0_eq : (box27784_4_gram4_left.bind (run row27784Orientation.signs 1 0xa041)) = box27784_4_gram5_run0 := by decide +kernel

private theorem box27784_4_gram5_run : box27784_4_gram4_left.bind (run row27784Orientation.signs 1 0xa041) = box27784_4_gram5_run0 :=
  box27784_4_gram5_run0_eq

private def box27784_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram5_run0 0 0 3 4 (127751718416595) false).map Grid.toRows)
private def box27784_4_gram5_left : Option (Grid 12) := box27784_4_gram5_leftRows.map Grid.ofRows
private theorem box27784_4_gram5_left_eq : splitChild? row27784Orientation.signs box27784_4_gram5_run0 0 0 3 4 (127751718416595) false = box27784_4_gram5_left := by decide +kernel

private def box27784_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_4_gram5_run0 0 0 3 4 (127751718416595) true).map Grid.toRows)
private def box27784_4_gram5_right : Option (Grid 12) := box27784_4_gram5_rightRows.map Grid.ofRows
private theorem box27784_4_gram5_right_eq : splitChild? row27784Orientation.signs box27784_4_gram5_run0 0 0 3 4 (127751718416595) true = box27784_4_gram5_right := by decide +kernel

private def box27784_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram5_left.bind (run row27784Orientation.signs 25 0x52b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384b084a084b193b0839143904380434031))).map Grid.toRows)
private def box27784_4_gram6_run0 : Option (Grid 12) := box27784_4_gram6_run0Rows.map Grid.ofRows
private theorem box27784_4_gram6_run0_eq : (box27784_4_gram5_left.bind (run row27784Orientation.signs 25 0x52b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384b084a084b193b0839143904380434031)) = box27784_4_gram6_run0 := by decide +kernel

private theorem box27784_4_gram6_run : box27784_4_gram5_left.bind (run row27784Orientation.signs 25 0x52b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384b084a084b193b0839143904380434031) = box27784_4_gram6_run0 :=
  box27784_4_gram6_run0_eq

def box27784_4_gram6 : Tree 12 := .close 25 0x52b6b265b284827452a342a3a273b57142a032a0b490827073a471a470a4a3847384b084a084b193b0839143904380434031
private theorem box27784_4_gram6_checked : box27784_4_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_4_gram6_run (by decide +kernel)

private def box27784_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram5_right.bind (run row27784Orientation.signs 16 0x52b6b26552a3b273a273b57132a071a4b3847384a084b19391438043a3414031))).map Grid.toRows)
private def box27784_4_gram7_run0 : Option (Grid 12) := box27784_4_gram7_run0Rows.map Grid.ofRows
private theorem box27784_4_gram7_run0_eq : (box27784_4_gram5_right.bind (run row27784Orientation.signs 16 0x52b6b26552a3b273a273b57132a071a4b3847384a084b19391438043a3414031)) = box27784_4_gram7_run0 := by decide +kernel

private theorem box27784_4_gram7_run : box27784_4_gram5_right.bind (run row27784Orientation.signs 16 0x52b6b26552a3b273a273b57132a071a4b3847384a084b19391438043a3414031) = box27784_4_gram7_run0 :=
  box27784_4_gram7_run0_eq

def box27784_4_gram7 : Tree 12 := .close 16 0x52b6b26552a3b273a273b57132a071a4b3847384a084b19391438043a3414031
private theorem box27784_4_gram7_checked : box27784_4_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_4_gram7_run (by decide +kernel)

def box27784_4_gram5 : Tree 12 := .split 1 0xa041 3 4 (127751718416595) box27784_4_gram6 box27784_4_gram7
private theorem box27784_4_gram5_checked : box27784_4_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_4_gram5_run box27784_4_gram5_left_eq box27784_4_gram5_right_eq box27784_4_gram6_checked box27784_4_gram7_checked

private def box27784_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_4_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_4_gram8_run0 : Option (Grid 12) := box27784_4_gram8_run0Rows.map Grid.ofRows
private theorem box27784_4_gram8_run0_eq : (box27784_4_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_4_gram8_run0 := by decide +kernel

private theorem box27784_4_gram8_run : box27784_4_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_4_gram8_run0 :=
  box27784_4_gram8_run0_eq

def box27784_4_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_4_gram8_checked : box27784_4_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_4_gram8_run (by decide +kernel)

def box27784_4_gram4 : Tree 12 := .split 1 0xb384 3 4 (144255711301797) box27784_4_gram5 box27784_4_gram8
private theorem box27784_4_gram4_checked : box27784_4_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_4_gram4_run box27784_4_gram4_left_eq box27784_4_gram4_right_eq box27784_4_gram5_checked box27784_4_gram8_checked

def box27784_4_gram0 : Tree 12 := .split 4 0x76b254a1a184a187 3 4 (111247725531393) box27784_4_gram1 box27784_4_gram4
private theorem box27784_4_gram0_checked : box27784_4_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_4_start = true :=
  Tree.checkToFrom_split_eq box27784_4_gram0_run box27784_4_gram0_left_eq box27784_4_gram0_right_eq box27784_4_gram1_checked box27784_4_gram4_checked

def box27784_4 : CoherenceTree 12 := .box box27784_4_gram0

theorem box27784_4_checked : box27784_4.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27784_4_gram0)
    box27784_4_start_eq box27784_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
