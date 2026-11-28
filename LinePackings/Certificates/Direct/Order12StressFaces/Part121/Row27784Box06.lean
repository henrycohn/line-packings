module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27784_6_start : Option (Grid 12) := box27784_6_startRows.map Grid.ofRows
private theorem box27784_6_start_eq : (some (angleStart row27784Pattern row27784Cuts (206004498580110, 206373934487043))) = box27784_6_start := by decide +kernel

private def box27784_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_start.bind (run row27784Orientation.signs 4 0x76b254a1a184a187))).map Grid.toRows)
private def box27784_6_gram0_run0 : Option (Grid 12) := box27784_6_gram0_run0Rows.map Grid.ofRows
private theorem box27784_6_gram0_run0_eq : (box27784_6_start.bind (run row27784Orientation.signs 4 0x76b254a1a184a187)) = box27784_6_gram0_run0 := by decide +kernel

private theorem box27784_6_gram0_run : box27784_6_start.bind (run row27784Orientation.signs 4 0x76b254a1a184a187) = box27784_6_gram0_run0 :=
  box27784_6_gram0_run0_eq

private def box27784_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram0_run0 0 0 3 4 (110275310492028) false).map Grid.toRows)
private def box27784_6_gram0_left : Option (Grid 12) := box27784_6_gram0_leftRows.map Grid.ofRows
private theorem box27784_6_gram0_left_eq : splitChild? row27784Orientation.signs box27784_6_gram0_run0 0 0 3 4 (110275310492028) false = box27784_6_gram0_left := by decide +kernel

private def box27784_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram0_run0 0 0 3 4 (110275310492028) true).map Grid.toRows)
private def box27784_6_gram0_right : Option (Grid 12) := box27784_6_gram0_rightRows.map Grid.ofRows
private theorem box27784_6_gram0_right_eq : splitChild? row27784Orientation.signs box27784_6_gram0_run0 0 0 3 4 (110275310492028) true = box27784_6_gram0_right := by decide +kernel

private def box27784_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram0_left.bind (run row27784Orientation.signs 3 0xa05143905043))).map Grid.toRows)
private def box27784_6_gram1_run0 : Option (Grid 12) := box27784_6_gram1_run0Rows.map Grid.ofRows
private theorem box27784_6_gram1_run0_eq : (box27784_6_gram0_left.bind (run row27784Orientation.signs 3 0xa05143905043)) = box27784_6_gram1_run0 := by decide +kernel

private theorem box27784_6_gram1_run : box27784_6_gram0_left.bind (run row27784Orientation.signs 3 0xa05143905043) = box27784_6_gram1_run0 :=
  box27784_6_gram1_run0_eq

private def box27784_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram1_run0 0 0 3 4 (77873036741299) false).map Grid.toRows)
private def box27784_6_gram1_left : Option (Grid 12) := box27784_6_gram1_leftRows.map Grid.ofRows
private theorem box27784_6_gram1_left_eq : splitChild? row27784Orientation.signs box27784_6_gram1_run0 0 0 3 4 (77873036741299) false = box27784_6_gram1_left := by decide +kernel

private def box27784_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram1_run0 0 0 3 4 (77873036741299) true).map Grid.toRows)
private def box27784_6_gram1_right : Option (Grid 12) := box27784_6_gram1_rightRows.map Grid.ofRows
private theorem box27784_6_gram1_right_eq : splitChild? row27784Orientation.signs box27784_6_gram1_run0 0 0 3 4 (77873036741299) true = box27784_6_gram1_right := by decide +kernel

private def box27784_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431))).map Grid.toRows)
private def box27784_6_gram2_run0 : Option (Grid 12) := box27784_6_gram2_run0Rows.map Grid.ofRows
private theorem box27784_6_gram2_run0_eq : (box27784_6_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431)) = box27784_6_gram2_run0 := by decide +kernel

private theorem box27784_6_gram2_run : box27784_6_gram1_left.bind (run row27784Orientation.signs 4 0x85a454a385435431) = box27784_6_gram2_run0 :=
  box27784_6_gram2_run0_eq

def box27784_6_gram2 : Tree 12 := .close 4 0x85a454a385435431
private theorem box27784_6_gram2_checked : box27784_6_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_6_gram2_run (by decide +kernel)

private def box27784_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram1_right.bind (run row27784Orientation.signs 29 0x81b991b8b176617576212180617575a454a3b193819354718271762121808270984061a571a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_6_gram3_run0 : Option (Grid 12) := box27784_6_gram3_run0Rows.map Grid.ofRows
private theorem box27784_6_gram3_run0_eq : (box27784_6_gram1_right.bind (run row27784Orientation.signs 29 0x81b991b8b176617576212180617575a454a3b193819354718271762121808270984061a571a480a470a4b384a384a184a0849143814380434031)) = box27784_6_gram3_run0 := by decide +kernel

private theorem box27784_6_gram3_run : box27784_6_gram1_right.bind (run row27784Orientation.signs 29 0x81b991b8b176617576212180617575a454a3b193819354718271762121808270984061a571a480a470a4b384a384a184a0849143814380434031) = box27784_6_gram3_run0 :=
  box27784_6_gram3_run0_eq

def box27784_6_gram3 : Tree 12 := .close 29 0x81b991b8b176617576212180617575a454a3b193819354718271762121808270984061a571a480a470a4b384a384a184a0849143814380434031
private theorem box27784_6_gram3_checked : box27784_6_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_6_gram3_run (by decide +kernel)

def box27784_6_gram1 : Tree 12 := .split 3 0xa05143905043 3 4 (77873036741299) box27784_6_gram2 box27784_6_gram3
private theorem box27784_6_gram1_checked : box27784_6_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_6_gram1_run box27784_6_gram1_left_eq box27784_6_gram1_right_eq box27784_6_gram2_checked box27784_6_gram3_checked

private def box27784_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram0_right.bind (run row27784Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27784_6_gram4_run0 : Option (Grid 12) := box27784_6_gram4_run0Rows.map Grid.ofRows
private theorem box27784_6_gram4_run0_eq : (box27784_6_gram0_right.bind (run row27784Orientation.signs 1 0xb384)) = box27784_6_gram4_run0 := by decide +kernel

private theorem box27784_6_gram4_run : box27784_6_gram0_right.bind (run row27784Orientation.signs 1 0xb384) = box27784_6_gram4_run0 :=
  box27784_6_gram4_run0_eq

private def box27784_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram4_run0 0 0 3 4 (142109765925716) false).map Grid.toRows)
private def box27784_6_gram4_left : Option (Grid 12) := box27784_6_gram4_leftRows.map Grid.ofRows
private theorem box27784_6_gram4_left_eq : splitChild? row27784Orientation.signs box27784_6_gram4_run0 0 0 3 4 (142109765925716) false = box27784_6_gram4_left := by decide +kernel

private def box27784_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram4_run0 0 0 3 4 (142109765925716) true).map Grid.toRows)
private def box27784_6_gram4_right : Option (Grid 12) := box27784_6_gram4_rightRows.map Grid.ofRows
private theorem box27784_6_gram4_right_eq : splitChild? row27784Orientation.signs box27784_6_gram4_run0 0 0 3 4 (142109765925716) true = box27784_6_gram4_right := by decide +kernel

private def box27784_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram4_left.bind (run row27784Orientation.signs 2 0x7384a041))).map Grid.toRows)
private def box27784_6_gram5_run0 : Option (Grid 12) := box27784_6_gram5_run0Rows.map Grid.ofRows
private theorem box27784_6_gram5_run0_eq : (box27784_6_gram4_left.bind (run row27784Orientation.signs 2 0x7384a041)) = box27784_6_gram5_run0 := by decide +kernel

private theorem box27784_6_gram5_run : box27784_6_gram4_left.bind (run row27784Orientation.signs 2 0x7384a041) = box27784_6_gram5_run0 :=
  box27784_6_gram5_run0_eq

private def box27784_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram5_run0 0 0 3 4 (126192538208872) false).map Grid.toRows)
private def box27784_6_gram5_left : Option (Grid 12) := box27784_6_gram5_leftRows.map Grid.ofRows
private theorem box27784_6_gram5_left_eq : splitChild? row27784Orientation.signs box27784_6_gram5_run0 0 0 3 4 (126192538208872) false = box27784_6_gram5_left := by decide +kernel

private def box27784_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_6_gram5_run0 0 0 3 4 (126192538208872) true).map Grid.toRows)
private def box27784_6_gram5_right : Option (Grid 12) := box27784_6_gram5_rightRows.map Grid.ofRows
private theorem box27784_6_gram5_right_eq : splitChild? row27784Orientation.signs box27784_6_gram5_run0 0 0 3 4 (126192538208872) true = box27784_6_gram5_right := by decide +kernel

private def box27784_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram5_left.bind (run row27784Orientation.signs 25 0x52b6b265b27452a3a273b57142a032a0b490b7a873a471a4ba84a384b084a084b493b193b083ba73914390438043a3414031))).map Grid.toRows)
private def box27784_6_gram6_run0 : Option (Grid 12) := box27784_6_gram6_run0Rows.map Grid.ofRows
private theorem box27784_6_gram6_run0_eq : (box27784_6_gram5_left.bind (run row27784Orientation.signs 25 0x52b6b265b27452a3a273b57142a032a0b490b7a873a471a4ba84a384b084a084b493b193b083ba73914390438043a3414031)) = box27784_6_gram6_run0 := by decide +kernel

private theorem box27784_6_gram6_run : box27784_6_gram5_left.bind (run row27784Orientation.signs 25 0x52b6b265b27452a3a273b57142a032a0b490b7a873a471a4ba84a384b084a084b493b193b083ba73914390438043a3414031) = box27784_6_gram6_run0 :=
  box27784_6_gram6_run0_eq

def box27784_6_gram6 : Tree 12 := .close 25 0x52b6b265b27452a3a273b57142a032a0b490b7a873a471a4ba84a384b084a084b493b193b083ba73914390438043a3414031
private theorem box27784_6_gram6_checked : box27784_6_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_6_gram6_run (by decide +kernel)

private def box27784_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram5_right.bind (run row27784Orientation.signs 21 0x52b6b26552a3b273a273b57132a0b7a871a4ba84b3847384b184a084b493b193ba7391438043a3414031))).map Grid.toRows)
private def box27784_6_gram7_run0 : Option (Grid 12) := box27784_6_gram7_run0Rows.map Grid.ofRows
private theorem box27784_6_gram7_run0_eq : (box27784_6_gram5_right.bind (run row27784Orientation.signs 21 0x52b6b26552a3b273a273b57132a0b7a871a4ba84b3847384b184a084b493b193ba7391438043a3414031)) = box27784_6_gram7_run0 := by decide +kernel

private theorem box27784_6_gram7_run : box27784_6_gram5_right.bind (run row27784Orientation.signs 21 0x52b6b26552a3b273a273b57132a0b7a871a4ba84b3847384b184a084b493b193ba7391438043a3414031) = box27784_6_gram7_run0 :=
  box27784_6_gram7_run0_eq

def box27784_6_gram7 : Tree 12 := .close 21 0x52b6b26552a3b273a273b57132a0b7a871a4ba84b3847384b184a084b493b193ba7391438043a3414031
private theorem box27784_6_gram7_checked : box27784_6_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_6_gram7_run (by decide +kernel)

def box27784_6_gram5 : Tree 12 := .split 2 0x7384a041 3 4 (126192538208872) box27784_6_gram6 box27784_6_gram7
private theorem box27784_6_gram5_checked : box27784_6_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_6_gram5_run box27784_6_gram5_left_eq box27784_6_gram5_right_eq box27784_6_gram6_checked box27784_6_gram7_checked

private def box27784_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_6_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_6_gram8_run0 : Option (Grid 12) := box27784_6_gram8_run0Rows.map Grid.ofRows
private theorem box27784_6_gram8_run0_eq : (box27784_6_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_6_gram8_run0 := by decide +kernel

private theorem box27784_6_gram8_run : box27784_6_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_6_gram8_run0 :=
  box27784_6_gram8_run0_eq

def box27784_6_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_6_gram8_checked : box27784_6_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_6_gram8_run (by decide +kernel)

def box27784_6_gram4 : Tree 12 := .split 1 0xb384 3 4 (142109765925716) box27784_6_gram5 box27784_6_gram8
private theorem box27784_6_gram4_checked : box27784_6_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_6_gram4_run box27784_6_gram4_left_eq box27784_6_gram4_right_eq box27784_6_gram5_checked box27784_6_gram8_checked

def box27784_6_gram0 : Tree 12 := .split 4 0x76b254a1a184a187 3 4 (110275310492028) box27784_6_gram1 box27784_6_gram4
private theorem box27784_6_gram0_checked : box27784_6_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_6_start = true :=
  Tree.checkToFrom_split_eq box27784_6_gram0_run box27784_6_gram0_left_eq box27784_6_gram0_right_eq box27784_6_gram1_checked box27784_6_gram4_checked

def box27784_6 : CoherenceTree 12 := .box box27784_6_gram0

theorem box27784_6_checked : box27784_6.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27784_6_gram0)
    box27784_6_start_eq box27784_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
