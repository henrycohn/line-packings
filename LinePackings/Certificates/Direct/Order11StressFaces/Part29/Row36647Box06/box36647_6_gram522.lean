module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram522_run : box36647_6_gram376_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram376_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram376_right

private def box36647_6_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram376_right 0 0 5 6 (95469058943211) false).map Grid.toRows)
private def box36647_6_gram522_left : Option (Grid 11) := box36647_6_gram522_leftRows.map Grid.ofRows
private theorem box36647_6_gram522_left_eq : splitChild? row36647Orientation.signs box36647_6_gram376_right 0 0 5 6 (95469058943211) false = box36647_6_gram522_left := by decide +kernel

private def box36647_6_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram376_right 0 0 5 6 (95469058943211) true).map Grid.toRows)
private def box36647_6_gram522_right : Option (Grid 11) := box36647_6_gram522_rightRows.map Grid.ofRows
private theorem box36647_6_gram522_right_eq : splitChild? row36647Orientation.signs box36647_6_gram376_right 0 0 5 6 (95469058943211) true = box36647_6_gram522_right := by decide +kernel

private def box36647_6_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram522_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_6_gram523_run0 : Option (Grid 11) := box36647_6_gram523_run0Rows.map Grid.ofRows
private theorem box36647_6_gram523_run0_eq : (box36647_6_gram522_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_6_gram523_run0 := by decide +kernel

private theorem box36647_6_gram523_run : box36647_6_gram522_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_6_gram523_run0 :=
  box36647_6_gram523_run0_eq

private def box36647_6_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram523_run0 0 0 4 5 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram523_left : Option (Grid 11) := box36647_6_gram523_leftRows.map Grid.ofRows
private theorem box36647_6_gram523_left_eq : splitChild? row36647Orientation.signs box36647_6_gram523_run0 0 0 4 5 (146347924167765) false = box36647_6_gram523_left := by decide +kernel

private def box36647_6_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram523_run0 0 0 4 5 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram523_right : Option (Grid 11) := box36647_6_gram523_rightRows.map Grid.ofRows
private theorem box36647_6_gram523_right_eq : splitChild? row36647Orientation.signs box36647_6_gram523_run0 0 0 4 5 (146347924167765) true = box36647_6_gram523_right := by decide +kernel

private def box36647_6_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram523_left.bind (run row36647Orientation.signs 4 0x425121a661949154))).map Grid.toRows)
private def box36647_6_gram524_run0 : Option (Grid 11) := box36647_6_gram524_run0Rows.map Grid.ofRows
private theorem box36647_6_gram524_run0_eq : (box36647_6_gram523_left.bind (run row36647Orientation.signs 4 0x425121a661949154)) = box36647_6_gram524_run0 := by decide +kernel

private theorem box36647_6_gram524_run : box36647_6_gram523_left.bind (run row36647Orientation.signs 4 0x425121a661949154) = box36647_6_gram524_run0 :=
  box36647_6_gram524_run0_eq

private def box36647_6_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram524_run0 0 0 4 6 (-44590193718658) false).map Grid.toRows)
private def box36647_6_gram524_left : Option (Grid 11) := box36647_6_gram524_leftRows.map Grid.ofRows
private theorem box36647_6_gram524_left_eq : splitChild? row36647Orientation.signs box36647_6_gram524_run0 0 0 4 6 (-44590193718658) false = box36647_6_gram524_left := by decide +kernel

private def box36647_6_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram524_run0 0 0 4 6 (-44590193718658) true).map Grid.toRows)
private def box36647_6_gram524_right : Option (Grid 11) := box36647_6_gram524_rightRows.map Grid.ofRows
private theorem box36647_6_gram524_right_eq : splitChild? row36647Orientation.signs box36647_6_gram524_run0 0 0 4 6 (-44590193718658) true = box36647_6_gram524_right := by decide +kernel

private def box36647_6_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram524_left.bind (run row36647Orientation.signs 6 0xa054a462425142a621a66194))).map Grid.toRows)
private def box36647_6_gram525_run0 : Option (Grid 11) := box36647_6_gram525_run0Rows.map Grid.ofRows
private theorem box36647_6_gram525_run0_eq : (box36647_6_gram524_left.bind (run row36647Orientation.signs 6 0xa054a462425142a621a66194)) = box36647_6_gram525_run0 := by decide +kernel

private theorem box36647_6_gram525_run : box36647_6_gram524_left.bind (run row36647Orientation.signs 6 0xa054a462425142a621a66194) = box36647_6_gram525_run0 :=
  box36647_6_gram525_run0_eq

def box36647_6_gram525 : Tree 11 := .close 6 0xa054a462425142a621a66194
private theorem box36647_6_gram525_checked : box36647_6_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram524_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram525_run (by decide +kernel)

private def box36647_6_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram524_right.bind (run row36647Orientation.signs 4 0x42a6a46542656541))).map Grid.toRows)
private def box36647_6_gram526_run0 : Option (Grid 11) := box36647_6_gram526_run0Rows.map Grid.ofRows
private theorem box36647_6_gram526_run0_eq : (box36647_6_gram524_right.bind (run row36647Orientation.signs 4 0x42a6a46542656541)) = box36647_6_gram526_run0 := by decide +kernel

private theorem box36647_6_gram526_run : box36647_6_gram524_right.bind (run row36647Orientation.signs 4 0x42a6a46542656541) = box36647_6_gram526_run0 :=
  box36647_6_gram526_run0_eq

def box36647_6_gram526 : Tree 11 := .close 4 0x42a6a46542656541
private theorem box36647_6_gram526_checked : box36647_6_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram524_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram526_run (by decide +kernel)

def box36647_6_gram524 : Tree 11 := .split 4 0x425121a661949154 4 6 (-44590193718658) box36647_6_gram525 box36647_6_gram526
private theorem box36647_6_gram524_checked : box36647_6_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram523_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram524_run box36647_6_gram524_left_eq box36647_6_gram524_right_eq box36647_6_gram525_checked box36647_6_gram526_checked

private def box36647_6_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram523_right.bind (run row36647Orientation.signs 8 0x425121506194915495415041915440519541504142a69154a45140519541))).map Grid.toRows)
private def box36647_6_gram527_run0 : Option (Grid 11) := box36647_6_gram527_run0Rows.map Grid.ofRows
private theorem box36647_6_gram527_run0_eq : (box36647_6_gram523_right.bind (run row36647Orientation.signs 8 0x425121506194915495415041915440519541504142a69154a45140519541)) = box36647_6_gram527_run0 := by decide +kernel

private def box36647_6_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram527_run0.bind (run row36647Orientation.signs 7 0x4251215061949154954150419154))).map Grid.toRows)
private def box36647_6_gram527_run8 : Option (Grid 11) := box36647_6_gram527_run8Rows.map Grid.ofRows
private theorem box36647_6_gram527_run8_eq : (box36647_6_gram527_run0.bind (run row36647Orientation.signs 7 0x4251215061949154954150419154)) = box36647_6_gram527_run8 := by decide +kernel

private theorem box36647_6_gram527_run : box36647_6_gram523_right.bind (run row36647Orientation.signs 15 0x425121506194915495415041915440519541504142a69154a45140519541) = box36647_6_gram527_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x425121506194915495415041915440519541504142a69154a45140519541 box36647_6_gram527_run0_eq (box36647_6_gram527_run8_eq)

private def box36647_6_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram527_run8 0 0 4 6 (-44590193718658) false).map Grid.toRows)
private def box36647_6_gram527_left : Option (Grid 11) := box36647_6_gram527_leftRows.map Grid.ofRows
private theorem box36647_6_gram527_left_eq : splitChild? row36647Orientation.signs box36647_6_gram527_run8 0 0 4 6 (-44590193718658) false = box36647_6_gram527_left := by decide +kernel

private def box36647_6_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram527_run8 0 0 4 6 (-44590193718658) true).map Grid.toRows)
private def box36647_6_gram527_right : Option (Grid 11) := box36647_6_gram527_rightRows.map Grid.ofRows
private theorem box36647_6_gram527_right_eq : splitChild? row36647Orientation.signs box36647_6_gram527_run8 0 0 4 6 (-44590193718658) true = box36647_6_gram527_right := by decide +kernel

private def box36647_6_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram527_left.bind (run row36647Orientation.signs 8 0x50424251405121505042425140512150504242514051215050424251405121505042425140512150504242514051215050424251215050424251405121505042425121505042405142a66194))).map Grid.toRows)
private def box36647_6_gram528_run0 : Option (Grid 11) := box36647_6_gram528_run0Rows.map Grid.ofRows
private theorem box36647_6_gram528_run0_eq : (box36647_6_gram527_left.bind (run row36647Orientation.signs 8 0x50424251405121505042425140512150504242514051215050424251405121505042425140512150504242514051215050424251215050424251405121505042425121505042405142a66194)) = box36647_6_gram528_run0 := by decide +kernel

private def box36647_6_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram528_run0.bind (run row36647Orientation.signs 8 0x504242514051215050424251405121505042425140512150504242514051215050424251405121505042425140512150504242512150504242514051))).map Grid.toRows)
private def box36647_6_gram528_run8 : Option (Grid 11) := box36647_6_gram528_run8Rows.map Grid.ofRows
private theorem box36647_6_gram528_run8_eq : (box36647_6_gram528_run0.bind (run row36647Orientation.signs 8 0x504242514051215050424251405121505042425140512150504242514051215050424251405121505042425140512150504242512150504242514051)) = box36647_6_gram528_run8 := by decide +kernel

private def box36647_6_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram528_run8.bind (run row36647Orientation.signs 8 0x5042425140512150504242514051215050424251405121505042425140512150504242514051215050424251))).map Grid.toRows)
private def box36647_6_gram528_run16 : Option (Grid 11) := box36647_6_gram528_run16Rows.map Grid.ofRows
private theorem box36647_6_gram528_run16_eq : (box36647_6_gram528_run8.bind (run row36647Orientation.signs 8 0x5042425140512150504242514051215050424251405121505042425140512150504242514051215050424251)) = box36647_6_gram528_run16 := by decide +kernel

private def box36647_6_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram528_run16.bind (run row36647Orientation.signs 8 0x50424251405121505042425140512150504242514051215050424251))).map Grid.toRows)
private def box36647_6_gram528_run24 : Option (Grid 11) := box36647_6_gram528_run24Rows.map Grid.ofRows
private theorem box36647_6_gram528_run24_eq : (box36647_6_gram528_run16.bind (run row36647Orientation.signs 8 0x50424251405121505042425140512150504242514051215050424251)) = box36647_6_gram528_run24 := by decide +kernel

private def box36647_6_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram528_run24.bind (run row36647Orientation.signs 6 0x504242514051215050424251))).map Grid.toRows)
private def box36647_6_gram528_run32 : Option (Grid 11) := box36647_6_gram528_run32Rows.map Grid.ofRows
private theorem box36647_6_gram528_run32_eq : (box36647_6_gram528_run24.bind (run row36647Orientation.signs 6 0x504242514051215050424251)) = box36647_6_gram528_run32 := by decide +kernel

private theorem box36647_6_gram528_run : box36647_6_gram527_left.bind (run row36647Orientation.signs 38 0x50424251405121505042425140512150504242514051215050424251405121505042425140512150504242514051215050424251215050424251405121505042425121505042405142a66194) = box36647_6_gram528_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x50424251405121505042425140512150504242514051215050424251405121505042425140512150504242514051215050424251215050424251405121505042425121505042405142a66194 box36647_6_gram528_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x504242514051215050424251405121505042425140512150504242514051215050424251405121505042425140512150504242512150504242514051 box36647_6_gram528_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x5042425140512150504242514051215050424251405121505042425140512150504242514051215050424251 box36647_6_gram528_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x50424251405121505042425140512150504242514051215050424251 box36647_6_gram528_run24_eq (box36647_6_gram528_run32_eq))))

private def box36647_6_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram528_run32 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram528_left : Option (Grid 11) := box36647_6_gram528_leftRows.map Grid.ofRows
private theorem box36647_6_gram528_left_eq : splitChild? row36647Orientation.signs box36647_6_gram528_run32 0 0 5 6 (44590193718657) false = box36647_6_gram528_left := by decide +kernel

private def box36647_6_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram528_run32 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram528_right : Option (Grid 11) := box36647_6_gram528_rightRows.map Grid.ofRows
private theorem box36647_6_gram528_right_eq : splitChild? row36647Orientation.signs box36647_6_gram528_run32 0 0 5 6 (44590193718657) true = box36647_6_gram528_right := by decide +kernel

private def box36647_6_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram528_left.bind (run row36647Orientation.signs 8 0x645265425461645142516541215042a661a5a4655042425140512150))).map Grid.toRows)
private def box36647_6_gram529_run0 : Option (Grid 11) := box36647_6_gram529_run0Rows.map Grid.ofRows
private theorem box36647_6_gram529_run0_eq : (box36647_6_gram528_left.bind (run row36647Orientation.signs 8 0x645265425461645142516541215042a661a5a4655042425140512150)) = box36647_6_gram529_run0 := by decide +kernel

private def box36647_6_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram529_run0.bind (run row36647Orientation.signs 6 0x645265425461645142516541))).map Grid.toRows)
private def box36647_6_gram529_run8 : Option (Grid 11) := box36647_6_gram529_run8Rows.map Grid.ofRows
private theorem box36647_6_gram529_run8_eq : (box36647_6_gram529_run0.bind (run row36647Orientation.signs 6 0x645265425461645142516541)) = box36647_6_gram529_run8 := by decide +kernel

private theorem box36647_6_gram529_run : box36647_6_gram528_left.bind (run row36647Orientation.signs 14 0x645265425461645142516541215042a661a5a4655042425140512150) = box36647_6_gram529_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x645265425461645142516541215042a661a5a4655042425140512150 box36647_6_gram529_run0_eq (box36647_6_gram529_run8_eq)

def box36647_6_gram529 : Tree 11 := .close 14 0x645265425461645142516541215042a661a5a4655042425140512150
private theorem box36647_6_gram529_checked : box36647_6_gram529.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram528_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram529_run (by decide +kernel)

private def box36647_6_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram528_right.bind (run row36647Orientation.signs 8 0xa054a462546242a6a2646452a4514251215042a6a26554626452504242512150))).map Grid.toRows)
private def box36647_6_gram530_run0 : Option (Grid 11) := box36647_6_gram530_run0Rows.map Grid.ofRows
private theorem box36647_6_gram530_run0_eq : (box36647_6_gram528_right.bind (run row36647Orientation.signs 8 0xa054a462546242a6a2646452a4514251215042a6a26554626452504242512150)) = box36647_6_gram530_run0 := by decide +kernel

private def box36647_6_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram530_run0.bind (run row36647Orientation.signs 8 0xa054a462546242a6a2646452a4514251))).map Grid.toRows)
private def box36647_6_gram530_run8 : Option (Grid 11) := box36647_6_gram530_run8Rows.map Grid.ofRows
private theorem box36647_6_gram530_run8_eq : (box36647_6_gram530_run0.bind (run row36647Orientation.signs 8 0xa054a462546242a6a2646452a4514251)) = box36647_6_gram530_run8 := by decide +kernel

private theorem box36647_6_gram530_run : box36647_6_gram528_right.bind (run row36647Orientation.signs 16 0xa054a462546242a6a2646452a4514251215042a6a26554626452504242512150) = box36647_6_gram530_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa054a462546242a6a2646452a4514251215042a6a26554626452504242512150 box36647_6_gram530_run0_eq (box36647_6_gram530_run8_eq)

def box36647_6_gram530 : Tree 11 := .close 16 0xa054a462546242a6a2646452a4514251215042a6a26554626452504242512150
private theorem box36647_6_gram530_checked : box36647_6_gram530.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram528_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram530_run (by decide +kernel)

def box36647_6_gram528 : Tree 11 := .split 38 0x50424251405121505042425140512150504242514051215050424251405121505042425140512150504242514051215050424251215050424251405121505042425121505042405142a66194 5 6 (44590193718657) box36647_6_gram529 box36647_6_gram530
private theorem box36647_6_gram528_checked : box36647_6_gram528.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram527_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram528_run box36647_6_gram528_left_eq box36647_6_gram528_right_eq box36647_6_gram529_checked box36647_6_gram530_checked

private def box36647_6_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram527_right.bind (run row36647Orientation.signs 7 0x654154a661a46194a46261526541))).map Grid.toRows)
private def box36647_6_gram531_run0 : Option (Grid 11) := box36647_6_gram531_run0Rows.map Grid.ofRows
private theorem box36647_6_gram531_run0_eq : (box36647_6_gram527_right.bind (run row36647Orientation.signs 7 0x654154a661a46194a46261526541)) = box36647_6_gram531_run0 := by decide +kernel

private theorem box36647_6_gram531_run : box36647_6_gram527_right.bind (run row36647Orientation.signs 7 0x654154a661a46194a46261526541) = box36647_6_gram531_run0 :=
  box36647_6_gram531_run0_eq

def box36647_6_gram531 : Tree 11 := .close 7 0x654154a661a46194a46261526541
private theorem box36647_6_gram531_checked : box36647_6_gram531.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram527_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram531_run (by decide +kernel)

def box36647_6_gram527 : Tree 11 := .split 15 0x425121506194915495415041915440519541504142a69154a45140519541 4 6 (-44590193718658) box36647_6_gram528 box36647_6_gram531
private theorem box36647_6_gram527_checked : box36647_6_gram527.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram523_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram527_run box36647_6_gram527_left_eq box36647_6_gram527_right_eq box36647_6_gram528_checked box36647_6_gram531_checked

def box36647_6_gram523 : Tree 11 := .split 2 0x61a5a265 4 5 (146347924167765) box36647_6_gram524 box36647_6_gram527
private theorem box36647_6_gram523_checked : box36647_6_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram522_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram523_run box36647_6_gram523_left_eq box36647_6_gram523_right_eq box36647_6_gram524_checked box36647_6_gram527_checked

private theorem box36647_6_gram532_run : box36647_6_gram522_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram522_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram522_right

private def box36647_6_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram522_right 0 0 4 5 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram532_left : Option (Grid 11) := box36647_6_gram532_leftRows.map Grid.ofRows
private theorem box36647_6_gram532_left_eq : splitChild? row36647Orientation.signs box36647_6_gram522_right 0 0 4 5 (146347924167765) false = box36647_6_gram532_left := by decide +kernel

private def box36647_6_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram522_right 0 0 4 5 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram532_right : Option (Grid 11) := box36647_6_gram532_rightRows.map Grid.ofRows
private theorem box36647_6_gram532_right_eq : splitChild? row36647Orientation.signs box36647_6_gram522_right 0 0 4 5 (146347924167765) true = box36647_6_gram532_right := by decide +kernel

private theorem box36647_6_gram533_run : box36647_6_gram532_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram532_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram532_left

private def box36647_6_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram532_left 0 0 4 6 (-44590193718658) false).map Grid.toRows)
private def box36647_6_gram533_left : Option (Grid 11) := box36647_6_gram533_leftRows.map Grid.ofRows
private theorem box36647_6_gram533_left_eq : splitChild? row36647Orientation.signs box36647_6_gram532_left 0 0 4 6 (-44590193718658) false = box36647_6_gram533_left := by decide +kernel

private def box36647_6_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram532_left 0 0 4 6 (-44590193718658) true).map Grid.toRows)
private def box36647_6_gram533_right : Option (Grid 11) := box36647_6_gram533_rightRows.map Grid.ofRows
private theorem box36647_6_gram533_right_eq : splitChild? row36647Orientation.signs box36647_6_gram532_left 0 0 4 6 (-44590193718658) true = box36647_6_gram533_right := by decide +kernel

private def box36647_6_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram533_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_6_gram534_run0 : Option (Grid 11) := box36647_6_gram534_run0Rows.map Grid.ofRows
private theorem box36647_6_gram534_run0_eq : (box36647_6_gram533_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_6_gram534_run0 := by decide +kernel

private theorem box36647_6_gram534_run : box36647_6_gram533_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_6_gram534_run0 :=
  box36647_6_gram534_run0_eq

private def box36647_6_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram534_run0 0 0 5 6 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram534_left : Option (Grid 11) := box36647_6_gram534_leftRows.map Grid.ofRows
private theorem box36647_6_gram534_left_eq : splitChild? row36647Orientation.signs box36647_6_gram534_run0 0 0 5 6 (146347924167765) false = box36647_6_gram534_left := by decide +kernel

private def box36647_6_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram534_run0 0 0 5 6 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram534_right : Option (Grid 11) := box36647_6_gram534_rightRows.map Grid.ofRows
private theorem box36647_6_gram534_right_eq : splitChild? row36647Orientation.signs box36647_6_gram534_run0 0 0 5 6 (146347924167765) true = box36647_6_gram534_right := by decide +kernel

private def box36647_6_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram534_left.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a695646452425121a6615242a621a5a265))).map Grid.toRows)
private def box36647_6_gram535_run0 : Option (Grid 11) := box36647_6_gram535_run0Rows.map Grid.ofRows
private theorem box36647_6_gram535_run0_eq : (box36647_6_gram534_left.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a695646452425121a6615242a621a5a265)) = box36647_6_gram535_run0 := by decide +kernel

private def box36647_6_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram535_run0.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a6))).map Grid.toRows)
private def box36647_6_gram535_run8 : Option (Grid 11) := box36647_6_gram535_run8Rows.map Grid.ofRows
private theorem box36647_6_gram535_run8_eq : (box36647_6_gram535_run0.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a6)) = box36647_6_gram535_run8 := by decide +kernel

private def box36647_6_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram535_run8.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542))).map Grid.toRows)
private def box36647_6_gram535_run16 : Option (Grid 11) := box36647_6_gram535_run16Rows.map Grid.ofRows
private theorem box36647_6_gram535_run16_eq : (box36647_6_gram535_run8.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542)) = box36647_6_gram535_run16 := by decide +kernel

private def box36647_6_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram535_run16.bind (run row36647Orientation.signs 8 0x61949164615454626452615265424251))).map Grid.toRows)
private def box36647_6_gram535_run24 : Option (Grid 11) := box36647_6_gram535_run24Rows.map Grid.ofRows
private theorem box36647_6_gram535_run24_eq : (box36647_6_gram535_run16.bind (run row36647Orientation.signs 8 0x61949164615454626452615265424251)) = box36647_6_gram535_run24 := by decide +kernel

private theorem box36647_6_gram535_run : box36647_6_gram534_left.bind (run row36647Orientation.signs 32 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a695646452425121a6615242a621a5a265) = box36647_6_gram535_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a695646452425121a6615242a621a5a265 box36647_6_gram535_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a6 box36647_6_gram535_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x6194916461545462645261526542425142a621a6a26561949154546264526542 box36647_6_gram535_run16_eq (box36647_6_gram535_run24_eq)))

def box36647_6_gram535 : Tree 11 := .close 32 0x6194916461545462645261526542425142a621a6a26561949154546264526542425142a621a6619495649154645242a695646452425121a6615242a621a5a265
private theorem box36647_6_gram535_checked : box36647_6_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram534_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram535_run (by decide +kernel)

private def box36647_6_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram534_right.bind (run row36647Orientation.signs 8 0x7642425121504276769464727462506260524297769474625062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_6_gram536_run0 : Option (Grid 11) := box36647_6_gram536_run0Rows.map Grid.ofRows
private theorem box36647_6_gram536_run0_eq : (box36647_6_gram534_right.bind (run row36647Orientation.signs 8 0x7642425121504276769464727462506260524297769474625062605242514296927621a5a265506276526052)) = box36647_6_gram536_run0 := by decide +kernel

private def box36647_6_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram536_run0.bind (run row36647Orientation.signs 8 0x76424251215042767694647274625062605242977694746250626052))).map Grid.toRows)
private def box36647_6_gram536_run8 : Option (Grid 11) := box36647_6_gram536_run8Rows.map Grid.ofRows
private theorem box36647_6_gram536_run8_eq : (box36647_6_gram536_run0.bind (run row36647Orientation.signs 8 0x76424251215042767694647274625062605242977694746250626052)) = box36647_6_gram536_run8 := by decide +kernel

private def box36647_6_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram536_run8.bind (run row36647Orientation.signs 6 0x764242512150427676946472))).map Grid.toRows)
private def box36647_6_gram536_run16 : Option (Grid 11) := box36647_6_gram536_run16Rows.map Grid.ofRows
private theorem box36647_6_gram536_run16_eq : (box36647_6_gram536_run8.bind (run row36647Orientation.signs 6 0x764242512150427676946472)) = box36647_6_gram536_run16 := by decide +kernel

private theorem box36647_6_gram536_run : box36647_6_gram534_right.bind (run row36647Orientation.signs 22 0x7642425121504276769464727462506260524297769474625062605242514296927621a5a265506276526052) = box36647_6_gram536_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7642425121504276769464727462506260524297769474625062605242514296927621a5a265506276526052 box36647_6_gram536_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x76424251215042767694647274625062605242977694746250626052 box36647_6_gram536_run8_eq (box36647_6_gram536_run16_eq))

def box36647_6_gram536 : Tree 11 := .close 22 0x7642425121504276769464727462506260524297769474625062605242514296927621a5a265506276526052
private theorem box36647_6_gram536_checked : box36647_6_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram534_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram536_run (by decide +kernel)

def box36647_6_gram534 : Tree 11 := .split 3 0x619491549564 5 6 (146347924167765) box36647_6_gram535 box36647_6_gram536
private theorem box36647_6_gram534_checked : box36647_6_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram533_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram534_run box36647_6_gram534_left_eq box36647_6_gram534_right_eq box36647_6_gram535_checked box36647_6_gram536_checked

private theorem box36647_6_gram537_run : box36647_6_gram533_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram533_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram533_right

private def box36647_6_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram533_right 0 0 5 6 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram537_left : Option (Grid 11) := box36647_6_gram537_leftRows.map Grid.ofRows
private theorem box36647_6_gram537_left_eq : splitChild? row36647Orientation.signs box36647_6_gram533_right 0 0 5 6 (146347924167765) false = box36647_6_gram537_left := by decide +kernel

private def box36647_6_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram533_right 0 0 5 6 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram537_right : Option (Grid 11) := box36647_6_gram537_rightRows.map Grid.ofRows
private theorem box36647_6_gram537_right_eq : splitChild? row36647Orientation.signs box36647_6_gram533_right 0 0 5 6 (146347924167765) true = box36647_6_gram537_right := by decide +kernel

private def box36647_6_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram537_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265))).map Grid.toRows)
private def box36647_6_gram538_run0 : Option (Grid 11) := box36647_6_gram538_run0Rows.map Grid.ofRows
private theorem box36647_6_gram538_run0_eq : (box36647_6_gram537_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265)) = box36647_6_gram538_run0 := by decide +kernel

private theorem box36647_6_gram538_run : box36647_6_gram537_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265) = box36647_6_gram538_run0 :=
  box36647_6_gram538_run0_eq

def box36647_6_gram538 : Tree 11 := .close 5 0x6542425142a621a5a265
private theorem box36647_6_gram538_checked : box36647_6_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram537_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram538_run (by decide +kernel)

private def box36647_6_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram537_right.bind (run row36647Orientation.signs 8 0x4296927664727642425142a621a5a2657652))).map Grid.toRows)
private def box36647_6_gram539_run0 : Option (Grid 11) := box36647_6_gram539_run0Rows.map Grid.ofRows
private theorem box36647_6_gram539_run0_eq : (box36647_6_gram537_right.bind (run row36647Orientation.signs 8 0x4296927664727642425142a621a5a2657652)) = box36647_6_gram539_run0 := by decide +kernel

private def box36647_6_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram539_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_6_gram539_run8 : Option (Grid 11) := box36647_6_gram539_run8Rows.map Grid.ofRows
private theorem box36647_6_gram539_run8_eq : (box36647_6_gram539_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_6_gram539_run8 := by decide +kernel

private theorem box36647_6_gram539_run : box36647_6_gram537_right.bind (run row36647Orientation.signs 9 0x4296927664727642425142a621a5a2657652) = box36647_6_gram539_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4296927664727642425142a621a5a2657652 box36647_6_gram539_run0_eq (box36647_6_gram539_run8_eq)

def box36647_6_gram539 : Tree 11 := .close 9 0x4296927664727642425142a621a5a2657652
private theorem box36647_6_gram539_checked : box36647_6_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram537_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram539_run (by decide +kernel)

def box36647_6_gram537 : Tree 11 := .split 0 0x0 5 6 (146347924167765) box36647_6_gram538 box36647_6_gram539
private theorem box36647_6_gram537_checked : box36647_6_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram533_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram537_run box36647_6_gram537_left_eq box36647_6_gram537_right_eq box36647_6_gram538_checked box36647_6_gram539_checked

def box36647_6_gram533 : Tree 11 := .split 0 0x0 4 6 (-44590193718658) box36647_6_gram534 box36647_6_gram537
private theorem box36647_6_gram533_checked : box36647_6_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram532_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram533_run box36647_6_gram533_left_eq box36647_6_gram533_right_eq box36647_6_gram534_checked box36647_6_gram537_checked

private def box36647_6_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram532_right.bind (run row36647Orientation.signs 8 0x74514251215050414051504140515041a45140515041))).map Grid.toRows)
private def box36647_6_gram540_run0 : Option (Grid 11) := box36647_6_gram540_run0Rows.map Grid.ofRows
private theorem box36647_6_gram540_run0_eq : (box36647_6_gram532_right.bind (run row36647Orientation.signs 8 0x74514251215050414051504140515041a45140515041)) = box36647_6_gram540_run0 := by decide +kernel

private def box36647_6_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram540_run0.bind (run row36647Orientation.signs 3 0x745142512150))).map Grid.toRows)
private def box36647_6_gram540_run8 : Option (Grid 11) := box36647_6_gram540_run8Rows.map Grid.ofRows
private theorem box36647_6_gram540_run8_eq : (box36647_6_gram540_run0.bind (run row36647Orientation.signs 3 0x745142512150)) = box36647_6_gram540_run8 := by decide +kernel

private theorem box36647_6_gram540_run : box36647_6_gram532_right.bind (run row36647Orientation.signs 11 0x74514251215050414051504140515041a45140515041) = box36647_6_gram540_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x74514251215050414051504140515041a45140515041 box36647_6_gram540_run0_eq (box36647_6_gram540_run8_eq)

private def box36647_6_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram540_run8 0 0 4 6 (-44590193718658) false).map Grid.toRows)
private def box36647_6_gram540_left : Option (Grid 11) := box36647_6_gram540_leftRows.map Grid.ofRows
private theorem box36647_6_gram540_left_eq : splitChild? row36647Orientation.signs box36647_6_gram540_run8 0 0 4 6 (-44590193718658) false = box36647_6_gram540_left := by decide +kernel

private def box36647_6_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram540_run8 0 0 4 6 (-44590193718658) true).map Grid.toRows)
private def box36647_6_gram540_right : Option (Grid 11) := box36647_6_gram540_rightRows.map Grid.ofRows
private theorem box36647_6_gram540_right_eq : splitChild? row36647Orientation.signs box36647_6_gram540_run8 0 0 4 6 (-44590193718658) true = box36647_6_gram540_right := by decide +kernel

private def box36647_6_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram540_left.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_6_gram541_run0 : Option (Grid 11) := box36647_6_gram541_run0Rows.map Grid.ofRows
private theorem box36647_6_gram541_run0_eq : (box36647_6_gram540_left.bind (run row36647Orientation.signs 1 0xa964)) = box36647_6_gram541_run0 := by decide +kernel

private theorem box36647_6_gram541_run : box36647_6_gram540_left.bind (run row36647Orientation.signs 1 0xa964) = box36647_6_gram541_run0 :=
  box36647_6_gram541_run0_eq

private def box36647_6_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram541_run0 0 0 5 6 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram541_left : Option (Grid 11) := box36647_6_gram541_leftRows.map Grid.ofRows
private theorem box36647_6_gram541_left_eq : splitChild? row36647Orientation.signs box36647_6_gram541_run0 0 0 5 6 (146347924167765) false = box36647_6_gram541_left := by decide +kernel

private def box36647_6_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram541_run0 0 0 5 6 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram541_right : Option (Grid 11) := box36647_6_gram541_rightRows.map Grid.ofRows
private theorem box36647_6_gram541_right_eq : splitChild? row36647Orientation.signs box36647_6_gram541_run0 0 0 5 6 (146347924167765) true = box36647_6_gram541_right := by decide +kernel

private def box36647_6_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram541_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_6_gram542_run0 : Option (Grid 11) := box36647_6_gram542_run0Rows.map Grid.ofRows
private theorem box36647_6_gram542_run0_eq : (box36647_6_gram541_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_6_gram542_run0 := by decide +kernel

private theorem box36647_6_gram542_run : box36647_6_gram541_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_6_gram542_run0 :=
  box36647_6_gram542_run0_eq

private def box36647_6_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram542_run0 0 0 4 5 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram542_left : Option (Grid 11) := box36647_6_gram542_leftRows.map Grid.ofRows
private theorem box36647_6_gram542_left_eq : splitChild? row36647Orientation.signs box36647_6_gram542_run0 0 0 4 5 (171787356780042) false = box36647_6_gram542_left := by decide +kernel

private def box36647_6_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram542_run0 0 0 4 5 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram542_right : Option (Grid 11) := box36647_6_gram542_rightRows.map Grid.ofRows
private theorem box36647_6_gram542_right_eq : splitChild? row36647Orientation.signs box36647_6_gram542_run0 0 0 4 5 (171787356780042) true = box36647_6_gram542_right := by decide +kernel

private def box36647_6_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram542_left.bind (run row36647Orientation.signs 7 0x64a1a461a4216194a26491544251))).map Grid.toRows)
private def box36647_6_gram543_run0 : Option (Grid 11) := box36647_6_gram543_run0Rows.map Grid.ofRows
private theorem box36647_6_gram543_run0_eq : (box36647_6_gram542_left.bind (run row36647Orientation.signs 7 0x64a1a461a4216194a26491544251)) = box36647_6_gram543_run0 := by decide +kernel

private theorem box36647_6_gram543_run : box36647_6_gram542_left.bind (run row36647Orientation.signs 7 0x64a1a461a4216194a26491544251) = box36647_6_gram543_run0 :=
  box36647_6_gram543_run0_eq

def box36647_6_gram543 : Tree 11 := .close 7 0x64a1a461a4216194a26491544251
private theorem box36647_6_gram543_checked : box36647_6_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram542_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram543_run (by decide +kernel)

private def box36647_6_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram542_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_6_gram544_run0 : Option (Grid 11) := box36647_6_gram544_run0Rows.map Grid.ofRows
private theorem box36647_6_gram544_run0_eq : (box36647_6_gram542_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_6_gram544_run0 := by decide +kernel

private theorem box36647_6_gram544_run : box36647_6_gram542_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_6_gram544_run0 :=
  box36647_6_gram544_run0_eq

def box36647_6_gram544 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_6_gram544_checked : box36647_6_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram542_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram544_run (by decide +kernel)

def box36647_6_gram542 : Tree 11 := .split 3 0x42a6a2656152 4 5 (171787356780042) box36647_6_gram543 box36647_6_gram544
private theorem box36647_6_gram542_checked : box36647_6_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram541_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram542_run box36647_6_gram542_left_eq box36647_6_gram542_right_eq box36647_6_gram543_checked box36647_6_gram544_checked

private def box36647_6_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram541_right.bind (run row36647Orientation.signs 8 0x4276429692a191a4915471a2954195a69276a265915495627652))).map Grid.toRows)
private def box36647_6_gram545_run0 : Option (Grid 11) := box36647_6_gram545_run0Rows.map Grid.ofRows
private theorem box36647_6_gram545_run0_eq : (box36647_6_gram541_right.bind (run row36647Orientation.signs 8 0x4276429692a191a4915471a2954195a69276a265915495627652)) = box36647_6_gram545_run0 := by decide +kernel

private def box36647_6_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram545_run0.bind (run row36647Orientation.signs 5 0x4276429692a191a49154))).map Grid.toRows)
private def box36647_6_gram545_run8 : Option (Grid 11) := box36647_6_gram545_run8Rows.map Grid.ofRows
private theorem box36647_6_gram545_run8_eq : (box36647_6_gram545_run0.bind (run row36647Orientation.signs 5 0x4276429692a191a49154)) = box36647_6_gram545_run8 := by decide +kernel

private theorem box36647_6_gram545_run : box36647_6_gram541_right.bind (run row36647Orientation.signs 13 0x4276429692a191a4915471a2954195a69276a265915495627652) = box36647_6_gram545_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4276429692a191a4915471a2954195a69276a265915495627652 box36647_6_gram545_run0_eq (box36647_6_gram545_run8_eq)

private def box36647_6_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram545_run8 0 0 4 5 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram545_left : Option (Grid 11) := box36647_6_gram545_leftRows.map Grid.ofRows
private theorem box36647_6_gram545_left_eq : splitChild? row36647Orientation.signs box36647_6_gram545_run8 0 0 4 5 (171787356780042) false = box36647_6_gram545_left := by decide +kernel

private def box36647_6_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram545_run8 0 0 4 5 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram545_right : Option (Grid 11) := box36647_6_gram545_rightRows.map Grid.ofRows
private theorem box36647_6_gram545_right_eq : splitChild? row36647Orientation.signs box36647_6_gram545_run8 0 0 4 5 (171787356780042) true = box36647_6_gram545_right := by decide +kernel

private def box36647_6_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram545_left.bind (run row36647Orientation.signs 8 0xa172a7627642425121a4a264715474624251))).map Grid.toRows)
private def box36647_6_gram546_run0 : Option (Grid 11) := box36647_6_gram546_run0Rows.map Grid.ofRows
private theorem box36647_6_gram546_run0_eq : (box36647_6_gram545_left.bind (run row36647Orientation.signs 8 0xa172a7627642425121a4a264715474624251)) = box36647_6_gram546_run0 := by decide +kernel

private def box36647_6_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram546_run0.bind (run row36647Orientation.signs 1 0xa172))).map Grid.toRows)
private def box36647_6_gram546_run8 : Option (Grid 11) := box36647_6_gram546_run8Rows.map Grid.ofRows
private theorem box36647_6_gram546_run8_eq : (box36647_6_gram546_run0.bind (run row36647Orientation.signs 1 0xa172)) = box36647_6_gram546_run8 := by decide +kernel

private theorem box36647_6_gram546_run : box36647_6_gram545_left.bind (run row36647Orientation.signs 9 0xa172a7627642425121a4a264715474624251) = box36647_6_gram546_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa172a7627642425121a4a264715474624251 box36647_6_gram546_run0_eq (box36647_6_gram546_run8_eq)

def box36647_6_gram546 : Tree 11 := .close 9 0xa172a7627642425121a4a264715474624251
private theorem box36647_6_gram546_checked : box36647_6_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram545_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram546_run (by decide +kernel)

private def box36647_6_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram545_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451))).map Grid.toRows)
private def box36647_6_gram547_run0 : Option (Grid 11) := box36647_6_gram547_run0Rows.map Grid.ofRows
private theorem box36647_6_gram547_run0_eq : (box36647_6_gram545_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451)) = box36647_6_gram547_run0 := by decide +kernel

private def box36647_6_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram547_run0.bind (run row36647Orientation.signs 1 0xa264))).map Grid.toRows)
private def box36647_6_gram547_run8 : Option (Grid 11) := box36647_6_gram547_run8Rows.map Grid.ofRows
private theorem box36647_6_gram547_run8_eq : (box36647_6_gram547_run0.bind (run row36647Orientation.signs 1 0xa264)) = box36647_6_gram547_run8 := by decide +kernel

private theorem box36647_6_gram547_run : box36647_6_gram545_right.bind (run row36647Orientation.signs 9 0xa264a254a45242a1a27121a47154a4517451) = box36647_6_gram547_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa264a254a45242a1a27121a47154a4517451 box36647_6_gram547_run0_eq (box36647_6_gram547_run8_eq)

def box36647_6_gram547 : Tree 11 := .close 9 0xa264a254a45242a1a27121a47154a4517451
private theorem box36647_6_gram547_checked : box36647_6_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram545_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram547_run (by decide +kernel)

def box36647_6_gram545 : Tree 11 := .split 13 0x4276429692a191a4915471a2954195a69276a265915495627652 4 5 (171787356780042) box36647_6_gram546 box36647_6_gram547
private theorem box36647_6_gram545_checked : box36647_6_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram541_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram545_run box36647_6_gram545_left_eq box36647_6_gram545_right_eq box36647_6_gram546_checked box36647_6_gram547_checked

def box36647_6_gram541 : Tree 11 := .split 1 0xa964 5 6 (146347924167765) box36647_6_gram542 box36647_6_gram545
private theorem box36647_6_gram541_checked : box36647_6_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram540_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram541_run box36647_6_gram541_left_eq box36647_6_gram541_right_eq box36647_6_gram542_checked box36647_6_gram545_checked

private def box36647_6_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram540_right.bind (run row36647Orientation.signs 6 0x619491549541915495419564))).map Grid.toRows)
private def box36647_6_gram548_run0 : Option (Grid 11) := box36647_6_gram548_run0Rows.map Grid.ofRows
private theorem box36647_6_gram548_run0_eq : (box36647_6_gram540_right.bind (run row36647Orientation.signs 6 0x619491549541915495419564)) = box36647_6_gram548_run0 := by decide +kernel

private theorem box36647_6_gram548_run : box36647_6_gram540_right.bind (run row36647Orientation.signs 6 0x619491549541915495419564) = box36647_6_gram548_run0 :=
  box36647_6_gram548_run0_eq

private def box36647_6_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram548_run0 0 0 5 6 (146347924167765) false).map Grid.toRows)
private def box36647_6_gram548_left : Option (Grid 11) := box36647_6_gram548_leftRows.map Grid.ofRows
private theorem box36647_6_gram548_left_eq : splitChild? row36647Orientation.signs box36647_6_gram548_run0 0 0 5 6 (146347924167765) false = box36647_6_gram548_left := by decide +kernel

private def box36647_6_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram548_run0 0 0 5 6 (146347924167765) true).map Grid.toRows)
private def box36647_6_gram548_right : Option (Grid 11) := box36647_6_gram548_rightRows.map Grid.ofRows
private theorem box36647_6_gram548_right_eq : splitChild? row36647Orientation.signs box36647_6_gram548_run0 0 0 5 6 (146347924167765) true = box36647_6_gram548_right := by decide +kernel

private def box36647_6_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram548_left.bind (run row36647Orientation.signs 7 0x6452654254a1a46142a6a2656152))).map Grid.toRows)
private def box36647_6_gram549_run0 : Option (Grid 11) := box36647_6_gram549_run0Rows.map Grid.ofRows
private theorem box36647_6_gram549_run0_eq : (box36647_6_gram548_left.bind (run row36647Orientation.signs 7 0x6452654254a1a46142a6a2656152)) = box36647_6_gram549_run0 := by decide +kernel

private theorem box36647_6_gram549_run : box36647_6_gram548_left.bind (run row36647Orientation.signs 7 0x6452654254a1a46142a6a2656152) = box36647_6_gram549_run0 :=
  box36647_6_gram549_run0_eq

def box36647_6_gram549 : Tree 11 := .close 7 0x6452654254a1a46142a6a2656152
private theorem box36647_6_gram549_checked : box36647_6_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram548_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram549_run (by decide +kernel)

private def box36647_6_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram548_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a26442a6a2657652))).map Grid.toRows)
private def box36647_6_gram550_run0 : Option (Grid 11) := box36647_6_gram550_run0Rows.map Grid.ofRows
private theorem box36647_6_gram550_run0_eq : (box36647_6_gram548_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a26442a6a2657652)) = box36647_6_gram550_run0 := by decide +kernel

private def box36647_6_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram550_run0.bind (run row36647Orientation.signs 4 0x76527642654242a1))).map Grid.toRows)
private def box36647_6_gram550_run8 : Option (Grid 11) := box36647_6_gram550_run8Rows.map Grid.ofRows
private theorem box36647_6_gram550_run8_eq : (box36647_6_gram550_run0.bind (run row36647Orientation.signs 4 0x76527642654242a1)) = box36647_6_gram550_run8 := by decide +kernel

private theorem box36647_6_gram550_run : box36647_6_gram548_right.bind (run row36647Orientation.signs 12 0x76527642654242a14251427642a521a4a26442a6a2657652) = box36647_6_gram550_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x76527642654242a14251427642a521a4a26442a6a2657652 box36647_6_gram550_run0_eq (box36647_6_gram550_run8_eq)

def box36647_6_gram550 : Tree 11 := .close 12 0x76527642654242a14251427642a521a4a26442a6a2657652
private theorem box36647_6_gram550_checked : box36647_6_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram548_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram550_run (by decide +kernel)

def box36647_6_gram548 : Tree 11 := .split 6 0x619491549541915495419564 5 6 (146347924167765) box36647_6_gram549 box36647_6_gram550
private theorem box36647_6_gram548_checked : box36647_6_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram540_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram548_run box36647_6_gram548_left_eq box36647_6_gram548_right_eq box36647_6_gram549_checked box36647_6_gram550_checked

def box36647_6_gram540 : Tree 11 := .split 11 0x74514251215050414051504140515041a45140515041 4 6 (-44590193718658) box36647_6_gram541 box36647_6_gram548
private theorem box36647_6_gram540_checked : box36647_6_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram532_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram540_run box36647_6_gram540_left_eq box36647_6_gram540_right_eq box36647_6_gram541_checked box36647_6_gram548_checked

def box36647_6_gram532 : Tree 11 := .split 0 0x0 4 5 (146347924167765) box36647_6_gram533 box36647_6_gram540
private theorem box36647_6_gram532_checked : box36647_6_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram522_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram532_run box36647_6_gram532_left_eq box36647_6_gram532_right_eq box36647_6_gram533_checked box36647_6_gram540_checked

def box36647_6_gram522 : Tree 11 := .split 0 0x0 5 6 (95469058943211) box36647_6_gram523 box36647_6_gram532
theorem box36647_6_gram522_checked : box36647_6_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram376_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram522_run box36647_6_gram522_left_eq box36647_6_gram522_right_eq box36647_6_gram523_checked box36647_6_gram532_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
