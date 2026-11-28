module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram151_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_13_gram281_run0 : Option (Grid 11) := box36647_13_gram281_run0Rows.map Grid.ofRows
private theorem box36647_13_gram281_run0_eq : (box36647_13_gram151_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_13_gram281_run0 := by decide +kernel

private theorem box36647_13_gram281_run : box36647_13_gram151_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_13_gram281_run0 :=
  box36647_13_gram281_run0_eq

private def box36647_13_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram281_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
private def box36647_13_gram281_left : Option (Grid 11) := box36647_13_gram281_leftRows.map Grid.ofRows
private theorem box36647_13_gram281_left_eq : splitChild? row36647Orientation.signs box36647_13_gram281_run0 0 0 5 6 (51702171059239) false = box36647_13_gram281_left := by decide +kernel

private def box36647_13_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram281_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
private def box36647_13_gram281_right : Option (Grid 11) := box36647_13_gram281_rightRows.map Grid.ofRows
private theorem box36647_13_gram281_right_eq : splitChild? row36647Orientation.signs box36647_13_gram281_run0 0 0 5 6 (51702171059239) true = box36647_13_gram281_right := by decide +kernel

private def box36647_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram281_left.bind (run row36647Orientation.signs 8 0x654161949154546164516194915465a261a5a2659564))).map Grid.toRows)
private def box36647_13_gram282_run0 : Option (Grid 11) := box36647_13_gram282_run0Rows.map Grid.ofRows
private theorem box36647_13_gram282_run0_eq : (box36647_13_gram281_left.bind (run row36647Orientation.signs 8 0x654161949154546164516194915465a261a5a2659564)) = box36647_13_gram282_run0 := by decide +kernel

private def box36647_13_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram282_run0.bind (run row36647Orientation.signs 3 0x654161949154))).map Grid.toRows)
private def box36647_13_gram282_run8 : Option (Grid 11) := box36647_13_gram282_run8Rows.map Grid.ofRows
private theorem box36647_13_gram282_run8_eq : (box36647_13_gram282_run0.bind (run row36647Orientation.signs 3 0x654161949154)) = box36647_13_gram282_run8 := by decide +kernel

private theorem box36647_13_gram282_run : box36647_13_gram281_left.bind (run row36647Orientation.signs 11 0x654161949154546164516194915465a261a5a2659564) = box36647_13_gram282_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x654161949154546164516194915465a261a5a2659564 box36647_13_gram282_run0_eq (box36647_13_gram282_run8_eq)

def box36647_13_gram282 : Tree 11 := .close 11 0x654161949154546164516194915465a261a5a2659564
private theorem box36647_13_gram282_checked : box36647_13_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram281_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram282_run (by decide +kernel)

private def box36647_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram281_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram283_run0 : Option (Grid 11) := box36647_13_gram283_run0Rows.map Grid.ofRows
private theorem box36647_13_gram283_run0_eq : (box36647_13_gram281_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram283_run0 := by decide +kernel

private theorem box36647_13_gram283_run : box36647_13_gram281_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram283_run0 :=
  box36647_13_gram283_run0_eq

private def box36647_13_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram283_run0 0 0 4 5 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram283_left : Option (Grid 11) := box36647_13_gram283_leftRows.map Grid.ofRows
private theorem box36647_13_gram283_left_eq : splitChild? row36647Orientation.signs box36647_13_gram283_run0 0 0 4 5 (76457783358413) false = box36647_13_gram283_left := by decide +kernel

private def box36647_13_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram283_run0 0 0 4 5 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram283_right : Option (Grid 11) := box36647_13_gram283_rightRows.map Grid.ofRows
private theorem box36647_13_gram283_right_eq : splitChild? row36647Orientation.signs box36647_13_gram283_run0 0 0 4 5 (76457783358413) true = box36647_13_gram283_right := by decide +kernel

private def box36647_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram283_left.bind (run row36647Orientation.signs 8 0x64526542425121a6a265426561949154546264526542425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_13_gram284_run0 : Option (Grid 11) := box36647_13_gram284_run0Rows.map Grid.ofRows
private theorem box36647_13_gram284_run0_eq : (box36647_13_gram283_left.bind (run row36647Orientation.signs 8 0x64526542425121a6a265426561949154546264526542425121a661949154615221a6619495649154)) = box36647_13_gram284_run0 := by decide +kernel

private def box36647_13_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram284_run0.bind (run row36647Orientation.signs 8 0x64526542425121a6a2654265619491545462645265424251))).map Grid.toRows)
private def box36647_13_gram284_run8 : Option (Grid 11) := box36647_13_gram284_run8Rows.map Grid.ofRows
private theorem box36647_13_gram284_run8_eq : (box36647_13_gram284_run0.bind (run row36647Orientation.signs 8 0x64526542425121a6a2654265619491545462645265424251)) = box36647_13_gram284_run8 := by decide +kernel

private def box36647_13_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram284_run8.bind (run row36647Orientation.signs 4 0x64526542425121a6))).map Grid.toRows)
private def box36647_13_gram284_run16 : Option (Grid 11) := box36647_13_gram284_run16Rows.map Grid.ofRows
private theorem box36647_13_gram284_run16_eq : (box36647_13_gram284_run8.bind (run row36647Orientation.signs 4 0x64526542425121a6)) = box36647_13_gram284_run16 := by decide +kernel

private theorem box36647_13_gram284_run : box36647_13_gram283_left.bind (run row36647Orientation.signs 20 0x64526542425121a6a265426561949154546264526542425121a661949154615221a6619495649154) = box36647_13_gram284_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x64526542425121a6a265426561949154546264526542425121a661949154615221a6619495649154 box36647_13_gram284_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x64526542425121a6a2654265619491545462645265424251 box36647_13_gram284_run8_eq (box36647_13_gram284_run16_eq))

def box36647_13_gram284 : Tree 11 := .close 20 0x64526542425121a6a265426561949154546264526542425121a661949154615221a6619495649154
private theorem box36647_13_gram284_checked : box36647_13_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram283_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram284_run (by decide +kernel)

private def box36647_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram283_right.bind (run row36647Orientation.signs 8 0x6152425121a66194915442a69564a451))).map Grid.toRows)
private def box36647_13_gram285_run0 : Option (Grid 11) := box36647_13_gram285_run0Rows.map Grid.ofRows
private theorem box36647_13_gram285_run0_eq : (box36647_13_gram283_right.bind (run row36647Orientation.signs 8 0x6152425121a66194915442a69564a451)) = box36647_13_gram285_run0 := by decide +kernel

private theorem box36647_13_gram285_run : box36647_13_gram283_right.bind (run row36647Orientation.signs 8 0x6152425121a66194915442a69564a451) = box36647_13_gram285_run0 :=
  box36647_13_gram285_run0_eq

private def box36647_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram285_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram285_left : Option (Grid 11) := box36647_13_gram285_leftRows.map Grid.ofRows
private theorem box36647_13_gram285_left_eq : splitChild? row36647Orientation.signs box36647_13_gram285_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram285_left := by decide +kernel

private def box36647_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram285_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram285_right : Option (Grid 11) := box36647_13_gram285_rightRows.map Grid.ofRows
private theorem box36647_13_gram285_right_eq : splitChild? row36647Orientation.signs box36647_13_gram285_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram285_right := by decide +kernel

private def box36647_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram285_left.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194))).map Grid.toRows)
private def box36647_13_gram286_run0 : Option (Grid 11) := box36647_13_gram286_run0Rows.map Grid.ofRows
private theorem box36647_13_gram286_run0_eq : (box36647_13_gram285_left.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194)) = box36647_13_gram286_run0 := by decide +kernel

private theorem box36647_13_gram286_run : box36647_13_gram285_left.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194) = box36647_13_gram286_run0 :=
  box36647_13_gram286_run0_eq

def box36647_13_gram286 : Tree 11 := .close 8 0x6154546261526542425142a621a66194
private theorem box36647_13_gram286_checked : box36647_13_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram285_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram286_run (by decide +kernel)

private def box36647_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram285_right.bind (run row36647Orientation.signs 5 0x425121a6426561946542))).map Grid.toRows)
private def box36647_13_gram287_run0 : Option (Grid 11) := box36647_13_gram287_run0Rows.map Grid.ofRows
private theorem box36647_13_gram287_run0_eq : (box36647_13_gram285_right.bind (run row36647Orientation.signs 5 0x425121a6426561946542)) = box36647_13_gram287_run0 := by decide +kernel

private theorem box36647_13_gram287_run : box36647_13_gram285_right.bind (run row36647Orientation.signs 5 0x425121a6426561946542) = box36647_13_gram287_run0 :=
  box36647_13_gram287_run0_eq

def box36647_13_gram287 : Tree 11 := .close 5 0x425121a6426561946542
private theorem box36647_13_gram287_checked : box36647_13_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram285_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram287_run (by decide +kernel)

def box36647_13_gram285 : Tree 11 := .split 8 0x6152425121a66194915442a69564a451 4 6 (-125969007956764) box36647_13_gram286 box36647_13_gram287
private theorem box36647_13_gram285_checked : box36647_13_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram285_run box36647_13_gram285_left_eq box36647_13_gram285_right_eq box36647_13_gram286_checked box36647_13_gram287_checked

def box36647_13_gram283 : Tree 11 := .split 1 0xa265 4 5 (76457783358413) box36647_13_gram284 box36647_13_gram285
private theorem box36647_13_gram283_checked : box36647_13_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram281_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram283_run box36647_13_gram283_left_eq box36647_13_gram283_right_eq box36647_13_gram284_checked box36647_13_gram285_checked

def box36647_13_gram281 : Tree 11 := .split 2 0x42a69564 5 6 (51702171059239) box36647_13_gram282 box36647_13_gram283
theorem box36647_13_gram281_checked : box36647_13_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram281_run box36647_13_gram281_left_eq box36647_13_gram281_right_eq box36647_13_gram282_checked box36647_13_gram283_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
