module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram75_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_8_gram137_run0 : Option (Grid 11) := box36647_8_gram137_run0Rows.map Grid.ofRows
private theorem box36647_8_gram137_run0_eq : (box36647_8_gram75_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_8_gram137_run0 := by decide +kernel

private theorem box36647_8_gram137_run : box36647_8_gram75_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_8_gram137_run0 :=
  box36647_8_gram137_run0_eq

private def box36647_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram137_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram137_left : Option (Grid 11) := box36647_8_gram137_leftRows.map Grid.ofRows
private theorem box36647_8_gram137_left_eq : splitChild? row36647Orientation.signs box36647_8_gram137_run0 0 0 5 6 (46612339976207) false = box36647_8_gram137_left := by decide +kernel

private def box36647_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram137_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram137_right : Option (Grid 11) := box36647_8_gram137_rightRows.map Grid.ofRows
private theorem box36647_8_gram137_right_eq : splitChild? row36647Orientation.signs box36647_8_gram137_run0 0 0 5 6 (46612339976207) true = box36647_8_gram137_right := by decide +kernel

private def box36647_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram137_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564))).map Grid.toRows)
private def box36647_8_gram138_run0 : Option (Grid 11) := box36647_8_gram138_run0Rows.map Grid.ofRows
private theorem box36647_8_gram138_run0_eq : (box36647_8_gram137_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564)) = box36647_8_gram138_run0 := by decide +kernel

private theorem box36647_8_gram138_run : box36647_8_gram137_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564) = box36647_8_gram138_run0 :=
  box36647_8_gram138_run0_eq

def box36647_8_gram138 : Tree 11 := .close 7 0x65416194915465a261a5a2659564
private theorem box36647_8_gram138_checked : box36647_8_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram137_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram138_run (by decide +kernel)

private theorem box36647_8_gram139_run : box36647_8_gram137_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram137_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram137_right

private def box36647_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram137_right 0 0 4 5 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram139_left : Option (Grid 11) := box36647_8_gram139_leftRows.map Grid.ofRows
private theorem box36647_8_gram139_left_eq : splitChild? row36647Orientation.signs box36647_8_gram137_right 0 0 4 5 (71858036567557) false = box36647_8_gram139_left := by decide +kernel

private def box36647_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram137_right 0 0 4 5 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram139_right : Option (Grid 11) := box36647_8_gram139_rightRows.map Grid.ofRows
private theorem box36647_8_gram139_right_eq : splitChild? row36647Orientation.signs box36647_8_gram137_right 0 0 4 5 (71858036567557) true = box36647_8_gram139_right := by decide +kernel

private def box36647_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram139_left.bind (run row36647Orientation.signs 6 0x5462425121a6426561949154))).map Grid.toRows)
private def box36647_8_gram140_run0 : Option (Grid 11) := box36647_8_gram140_run0Rows.map Grid.ofRows
private theorem box36647_8_gram140_run0_eq : (box36647_8_gram139_left.bind (run row36647Orientation.signs 6 0x5462425121a6426561949154)) = box36647_8_gram140_run0 := by decide +kernel

private theorem box36647_8_gram140_run : box36647_8_gram139_left.bind (run row36647Orientation.signs 6 0x5462425121a6426561949154) = box36647_8_gram140_run0 :=
  box36647_8_gram140_run0_eq

def box36647_8_gram140 : Tree 11 := .close 6 0x5462425121a6426561949154
private theorem box36647_8_gram140_checked : box36647_8_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram140_run (by decide +kernel)

private def box36647_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram139_right.bind (run row36647Orientation.signs 8 0x546264526542425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_8_gram141_run0 : Option (Grid 11) := box36647_8_gram141_run0Rows.map Grid.ofRows
private theorem box36647_8_gram141_run0_eq : (box36647_8_gram139_right.bind (run row36647Orientation.signs 8 0x546264526542425121a661949154615221a6619495649154)) = box36647_8_gram141_run0 := by decide +kernel

private def box36647_8_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram141_run0.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_8_gram141_run8 : Option (Grid 11) := box36647_8_gram141_run8Rows.map Grid.ofRows
private theorem box36647_8_gram141_run8_eq : (box36647_8_gram141_run0.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_8_gram141_run8 := by decide +kernel

private theorem box36647_8_gram141_run : box36647_8_gram139_right.bind (run row36647Orientation.signs 12 0x546264526542425121a661949154615221a6619495649154) = box36647_8_gram141_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x546264526542425121a661949154615221a6619495649154 box36647_8_gram141_run0_eq (box36647_8_gram141_run8_eq)

def box36647_8_gram141 : Tree 11 := .close 12 0x546264526542425121a661949154615221a6619495649154
private theorem box36647_8_gram141_checked : box36647_8_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram141_run (by decide +kernel)

def box36647_8_gram139 : Tree 11 := .split 0 0x0 4 5 (71858036567557) box36647_8_gram140 box36647_8_gram141
private theorem box36647_8_gram139_checked : box36647_8_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram137_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram139_run box36647_8_gram139_left_eq box36647_8_gram139_right_eq box36647_8_gram140_checked box36647_8_gram141_checked

def box36647_8_gram137 : Tree 11 := .split 2 0x42a69564 5 6 (46612339976207) box36647_8_gram138 box36647_8_gram139
theorem box36647_8_gram137_checked : box36647_8_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram137_run box36647_8_gram137_left_eq box36647_8_gram137_right_eq box36647_8_gram138_checked box36647_8_gram139_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
