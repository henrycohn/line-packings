module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram119_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_11_gram219_run0 : Option (Grid 11) := box36647_11_gram219_run0Rows.map Grid.ofRows
private theorem box36647_11_gram219_run0_eq : (box36647_11_gram119_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_11_gram219_run0 := by decide +kernel

private theorem box36647_11_gram219_run : box36647_11_gram119_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_11_gram219_run0 :=
  box36647_11_gram219_run0_eq

private def box36647_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram219_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
private def box36647_11_gram219_left : Option (Grid 11) := box36647_11_gram219_leftRows.map Grid.ofRows
private theorem box36647_11_gram219_left_eq : splitChild? row36647Orientation.signs box36647_11_gram219_run0 0 0 5 6 (49660330265026) false = box36647_11_gram219_left := by decide +kernel

private def box36647_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram219_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
private def box36647_11_gram219_right : Option (Grid 11) := box36647_11_gram219_rightRows.map Grid.ofRows
private theorem box36647_11_gram219_right_eq : splitChild? row36647Orientation.signs box36647_11_gram219_run0 0 0 5 6 (49660330265026) true = box36647_11_gram219_right := by decide +kernel

private def box36647_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram219_left.bind (run row36647Orientation.signs 8 0x65416154546164516194915465a261a5a2659564))).map Grid.toRows)
private def box36647_11_gram220_run0 : Option (Grid 11) := box36647_11_gram220_run0Rows.map Grid.ofRows
private theorem box36647_11_gram220_run0_eq : (box36647_11_gram219_left.bind (run row36647Orientation.signs 8 0x65416154546164516194915465a261a5a2659564)) = box36647_11_gram220_run0 := by decide +kernel

private def box36647_11_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram220_run0.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_11_gram220_run8 : Option (Grid 11) := box36647_11_gram220_run8Rows.map Grid.ofRows
private theorem box36647_11_gram220_run8_eq : (box36647_11_gram220_run0.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_11_gram220_run8 := by decide +kernel

private theorem box36647_11_gram220_run : box36647_11_gram219_left.bind (run row36647Orientation.signs 10 0x65416154546164516194915465a261a5a2659564) = box36647_11_gram220_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65416154546164516194915465a261a5a2659564 box36647_11_gram220_run0_eq (box36647_11_gram220_run8_eq)

def box36647_11_gram220 : Tree 11 := .close 10 0x65416154546164516194915465a261a5a2659564
private theorem box36647_11_gram220_checked : box36647_11_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram219_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram220_run (by decide +kernel)

private theorem box36647_11_gram221_run : box36647_11_gram219_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram219_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram219_right

private def box36647_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram219_right 0 0 4 5 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram221_left : Option (Grid 11) := box36647_11_gram221_leftRows.map Grid.ofRows
private theorem box36647_11_gram221_left_eq : splitChild? row36647Orientation.signs box36647_11_gram219_right 0 0 4 5 (74612961007904) false = box36647_11_gram221_left := by decide +kernel

private def box36647_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram219_right 0 0 4 5 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram221_right : Option (Grid 11) := box36647_11_gram221_rightRows.map Grid.ofRows
private theorem box36647_11_gram221_right_eq : splitChild? row36647Orientation.signs box36647_11_gram219_right 0 0 4 5 (74612961007904) true = box36647_11_gram221_right := by decide +kernel

private def box36647_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram221_left.bind (run row36647Orientation.signs 8 0x5462425121a6a265426561526542425121a661949154))).map Grid.toRows)
private def box36647_11_gram222_run0 : Option (Grid 11) := box36647_11_gram222_run0Rows.map Grid.ofRows
private theorem box36647_11_gram222_run0_eq : (box36647_11_gram221_left.bind (run row36647Orientation.signs 8 0x5462425121a6a265426561526542425121a661949154)) = box36647_11_gram222_run0 := by decide +kernel

private def box36647_11_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram222_run0.bind (run row36647Orientation.signs 3 0x5462425121a6))).map Grid.toRows)
private def box36647_11_gram222_run8 : Option (Grid 11) := box36647_11_gram222_run8Rows.map Grid.ofRows
private theorem box36647_11_gram222_run8_eq : (box36647_11_gram222_run0.bind (run row36647Orientation.signs 3 0x5462425121a6)) = box36647_11_gram222_run8 := by decide +kernel

private theorem box36647_11_gram222_run : box36647_11_gram221_left.bind (run row36647Orientation.signs 11 0x5462425121a6a265426561526542425121a661949154) = box36647_11_gram222_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x5462425121a6a265426561526542425121a661949154 box36647_11_gram222_run0_eq (box36647_11_gram222_run8_eq)

def box36647_11_gram222 : Tree 11 := .close 11 0x5462425121a6a265426561526542425121a661949154
private theorem box36647_11_gram222_checked : box36647_11_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram221_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram222_run (by decide +kernel)

private def box36647_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram221_right.bind (run row36647Orientation.signs 8 0x546264526542425142a621a6a465a26564526542425121a6615221a66194915442a69564a451))).map Grid.toRows)
private def box36647_11_gram223_run0 : Option (Grid 11) := box36647_11_gram223_run0Rows.map Grid.ofRows
private theorem box36647_11_gram223_run0_eq : (box36647_11_gram221_right.bind (run row36647Orientation.signs 8 0x546264526542425142a621a6a465a26564526542425121a6615221a66194915442a69564a451)) = box36647_11_gram223_run0 := by decide +kernel

private def box36647_11_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram223_run0.bind (run row36647Orientation.signs 8 0x546264526542425142a621a6a465a265645265424251))).map Grid.toRows)
private def box36647_11_gram223_run8 : Option (Grid 11) := box36647_11_gram223_run8Rows.map Grid.ofRows
private theorem box36647_11_gram223_run8_eq : (box36647_11_gram223_run0.bind (run row36647Orientation.signs 8 0x546264526542425142a621a6a465a265645265424251)) = box36647_11_gram223_run8 := by decide +kernel

private def box36647_11_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram223_run8.bind (run row36647Orientation.signs 3 0x546264526542))).map Grid.toRows)
private def box36647_11_gram223_run16 : Option (Grid 11) := box36647_11_gram223_run16Rows.map Grid.ofRows
private theorem box36647_11_gram223_run16_eq : (box36647_11_gram223_run8.bind (run row36647Orientation.signs 3 0x546264526542)) = box36647_11_gram223_run16 := by decide +kernel

private theorem box36647_11_gram223_run : box36647_11_gram221_right.bind (run row36647Orientation.signs 19 0x546264526542425142a621a6a465a26564526542425121a6615221a66194915442a69564a451) = box36647_11_gram223_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x546264526542425142a621a6a465a26564526542425121a6615221a66194915442a69564a451 box36647_11_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x546264526542425142a621a6a465a265645265424251 box36647_11_gram223_run8_eq (box36647_11_gram223_run16_eq))

def box36647_11_gram223 : Tree 11 := .close 19 0x546264526542425142a621a6a465a26564526542425121a6615221a66194915442a69564a451
private theorem box36647_11_gram223_checked : box36647_11_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram223_run (by decide +kernel)

def box36647_11_gram221 : Tree 11 := .split 0 0x0 4 5 (74612961007904) box36647_11_gram222 box36647_11_gram223
private theorem box36647_11_gram221_checked : box36647_11_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram219_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram221_run box36647_11_gram221_left_eq box36647_11_gram221_right_eq box36647_11_gram222_checked box36647_11_gram223_checked

def box36647_11_gram219 : Tree 11 := .split 2 0x42a69564 5 6 (49660330265026) box36647_11_gram220 box36647_11_gram221
theorem box36647_11_gram219_checked : box36647_11_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram219_run box36647_11_gram219_left_eq box36647_11_gram219_right_eq box36647_11_gram220_checked box36647_11_gram221_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
