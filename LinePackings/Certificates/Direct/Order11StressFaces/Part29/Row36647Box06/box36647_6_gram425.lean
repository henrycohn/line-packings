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
private def box36647_6_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram379_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_6_gram425_run0 : Option (Grid 11) := box36647_6_gram425_run0Rows.map Grid.ofRows
private theorem box36647_6_gram425_run0_eq : (box36647_6_gram379_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_6_gram425_run0 := by decide +kernel

private theorem box36647_6_gram425_run : box36647_6_gram379_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_6_gram425_run0 :=
  box36647_6_gram425_run0_eq

private def box36647_6_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram425_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram425_left : Option (Grid 11) := box36647_6_gram425_leftRows.map Grid.ofRows
private theorem box36647_6_gram425_left_eq : splitChild? row36647Orientation.signs box36647_6_gram425_run0 0 0 5 6 (44590193718657) false = box36647_6_gram425_left := by decide +kernel

private def box36647_6_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram425_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram425_right : Option (Grid 11) := box36647_6_gram425_rightRows.map Grid.ofRows
private theorem box36647_6_gram425_right_eq : splitChild? row36647Orientation.signs box36647_6_gram425_run0 0 0 5 6 (44590193718657) true = box36647_6_gram425_right := by decide +kernel

private def box36647_6_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram425_left.bind (run row36647Orientation.signs 8 0x654161949164915454616451654161a5))).map Grid.toRows)
private def box36647_6_gram426_run0 : Option (Grid 11) := box36647_6_gram426_run0Rows.map Grid.ofRows
private theorem box36647_6_gram426_run0_eq : (box36647_6_gram425_left.bind (run row36647Orientation.signs 8 0x654161949164915454616451654161a5)) = box36647_6_gram426_run0 := by decide +kernel

private theorem box36647_6_gram426_run : box36647_6_gram425_left.bind (run row36647Orientation.signs 8 0x654161949164915454616451654161a5) = box36647_6_gram426_run0 :=
  box36647_6_gram426_run0_eq

def box36647_6_gram426 : Tree 11 := .close 8 0x654161949164915454616451654161a5
private theorem box36647_6_gram426_checked : box36647_6_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram425_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram426_run (by decide +kernel)

private def box36647_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram425_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram427_run0 : Option (Grid 11) := box36647_6_gram427_run0Rows.map Grid.ofRows
private theorem box36647_6_gram427_run0_eq : (box36647_6_gram425_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram427_run0 := by decide +kernel

private theorem box36647_6_gram427_run : box36647_6_gram425_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram427_run0 :=
  box36647_6_gram427_run0_eq

private def box36647_6_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram427_run0 0 0 4 5 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram427_left : Option (Grid 11) := box36647_6_gram427_leftRows.map Grid.ofRows
private theorem box36647_6_gram427_left_eq : splitChild? row36647Orientation.signs box36647_6_gram427_run0 0 0 4 5 (120908491555488) false = box36647_6_gram427_left := by decide +kernel

private def box36647_6_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram427_run0 0 0 4 5 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram427_right : Option (Grid 11) := box36647_6_gram427_rightRows.map Grid.ofRows
private theorem box36647_6_gram427_right_eq : splitChild? row36647Orientation.signs box36647_6_gram427_run0 0 0 4 5 (120908491555488) true = box36647_6_gram427_right := by decide +kernel

private def box36647_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram427_left.bind (run row36647Orientation.signs 8 0x425121a6a2654265619491545462645261526542425121a6615242a621a661949154))).map Grid.toRows)
private def box36647_6_gram428_run0 : Option (Grid 11) := box36647_6_gram428_run0Rows.map Grid.ofRows
private theorem box36647_6_gram428_run0_eq : (box36647_6_gram427_left.bind (run row36647Orientation.signs 8 0x425121a6a2654265619491545462645261526542425121a6615242a621a661949154)) = box36647_6_gram428_run0 := by decide +kernel

private def box36647_6_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram428_run0.bind (run row36647Orientation.signs 8 0x425121a6a265426561949154546264526152))).map Grid.toRows)
private def box36647_6_gram428_run8 : Option (Grid 11) := box36647_6_gram428_run8Rows.map Grid.ofRows
private theorem box36647_6_gram428_run8_eq : (box36647_6_gram428_run0.bind (run row36647Orientation.signs 8 0x425121a6a265426561949154546264526152)) = box36647_6_gram428_run8 := by decide +kernel

private def box36647_6_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram428_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_6_gram428_run16 : Option (Grid 11) := box36647_6_gram428_run16Rows.map Grid.ofRows
private theorem box36647_6_gram428_run16_eq : (box36647_6_gram428_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_6_gram428_run16 := by decide +kernel

private theorem box36647_6_gram428_run : box36647_6_gram427_left.bind (run row36647Orientation.signs 17 0x425121a6a2654265619491545462645261526542425121a6615242a621a661949154) = box36647_6_gram428_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x425121a6a2654265619491545462645261526542425121a6615242a621a661949154 box36647_6_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x425121a6a265426561949154546264526152 box36647_6_gram428_run8_eq (box36647_6_gram428_run16_eq))

def box36647_6_gram428 : Tree 11 := .close 17 0x425121a6a2654265619491545462645261526542425121a6615242a621a661949154
private theorem box36647_6_gram428_checked : box36647_6_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram427_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram428_run (by decide +kernel)

private def box36647_6_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram427_right.bind (run row36647Orientation.signs 8 0x546264526542425142a621a664526152425142a621a661949154a451))).map Grid.toRows)
private def box36647_6_gram429_run0 : Option (Grid 11) := box36647_6_gram429_run0Rows.map Grid.ofRows
private theorem box36647_6_gram429_run0_eq : (box36647_6_gram427_right.bind (run row36647Orientation.signs 8 0x546264526542425142a621a664526152425142a621a661949154a451)) = box36647_6_gram429_run0 := by decide +kernel

private def box36647_6_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram429_run0.bind (run row36647Orientation.signs 6 0x546264526542425142a621a6))).map Grid.toRows)
private def box36647_6_gram429_run8 : Option (Grid 11) := box36647_6_gram429_run8Rows.map Grid.ofRows
private theorem box36647_6_gram429_run8_eq : (box36647_6_gram429_run0.bind (run row36647Orientation.signs 6 0x546264526542425142a621a6)) = box36647_6_gram429_run8 := by decide +kernel

private theorem box36647_6_gram429_run : box36647_6_gram427_right.bind (run row36647Orientation.signs 14 0x546264526542425142a621a664526152425142a621a661949154a451) = box36647_6_gram429_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x546264526542425142a621a664526152425142a621a661949154a451 box36647_6_gram429_run0_eq (box36647_6_gram429_run8_eq)

def box36647_6_gram429 : Tree 11 := .close 14 0x546264526542425142a621a664526152425142a621a661949154a451
private theorem box36647_6_gram429_checked : box36647_6_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram427_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram429_run (by decide +kernel)

def box36647_6_gram427 : Tree 11 := .split 1 0xa265 4 5 (120908491555488) box36647_6_gram428 box36647_6_gram429
private theorem box36647_6_gram427_checked : box36647_6_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram425_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram427_run box36647_6_gram427_left_eq box36647_6_gram427_right_eq box36647_6_gram428_checked box36647_6_gram429_checked

def box36647_6_gram425 : Tree 11 := .split 1 0x6194 5 6 (44590193718657) box36647_6_gram426 box36647_6_gram427
theorem box36647_6_gram425_checked : box36647_6_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram379_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram425_run box36647_6_gram425_left_eq box36647_6_gram425_right_eq box36647_6_gram426_checked box36647_6_gram427_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
