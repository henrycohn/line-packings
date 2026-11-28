module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram339_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_5_gram385_run0 : Option (Grid 11) := box36647_5_gram385_run0Rows.map Grid.ofRows
private theorem box36647_5_gram385_run0_eq : (box36647_5_gram339_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_5_gram385_run0 := by decide +kernel

private theorem box36647_5_gram385_run : box36647_5_gram339_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_5_gram385_run0 :=
  box36647_5_gram385_run0_eq

private def box36647_5_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram385_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram385_left : Option (Grid 11) := box36647_5_gram385_leftRows.map Grid.ofRows
private theorem box36647_5_gram385_left_eq : splitChild? row36647Orientation.signs box36647_5_gram385_run0 0 0 5 6 (43582074770383) false = box36647_5_gram385_left := by decide +kernel

private def box36647_5_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram385_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram385_right : Option (Grid 11) := box36647_5_gram385_rightRows.map Grid.ofRows
private theorem box36647_5_gram385_right_eq : splitChild? row36647Orientation.signs box36647_5_gram385_run0 0 0 5 6 (43582074770383) true = box36647_5_gram385_right := by decide +kernel

private def box36647_5_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram385_left.bind (run row36647Orientation.signs 7 0x61949154615454616451654161a5))).map Grid.toRows)
private def box36647_5_gram386_run0 : Option (Grid 11) := box36647_5_gram386_run0Rows.map Grid.ofRows
private theorem box36647_5_gram386_run0_eq : (box36647_5_gram385_left.bind (run row36647Orientation.signs 7 0x61949154615454616451654161a5)) = box36647_5_gram386_run0 := by decide +kernel

private theorem box36647_5_gram386_run : box36647_5_gram385_left.bind (run row36647Orientation.signs 7 0x61949154615454616451654161a5) = box36647_5_gram386_run0 :=
  box36647_5_gram386_run0_eq

def box36647_5_gram386 : Tree 11 := .close 7 0x61949154615454616451654161a5
private theorem box36647_5_gram386_checked : box36647_5_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram385_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram386_run (by decide +kernel)

private def box36647_5_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram385_right.bind (run row36647Orientation.signs 2 0x21a6a265))).map Grid.toRows)
private def box36647_5_gram387_run0 : Option (Grid 11) := box36647_5_gram387_run0Rows.map Grid.ofRows
private theorem box36647_5_gram387_run0_eq : (box36647_5_gram385_right.bind (run row36647Orientation.signs 2 0x21a6a265)) = box36647_5_gram387_run0 := by decide +kernel

private theorem box36647_5_gram387_run : box36647_5_gram385_right.bind (run row36647Orientation.signs 2 0x21a6a265) = box36647_5_gram387_run0 :=
  box36647_5_gram387_run0_eq

private def box36647_5_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram387_run0 0 0 4 5 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram387_left : Option (Grid 11) := box36647_5_gram387_leftRows.map Grid.ofRows
private theorem box36647_5_gram387_left_eq : splitChild? row36647Orientation.signs box36647_5_gram387_run0 0 0 4 5 (120189499548353) false = box36647_5_gram387_left := by decide +kernel

private def box36647_5_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram387_run0 0 0 4 5 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram387_right : Option (Grid 11) := box36647_5_gram387_rightRows.map Grid.ofRows
private theorem box36647_5_gram387_right_eq : splitChild? row36647Orientation.signs box36647_5_gram387_run0 0 0 4 5 (120189499548353) true = box36647_5_gram387_right := by decide +kernel

private def box36647_5_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram387_left.bind (run row36647Orientation.signs 8 0x425121a6a2654265619491545462645261526542425142a621a6619491546152a451))).map Grid.toRows)
private def box36647_5_gram388_run0 : Option (Grid 11) := box36647_5_gram388_run0Rows.map Grid.ofRows
private theorem box36647_5_gram388_run0_eq : (box36647_5_gram387_left.bind (run row36647Orientation.signs 8 0x425121a6a2654265619491545462645261526542425142a621a6619491546152a451)) = box36647_5_gram388_run0 := by decide +kernel

private def box36647_5_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram388_run0.bind (run row36647Orientation.signs 8 0x425121a6a265426561949154546264526152))).map Grid.toRows)
private def box36647_5_gram388_run8 : Option (Grid 11) := box36647_5_gram388_run8Rows.map Grid.ofRows
private theorem box36647_5_gram388_run8_eq : (box36647_5_gram388_run0.bind (run row36647Orientation.signs 8 0x425121a6a265426561949154546264526152)) = box36647_5_gram388_run8 := by decide +kernel

private def box36647_5_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram388_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram388_run16 : Option (Grid 11) := box36647_5_gram388_run16Rows.map Grid.ofRows
private theorem box36647_5_gram388_run16_eq : (box36647_5_gram388_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram388_run16 := by decide +kernel

private theorem box36647_5_gram388_run : box36647_5_gram387_left.bind (run row36647Orientation.signs 17 0x425121a6a2654265619491545462645261526542425142a621a6619491546152a451) = box36647_5_gram388_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x425121a6a2654265619491545462645261526542425142a621a6619491546152a451 box36647_5_gram388_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x425121a6a265426561949154546264526152 box36647_5_gram388_run8_eq (box36647_5_gram388_run16_eq))

def box36647_5_gram388 : Tree 11 := .close 17 0x425121a6a2654265619491545462645261526542425142a621a6619491546152a451
private theorem box36647_5_gram388_checked : box36647_5_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram387_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram388_run (by decide +kernel)

private def box36647_5_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram387_right.bind (run row36647Orientation.signs 8 0x6542425121546452425142a621a6619491546152a451))).map Grid.toRows)
private def box36647_5_gram389_run0 : Option (Grid 11) := box36647_5_gram389_run0Rows.map Grid.ofRows
private theorem box36647_5_gram389_run0_eq : (box36647_5_gram387_right.bind (run row36647Orientation.signs 8 0x6542425121546452425142a621a6619491546152a451)) = box36647_5_gram389_run0 := by decide +kernel

private def box36647_5_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram389_run0.bind (run row36647Orientation.signs 3 0x654242512154))).map Grid.toRows)
private def box36647_5_gram389_run8 : Option (Grid 11) := box36647_5_gram389_run8Rows.map Grid.ofRows
private theorem box36647_5_gram389_run8_eq : (box36647_5_gram389_run0.bind (run row36647Orientation.signs 3 0x654242512154)) = box36647_5_gram389_run8 := by decide +kernel

private theorem box36647_5_gram389_run : box36647_5_gram387_right.bind (run row36647Orientation.signs 11 0x6542425121546452425142a621a6619491546152a451) = box36647_5_gram389_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6542425121546452425142a621a6619491546152a451 box36647_5_gram389_run0_eq (box36647_5_gram389_run8_eq)

def box36647_5_gram389 : Tree 11 := .close 11 0x6542425121546452425142a621a6619491546152a451
private theorem box36647_5_gram389_checked : box36647_5_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram387_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram389_run (by decide +kernel)

def box36647_5_gram387 : Tree 11 := .split 2 0x21a6a265 4 5 (120189499548353) box36647_5_gram388 box36647_5_gram389
private theorem box36647_5_gram387_checked : box36647_5_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram385_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram387_run box36647_5_gram387_left_eq box36647_5_gram387_right_eq box36647_5_gram388_checked box36647_5_gram389_checked

def box36647_5_gram385 : Tree 11 := .split 1 0x6194 5 6 (43582074770383) box36647_5_gram386 box36647_5_gram387
theorem box36647_5_gram385_checked : box36647_5_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram339_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram385_run box36647_5_gram385_left_eq box36647_5_gram385_right_eq box36647_5_gram386_checked box36647_5_gram387_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
