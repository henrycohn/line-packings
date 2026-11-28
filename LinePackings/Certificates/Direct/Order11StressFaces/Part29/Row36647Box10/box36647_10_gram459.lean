module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram421_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_10_gram459_run0 : Option (Grid 11) := box36647_10_gram459_run0Rows.map Grid.ofRows
private theorem box36647_10_gram459_run0_eq : (box36647_10_gram421_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_10_gram459_run0 := by decide +kernel

private theorem box36647_10_gram459_run : box36647_10_gram421_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_10_gram459_run0 :=
  box36647_10_gram459_run0_eq

private def box36647_10_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram459_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram459_left : Option (Grid 11) := box36647_10_gram459_leftRows.map Grid.ofRows
private theorem box36647_10_gram459_left_eq : splitChild? row36647Orientation.signs box36647_10_gram459_run0 0 0 5 6 (123794306852360) false = box36647_10_gram459_left := by decide +kernel

private def box36647_10_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram459_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram459_right : Option (Grid 11) := box36647_10_gram459_rightRows.map Grid.ofRows
private theorem box36647_10_gram459_right_eq : splitChild? row36647Orientation.signs box36647_10_gram459_run0 0 0 5 6 (123794306852360) true = box36647_10_gram459_right := by decide +kernel

private def box36647_10_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram459_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_10_gram460_run0 : Option (Grid 11) := box36647_10_gram460_run0Rows.map Grid.ofRows
private theorem box36647_10_gram460_run0_eq : (box36647_10_gram459_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_10_gram460_run0 := by decide +kernel

private def box36647_10_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram460_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_10_gram460_run8 : Option (Grid 11) := box36647_10_gram460_run8Rows.map Grid.ofRows
private theorem box36647_10_gram460_run8_eq : (box36647_10_gram460_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_10_gram460_run8 := by decide +kernel

private theorem box36647_10_gram460_run : box36647_10_gram459_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_10_gram460_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_10_gram460_run0_eq (box36647_10_gram460_run8_eq)

def box36647_10_gram460 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_10_gram460_checked : box36647_10_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram459_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram460_run (by decide +kernel)

private def box36647_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram459_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564))).map Grid.toRows)
private def box36647_10_gram461_run0 : Option (Grid 11) := box36647_10_gram461_run0Rows.map Grid.ofRows
private theorem box36647_10_gram461_run0_eq : (box36647_10_gram459_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564)) = box36647_10_gram461_run0 := by decide +kernel

private theorem box36647_10_gram461_run : box36647_10_gram459_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564) = box36647_10_gram461_run0 :=
  box36647_10_gram461_run0_eq

private def box36647_10_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram461_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram461_left : Option (Grid 11) := box36647_10_gram461_leftRows.map Grid.ofRows
private theorem box36647_10_gram461_left_eq : splitChild? row36647Orientation.signs box36647_10_gram461_run0 0 0 4 5 (61167687849076) false = box36647_10_gram461_left := by decide +kernel

private def box36647_10_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram461_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram461_right : Option (Grid 11) := box36647_10_gram461_rightRows.map Grid.ofRows
private theorem box36647_10_gram461_right_eq : splitChild? row36647Orientation.signs box36647_10_gram461_run0 0 0 4 5 (61167687849076) true = box36647_10_gram461_right := by decide +kernel

private def box36647_10_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram461_left.bind (run row36647Orientation.signs 8 0x6541615464526152654242a6a465a492a9614251216561949154615221a6619495649154))).map Grid.toRows)
private def box36647_10_gram462_run0 : Option (Grid 11) := box36647_10_gram462_run0Rows.map Grid.ofRows
private theorem box36647_10_gram462_run0_eq : (box36647_10_gram461_left.bind (run row36647Orientation.signs 8 0x6541615464526152654242a6a465a492a9614251216561949154615221a6619495649154)) = box36647_10_gram462_run0 := by decide +kernel

private def box36647_10_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram462_run0.bind (run row36647Orientation.signs 8 0x6541615464526152654242a6a465a492a9614251))).map Grid.toRows)
private def box36647_10_gram462_run8 : Option (Grid 11) := box36647_10_gram462_run8Rows.map Grid.ofRows
private theorem box36647_10_gram462_run8_eq : (box36647_10_gram462_run0.bind (run row36647Orientation.signs 8 0x6541615464526152654242a6a465a492a9614251)) = box36647_10_gram462_run8 := by decide +kernel

private def box36647_10_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram462_run8.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_10_gram462_run16 : Option (Grid 11) := box36647_10_gram462_run16Rows.map Grid.ofRows
private theorem box36647_10_gram462_run16_eq : (box36647_10_gram462_run8.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_10_gram462_run16 := by decide +kernel

private theorem box36647_10_gram462_run : box36647_10_gram461_left.bind (run row36647Orientation.signs 18 0x6541615464526152654242a6a465a492a9614251216561949154615221a6619495649154) = box36647_10_gram462_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6541615464526152654242a6a465a492a9614251216561949154615221a6619495649154 box36647_10_gram462_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6541615464526152654242a6a465a492a9614251 box36647_10_gram462_run8_eq (box36647_10_gram462_run16_eq))

def box36647_10_gram462 : Tree 11 := .close 18 0x6541615464526152654242a6a465a492a9614251216561949154615221a6619495649154
private theorem box36647_10_gram462_checked : box36647_10_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram461_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram462_run (by decide +kernel)

private def box36647_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram461_right.bind (run row36647Orientation.signs 8 0x516461545462645261526542429692a42154a462a4526452425121a9429692a1a9619154615221a6619495649154))).map Grid.toRows)
private def box36647_10_gram463_run0 : Option (Grid 11) := box36647_10_gram463_run0Rows.map Grid.ofRows
private theorem box36647_10_gram463_run0_eq : (box36647_10_gram461_right.bind (run row36647Orientation.signs 8 0x516461545462645261526542429692a42154a462a4526452425121a9429692a1a9619154615221a6619495649154)) = box36647_10_gram463_run0 := by decide +kernel

private def box36647_10_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram463_run0.bind (run row36647Orientation.signs 8 0x516461545462645261526542429692a42154a462a4526452425121a94296))).map Grid.toRows)
private def box36647_10_gram463_run8 : Option (Grid 11) := box36647_10_gram463_run8Rows.map Grid.ofRows
private theorem box36647_10_gram463_run8_eq : (box36647_10_gram463_run0.bind (run row36647Orientation.signs 8 0x516461545462645261526542429692a42154a462a4526452425121a94296)) = box36647_10_gram463_run8 := by decide +kernel

private def box36647_10_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram463_run8.bind (run row36647Orientation.signs 7 0x5164615454626452615265424296))).map Grid.toRows)
private def box36647_10_gram463_run16 : Option (Grid 11) := box36647_10_gram463_run16Rows.map Grid.ofRows
private theorem box36647_10_gram463_run16_eq : (box36647_10_gram463_run8.bind (run row36647Orientation.signs 7 0x5164615454626452615265424296)) = box36647_10_gram463_run16 := by decide +kernel

private theorem box36647_10_gram463_run : box36647_10_gram461_right.bind (run row36647Orientation.signs 23 0x516461545462645261526542429692a42154a462a4526452425121a9429692a1a9619154615221a6619495649154) = box36647_10_gram463_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x516461545462645261526542429692a42154a462a4526452425121a9429692a1a9619154615221a6619495649154 box36647_10_gram463_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x516461545462645261526542429692a42154a462a4526452425121a94296 box36647_10_gram463_run8_eq (box36647_10_gram463_run16_eq))

def box36647_10_gram463 : Tree 11 := .close 23 0x516461545462645261526542429692a42154a462a4526452425121a9429692a1a9619154615221a6619495649154
private theorem box36647_10_gram463_checked : box36647_10_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram461_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram463_run (by decide +kernel)

def box36647_10_gram461 : Tree 11 := .split 5 0x615242a621a5a2659564 4 5 (61167687849076) box36647_10_gram462 box36647_10_gram463
private theorem box36647_10_gram461_checked : box36647_10_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram459_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram461_run box36647_10_gram461_left_eq box36647_10_gram461_right_eq box36647_10_gram462_checked box36647_10_gram463_checked

def box36647_10_gram459 : Tree 11 := .split 1 0xa964 5 6 (123794306852360) box36647_10_gram460 box36647_10_gram461
theorem box36647_10_gram459_checked : box36647_10_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram421_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram459_run box36647_10_gram459_left_eq box36647_10_gram459_right_eq box36647_10_gram460_checked box36647_10_gram461_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
