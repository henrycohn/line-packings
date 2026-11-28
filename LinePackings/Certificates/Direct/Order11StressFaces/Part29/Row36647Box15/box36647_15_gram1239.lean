module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram1239_run : box36647_15_gram1087_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1087_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1087_right

private def box36647_15_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1087_right 0 0 5 6 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1239_left : Option (Grid 11) := box36647_15_gram1239_leftRows.map Grid.ofRows
private theorem box36647_15_gram1239_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1087_right 0 0 5 6 (53751889668118) false = box36647_15_gram1239_left := by decide +kernel

private def box36647_15_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1087_right 0 0 5 6 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1239_right : Option (Grid 11) := box36647_15_gram1239_rightRows.map Grid.ofRows
private theorem box36647_15_gram1239_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1087_right 0 0 5 6 (53751889668118) true = box36647_15_gram1239_right := by decide +kernel

private def box36647_15_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1239_left.bind (run row36647Orientation.signs 7 0x42a6a46565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_15_gram1240_run0 : Option (Grid 11) := box36647_15_gram1240_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1240_run0_eq : (box36647_15_gram1239_left.bind (run row36647Orientation.signs 7 0x42a6a46565a2a26565a261a5a265)) = box36647_15_gram1240_run0 := by decide +kernel

private theorem box36647_15_gram1240_run : box36647_15_gram1239_left.bind (run row36647Orientation.signs 7 0x42a6a46565a2a26565a261a5a265) = box36647_15_gram1240_run0 :=
  box36647_15_gram1240_run0_eq

private def box36647_15_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1240_run0 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1240_left : Option (Grid 11) := box36647_15_gram1240_leftRows.map Grid.ofRows
private theorem box36647_15_gram1240_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1240_run0 0 0 4 5 (127423732327198) false = box36647_15_gram1240_left := by decide +kernel

private def box36647_15_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1240_run0 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1240_right : Option (Grid 11) := box36647_15_gram1240_rightRows.map Grid.ofRows
private theorem box36647_15_gram1240_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1240_run0 0 0 4 5 (127423732327198) true = box36647_15_gram1240_right := by decide +kernel

private def box36647_15_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1240_left.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_15_gram1241_run0 : Option (Grid 11) := box36647_15_gram1241_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1241_run0_eq : (box36647_15_gram1240_left.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_15_gram1241_run0 := by decide +kernel

private theorem box36647_15_gram1241_run : box36647_15_gram1240_left.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_15_gram1241_run0 :=
  box36647_15_gram1241_run0_eq

def box36647_15_gram1241 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_15_gram1241_checked : box36647_15_gram1241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1240_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1241_run (by decide +kernel)

private def box36647_15_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1240_right.bind (run row36647Orientation.signs 8 0x42512150426565a2504240a1425121a6a465a265426561949154a062605240515041))).map Grid.toRows)
private def box36647_15_gram1242_run0 : Option (Grid 11) := box36647_15_gram1242_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1242_run0_eq : (box36647_15_gram1240_right.bind (run row36647Orientation.signs 8 0x42512150426565a2504240a1425121a6a465a265426561949154a062605240515041)) = box36647_15_gram1242_run0 := by decide +kernel

private def box36647_15_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1242_run0.bind (run row36647Orientation.signs 8 0x42512150426565a2504240a1425121a6a465))).map Grid.toRows)
private def box36647_15_gram1242_run8 : Option (Grid 11) := box36647_15_gram1242_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1242_run8_eq : (box36647_15_gram1242_run0.bind (run row36647Orientation.signs 8 0x42512150426565a2504240a1425121a6a465)) = box36647_15_gram1242_run8 := by decide +kernel

private def box36647_15_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1242_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1242_run16 : Option (Grid 11) := box36647_15_gram1242_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1242_run16_eq : (box36647_15_gram1242_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1242_run16 := by decide +kernel

private theorem box36647_15_gram1242_run : box36647_15_gram1240_right.bind (run row36647Orientation.signs 17 0x42512150426565a2504240a1425121a6a465a265426561949154a062605240515041) = box36647_15_gram1242_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x42512150426565a2504240a1425121a6a465a265426561949154a062605240515041 box36647_15_gram1242_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x42512150426565a2504240a1425121a6a465 box36647_15_gram1242_run8_eq (box36647_15_gram1242_run16_eq))

def box36647_15_gram1242 : Tree 11 := .close 17 0x42512150426565a2504240a1425121a6a465a265426561949154a062605240515041
private theorem box36647_15_gram1242_checked : box36647_15_gram1242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1240_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1242_run (by decide +kernel)

def box36647_15_gram1240 : Tree 11 := .split 7 0x42a6a46565a2a26565a261a5a265 4 5 (127423732327198) box36647_15_gram1241 box36647_15_gram1242
private theorem box36647_15_gram1240_checked : box36647_15_gram1240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1239_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1240_run box36647_15_gram1240_left_eq box36647_15_gram1240_right_eq box36647_15_gram1241_checked box36647_15_gram1242_checked

private def box36647_15_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1239_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1243_run0 : Option (Grid 11) := box36647_15_gram1243_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1243_run0_eq : (box36647_15_gram1239_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1243_run0 := by decide +kernel

private theorem box36647_15_gram1243_run : box36647_15_gram1239_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1243_run0 :=
  box36647_15_gram1243_run0_eq

private def box36647_15_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1243_run0 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1243_left : Option (Grid 11) := box36647_15_gram1243_leftRows.map Grid.ofRows
private theorem box36647_15_gram1243_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1243_run0 0 0 4 5 (127423732327198) false = box36647_15_gram1243_left := by decide +kernel

private def box36647_15_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1243_run0 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1243_right : Option (Grid 11) := box36647_15_gram1243_rightRows.map Grid.ofRows
private theorem box36647_15_gram1243_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1243_run0 0 0 4 5 (127423732327198) true = box36647_15_gram1243_right := by decide +kernel

private def box36647_15_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1243_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_15_gram1244_run0 : Option (Grid 11) := box36647_15_gram1244_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1244_run0_eq : (box36647_15_gram1243_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_15_gram1244_run0 := by decide +kernel

private theorem box36647_15_gram1244_run : box36647_15_gram1243_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_15_gram1244_run0 :=
  box36647_15_gram1244_run0_eq

private def box36647_15_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1244_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1244_left : Option (Grid 11) := box36647_15_gram1244_leftRows.map Grid.ofRows
private theorem box36647_15_gram1244_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1244_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram1244_left := by decide +kernel

private def box36647_15_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1244_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1244_right : Option (Grid 11) := box36647_15_gram1244_rightRows.map Grid.ofRows
private theorem box36647_15_gram1244_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1244_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram1244_right := by decide +kernel

private def box36647_15_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1244_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_15_gram1245_run0 : Option (Grid 11) := box36647_15_gram1245_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1245_run0_eq : (box36647_15_gram1244_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_15_gram1245_run0 := by decide +kernel

private theorem box36647_15_gram1245_run : box36647_15_gram1244_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_15_gram1245_run0 :=
  box36647_15_gram1245_run0_eq

private def box36647_15_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1245_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1245_left : Option (Grid 11) := box36647_15_gram1245_leftRows.map Grid.ofRows
private theorem box36647_15_gram1245_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1245_run0 0 0 5 6 (78309170554478) false = box36647_15_gram1245_left := by decide +kernel

private def box36647_15_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1245_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1245_right : Option (Grid 11) := box36647_15_gram1245_rightRows.map Grid.ofRows
private theorem box36647_15_gram1245_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1245_run0 0 0 5 6 (78309170554478) true = box36647_15_gram1245_right := by decide +kernel

private def box36647_15_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1245_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_15_gram1246_run0 : Option (Grid 11) := box36647_15_gram1246_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1246_run0_eq : (box36647_15_gram1245_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_15_gram1246_run0 := by decide +kernel

private theorem box36647_15_gram1246_run : box36647_15_gram1245_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_15_gram1246_run0 :=
  box36647_15_gram1246_run0_eq

def box36647_15_gram1246 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_15_gram1246_checked : box36647_15_gram1246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1245_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1246_run (by decide +kernel)

private def box36647_15_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1245_right.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a621a661949154615221a6a465a2659564))).map Grid.toRows)
private def box36647_15_gram1247_run0 : Option (Grid 11) := box36647_15_gram1247_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1247_run0_eq : (box36647_15_gram1245_right.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a621a661949154615221a6a465a2659564)) = box36647_15_gram1247_run0 := by decide +kernel

private def box36647_15_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1247_run0.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a6))).map Grid.toRows)
private def box36647_15_gram1247_run8 : Option (Grid 11) := box36647_15_gram1247_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1247_run8_eq : (box36647_15_gram1247_run0.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a6)) = box36647_15_gram1247_run8 := by decide +kernel

private def box36647_15_gram1247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1247_run8.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a6619491545462))).map Grid.toRows)
private def box36647_15_gram1247_run16 : Option (Grid 11) := box36647_15_gram1247_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1247_run16_eq : (box36647_15_gram1247_run8.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a6619491545462)) = box36647_15_gram1247_run16 := by decide +kernel

private def box36647_15_gram1247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1247_run16.bind (run row36647Orientation.signs 2 0x52645462))).map Grid.toRows)
private def box36647_15_gram1247_run24 : Option (Grid 11) := box36647_15_gram1247_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1247_run24_eq : (box36647_15_gram1247_run16.bind (run row36647Orientation.signs 2 0x52645462)) = box36647_15_gram1247_run24 := by decide +kernel

private theorem box36647_15_gram1247_run : box36647_15_gram1245_right.bind (run row36647Orientation.signs 26 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a621a661949154615221a6a465a2659564) = box36647_15_gram1247_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a621a661949154615221a6a465a2659564 box36647_15_gram1247_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a6 box36647_15_gram1247_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x5264546264526542425142a621a6619491545462 box36647_15_gram1247_run16_eq (box36647_15_gram1247_run24_eq)))

def box36647_15_gram1247 : Tree 11 := .close 26 0x5264546264526542425142a621a6619491545462a452425142a621a6a4526152425142a621a661949154615221a6a465a2659564
private theorem box36647_15_gram1247_checked : box36647_15_gram1247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1245_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1247_run (by decide +kernel)

def box36647_15_gram1245 : Tree 11 := .split 2 0x42a66194 5 6 (78309170554478) box36647_15_gram1246 box36647_15_gram1247
private theorem box36647_15_gram1245_checked : box36647_15_gram1245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1244_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1245_run box36647_15_gram1245_left_eq box36647_15_gram1245_right_eq box36647_15_gram1246_checked box36647_15_gram1247_checked

private def box36647_15_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1244_right.bind (run row36647Orientation.signs 8 0x425121a64265619491546542425142a621a661949564))).map Grid.toRows)
private def box36647_15_gram1248_run0 : Option (Grid 11) := box36647_15_gram1248_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1248_run0_eq : (box36647_15_gram1244_right.bind (run row36647Orientation.signs 8 0x425121a64265619491546542425142a621a661949564)) = box36647_15_gram1248_run0 := by decide +kernel

private def box36647_15_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1248_run0.bind (run row36647Orientation.signs 3 0x425121a64265))).map Grid.toRows)
private def box36647_15_gram1248_run8 : Option (Grid 11) := box36647_15_gram1248_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1248_run8_eq : (box36647_15_gram1248_run0.bind (run row36647Orientation.signs 3 0x425121a64265)) = box36647_15_gram1248_run8 := by decide +kernel

private theorem box36647_15_gram1248_run : box36647_15_gram1244_right.bind (run row36647Orientation.signs 11 0x425121a64265619491546542425142a621a661949564) = box36647_15_gram1248_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121a64265619491546542425142a621a661949564 box36647_15_gram1248_run0_eq (box36647_15_gram1248_run8_eq)

def box36647_15_gram1248 : Tree 11 := .close 11 0x425121a64265619491546542425142a621a661949564
private theorem box36647_15_gram1248_checked : box36647_15_gram1248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1244_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1248_run (by decide +kernel)

def box36647_15_gram1244 : Tree 11 := .split 1 0x9154 4 6 (-127423732327198) box36647_15_gram1245 box36647_15_gram1248
private theorem box36647_15_gram1244_checked : box36647_15_gram1244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1243_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1244_run box36647_15_gram1244_left_eq box36647_15_gram1244_right_eq box36647_15_gram1245_checked box36647_15_gram1248_checked

private def box36647_15_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1243_right.bind (run row36647Orientation.signs 3 0x61949154a451))).map Grid.toRows)
private def box36647_15_gram1249_run0 : Option (Grid 11) := box36647_15_gram1249_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1249_run0_eq : (box36647_15_gram1243_right.bind (run row36647Orientation.signs 3 0x61949154a451)) = box36647_15_gram1249_run0 := by decide +kernel

private theorem box36647_15_gram1249_run : box36647_15_gram1243_right.bind (run row36647Orientation.signs 3 0x61949154a451) = box36647_15_gram1249_run0 :=
  box36647_15_gram1249_run0_eq

private def box36647_15_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1249_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1249_left : Option (Grid 11) := box36647_15_gram1249_leftRows.map Grid.ofRows
private theorem box36647_15_gram1249_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1249_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram1249_left := by decide +kernel

private def box36647_15_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1249_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1249_right : Option (Grid 11) := box36647_15_gram1249_rightRows.map Grid.ofRows
private theorem box36647_15_gram1249_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1249_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram1249_right := by decide +kernel

private def box36647_15_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1249_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_15_gram1250_run0 : Option (Grid 11) := box36647_15_gram1250_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1250_run0_eq : (box36647_15_gram1249_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_15_gram1250_run0 := by decide +kernel

private theorem box36647_15_gram1250_run : box36647_15_gram1249_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_15_gram1250_run0 :=
  box36647_15_gram1250_run0_eq

private def box36647_15_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1250_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1250_left : Option (Grid 11) := box36647_15_gram1250_leftRows.map Grid.ofRows
private theorem box36647_15_gram1250_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1250_run0 0 0 5 6 (78309170554478) false = box36647_15_gram1250_left := by decide +kernel

private def box36647_15_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1250_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1250_right : Option (Grid 11) := box36647_15_gram1250_rightRows.map Grid.ofRows
private theorem box36647_15_gram1250_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1250_run0 0 0 5 6 (78309170554478) true = box36647_15_gram1250_right := by decide +kernel

private def box36647_15_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1250_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a6615221a661a5a2659564))).map Grid.toRows)
private def box36647_15_gram1251_run0 : Option (Grid 11) := box36647_15_gram1251_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1251_run0_eq : (box36647_15_gram1250_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a6615221a661a5a2659564)) = box36647_15_gram1251_run0 := by decide +kernel

private def box36647_15_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1251_run0.bind (run row36647Orientation.signs 2 0x21a66152))).map Grid.toRows)
private def box36647_15_gram1251_run8 : Option (Grid 11) := box36647_15_gram1251_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1251_run8_eq : (box36647_15_gram1251_run0.bind (run row36647Orientation.signs 2 0x21a66152)) = box36647_15_gram1251_run8 := by decide +kernel

private theorem box36647_15_gram1251_run : box36647_15_gram1250_left.bind (run row36647Orientation.signs 10 0x21a6615221a6615221a6615221a661a5a2659564) = box36647_15_gram1251_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x21a6615221a6615221a6615221a661a5a2659564 box36647_15_gram1251_run0_eq (box36647_15_gram1251_run8_eq)

private def box36647_15_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1251_run8 0 0 4 5 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram1251_left : Option (Grid 11) := box36647_15_gram1251_leftRows.map Grid.ofRows
private theorem box36647_15_gram1251_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1251_run8 0 0 4 5 (139702372770378) false = box36647_15_gram1251_left := by decide +kernel

private def box36647_15_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1251_run8 0 0 4 5 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram1251_right : Option (Grid 11) := box36647_15_gram1251_rightRows.map Grid.ofRows
private theorem box36647_15_gram1251_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1251_run8 0 0 4 5 (139702372770378) true = box36647_15_gram1251_right := by decide +kernel

private def box36647_15_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1251_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154))).map Grid.toRows)
private def box36647_15_gram1252_run0 : Option (Grid 11) := box36647_15_gram1252_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1252_run0_eq : (box36647_15_gram1251_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154)) = box36647_15_gram1252_run0 := by decide +kernel

private theorem box36647_15_gram1252_run : box36647_15_gram1251_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154) = box36647_15_gram1252_run0 :=
  box36647_15_gram1252_run0_eq

def box36647_15_gram1252 : Tree 11 := .close 5 0x425121a6426561949154
private theorem box36647_15_gram1252_checked : box36647_15_gram1252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1251_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1252_run (by decide +kernel)

private def box36647_15_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1251_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a64265619491546152))).map Grid.toRows)
private def box36647_15_gram1253_run0 : Option (Grid 11) := box36647_15_gram1253_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1253_run0_eq : (box36647_15_gram1251_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a64265619491546152)) = box36647_15_gram1253_run0 := by decide +kernel

private def box36647_15_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1253_run0.bind (run row36647Orientation.signs 3 0x615454626452))).map Grid.toRows)
private def box36647_15_gram1253_run8 : Option (Grid 11) := box36647_15_gram1253_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1253_run8_eq : (box36647_15_gram1253_run0.bind (run row36647Orientation.signs 3 0x615454626452)) = box36647_15_gram1253_run8 := by decide +kernel

private theorem box36647_15_gram1253_run : box36647_15_gram1251_right.bind (run row36647Orientation.signs 11 0x61545462645261526542425121a64265619491546152) = box36647_15_gram1253_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61545462645261526542425121a64265619491546152 box36647_15_gram1253_run0_eq (box36647_15_gram1253_run8_eq)

def box36647_15_gram1253 : Tree 11 := .close 11 0x61545462645261526542425121a64265619491546152
private theorem box36647_15_gram1253_checked : box36647_15_gram1253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1251_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1253_run (by decide +kernel)

def box36647_15_gram1251 : Tree 11 := .split 10 0x21a6615221a6615221a6615221a661a5a2659564 4 5 (139702372770378) box36647_15_gram1252 box36647_15_gram1253
private theorem box36647_15_gram1251_checked : box36647_15_gram1251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1250_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1251_run box36647_15_gram1251_left_eq box36647_15_gram1251_right_eq box36647_15_gram1252_checked box36647_15_gram1253_checked

private def box36647_15_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1250_right.bind (run row36647Orientation.signs 8 0x5142425142969276216592a461a4a964a264a46276526542425121a661949164615221a661949154615242a621a6a2659564))).map Grid.toRows)
private def box36647_15_gram1254_run0 : Option (Grid 11) := box36647_15_gram1254_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1254_run0_eq : (box36647_15_gram1250_right.bind (run row36647Orientation.signs 8 0x5142425142969276216592a461a4a964a264a46276526542425121a661949164615221a661949154615242a621a6a2659564)) = box36647_15_gram1254_run0 := by decide +kernel

private def box36647_15_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1254_run0.bind (run row36647Orientation.signs 8 0x5142425142969276216592a461a4a964a264a46276526542425121a6619491646152))).map Grid.toRows)
private def box36647_15_gram1254_run8 : Option (Grid 11) := box36647_15_gram1254_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1254_run8_eq : (box36647_15_gram1254_run0.bind (run row36647Orientation.signs 8 0x5142425142969276216592a461a4a964a264a46276526542425121a6619491646152)) = box36647_15_gram1254_run8 := by decide +kernel

private def box36647_15_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1254_run8.bind (run row36647Orientation.signs 8 0x5142425142969276216592a461a4a964a264))).map Grid.toRows)
private def box36647_15_gram1254_run16 : Option (Grid 11) := box36647_15_gram1254_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1254_run16_eq : (box36647_15_gram1254_run8.bind (run row36647Orientation.signs 8 0x5142425142969276216592a461a4a964a264)) = box36647_15_gram1254_run16 := by decide +kernel

private def box36647_15_gram1254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1254_run16.bind (run row36647Orientation.signs 1 0x5142))).map Grid.toRows)
private def box36647_15_gram1254_run24 : Option (Grid 11) := box36647_15_gram1254_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1254_run24_eq : (box36647_15_gram1254_run16.bind (run row36647Orientation.signs 1 0x5142)) = box36647_15_gram1254_run24 := by decide +kernel

private theorem box36647_15_gram1254_run : box36647_15_gram1250_right.bind (run row36647Orientation.signs 25 0x5142425142969276216592a461a4a964a264a46276526542425121a661949164615221a661949154615242a621a6a2659564) = box36647_15_gram1254_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x5142425142969276216592a461a4a964a264a46276526542425121a661949164615221a661949154615242a621a6a2659564 box36647_15_gram1254_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x5142425142969276216592a461a4a964a264a46276526542425121a6619491646152 box36647_15_gram1254_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x5142425142969276216592a461a4a964a264 box36647_15_gram1254_run16_eq (box36647_15_gram1254_run24_eq)))

def box36647_15_gram1254 : Tree 11 := .close 25 0x5142425142969276216592a461a4a964a264a46276526542425121a661949164615221a661949154615242a621a6a2659564
private theorem box36647_15_gram1254_checked : box36647_15_gram1254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1250_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1254_run (by decide +kernel)

def box36647_15_gram1250 : Tree 11 := .split 1 0x42a6 5 6 (78309170554478) box36647_15_gram1251 box36647_15_gram1254
private theorem box36647_15_gram1250_checked : box36647_15_gram1250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1249_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1250_run box36647_15_gram1250_left_eq box36647_15_gram1250_right_eq box36647_15_gram1251_checked box36647_15_gram1254_checked

private def box36647_15_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1249_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_15_gram1255_run0 : Option (Grid 11) := box36647_15_gram1255_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1255_run0_eq : (box36647_15_gram1249_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_15_gram1255_run0 := by decide +kernel

private theorem box36647_15_gram1255_run : box36647_15_gram1249_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_15_gram1255_run0 :=
  box36647_15_gram1255_run0_eq

def box36647_15_gram1255 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_15_gram1255_checked : box36647_15_gram1255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1249_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1255_run (by decide +kernel)

def box36647_15_gram1249 : Tree 11 := .split 3 0x61949154a451 4 6 (-127423732327198) box36647_15_gram1250 box36647_15_gram1255
private theorem box36647_15_gram1249_checked : box36647_15_gram1249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1243_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1249_run box36647_15_gram1249_left_eq box36647_15_gram1249_right_eq box36647_15_gram1250_checked box36647_15_gram1255_checked

def box36647_15_gram1243 : Tree 11 := .split 1 0xa265 4 5 (127423732327198) box36647_15_gram1244 box36647_15_gram1249
private theorem box36647_15_gram1243_checked : box36647_15_gram1243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1239_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1243_run box36647_15_gram1243_left_eq box36647_15_gram1243_right_eq box36647_15_gram1244_checked box36647_15_gram1249_checked

def box36647_15_gram1239 : Tree 11 := .split 0 0x0 5 6 (53751889668118) box36647_15_gram1240 box36647_15_gram1243
theorem box36647_15_gram1239_checked : box36647_15_gram1239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1087_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1239_run box36647_15_gram1239_left_eq box36647_15_gram1239_right_eq box36647_15_gram1240_checked box36647_15_gram1243_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
