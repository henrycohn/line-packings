module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram241_run : box36647_7_gram189_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram189_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram189_right

private def box36647_7_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram189_right 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram241_left : Option (Grid 11) := box36647_7_gram241_leftRows.map Grid.ofRows
private theorem box36647_7_gram241_left_eq : splitChild? row36647Orientation.signs box36647_7_gram189_right 0 0 4 5 (70943010843551) false = box36647_7_gram241_left := by decide +kernel

private def box36647_7_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram189_right 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram241_right : Option (Grid 11) := box36647_7_gram241_rightRows.map Grid.ofRows
private theorem box36647_7_gram241_right_eq : splitChild? row36647Orientation.signs box36647_7_gram189_right 0 0 4 5 (70943010843551) true = box36647_7_gram241_right := by decide +kernel

private def box36647_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram241_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_7_gram242_run0 : Option (Grid 11) := box36647_7_gram242_run0Rows.map Grid.ofRows
private theorem box36647_7_gram242_run0_eq : (box36647_7_gram241_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram242_run0 := by decide +kernel

private theorem box36647_7_gram242_run : box36647_7_gram241_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_7_gram242_run0 :=
  box36647_7_gram242_run0_eq

private def box36647_7_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram242_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram242_left : Option (Grid 11) := box36647_7_gram242_leftRows.map Grid.ofRows
private theorem box36647_7_gram242_left_eq : splitChild? row36647Orientation.signs box36647_7_gram242_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram242_left := by decide +kernel

private def box36647_7_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram242_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram242_right : Option (Grid 11) := box36647_7_gram242_rightRows.map Grid.ofRows
private theorem box36647_7_gram242_right_eq : splitChild? row36647Orientation.signs box36647_7_gram242_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram242_right := by decide +kernel

private def box36647_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram242_left.bind (run row36647Orientation.signs 8 0x425121a6a26542656542425121a66194915442a69564))).map Grid.toRows)
private def box36647_7_gram243_run0 : Option (Grid 11) := box36647_7_gram243_run0Rows.map Grid.ofRows
private theorem box36647_7_gram243_run0_eq : (box36647_7_gram242_left.bind (run row36647Orientation.signs 8 0x425121a6a26542656542425121a66194915442a69564)) = box36647_7_gram243_run0 := by decide +kernel

private def box36647_7_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram243_run0.bind (run row36647Orientation.signs 3 0x425121a6a265))).map Grid.toRows)
private def box36647_7_gram243_run8 : Option (Grid 11) := box36647_7_gram243_run8Rows.map Grid.ofRows
private theorem box36647_7_gram243_run8_eq : (box36647_7_gram243_run0.bind (run row36647Orientation.signs 3 0x425121a6a265)) = box36647_7_gram243_run8 := by decide +kernel

private theorem box36647_7_gram243_run : box36647_7_gram242_left.bind (run row36647Orientation.signs 11 0x425121a6a26542656542425121a66194915442a69564) = box36647_7_gram243_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121a6a26542656542425121a66194915442a69564 box36647_7_gram243_run0_eq (box36647_7_gram243_run8_eq)

def box36647_7_gram243 : Tree 11 := .close 11 0x425121a6a26542656542425121a66194915442a69564
private theorem box36647_7_gram243_checked : box36647_7_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram242_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram243_run (by decide +kernel)

private def box36647_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram242_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465))).map Grid.toRows)
private def box36647_7_gram244_run0 : Option (Grid 11) := box36647_7_gram244_run0Rows.map Grid.ofRows
private theorem box36647_7_gram244_run0_eq : (box36647_7_gram242_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465)) = box36647_7_gram244_run0 := by decide +kernel

private theorem box36647_7_gram244_run : box36647_7_gram242_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465) = box36647_7_gram244_run0 :=
  box36647_7_gram244_run0_eq

def box36647_7_gram244 : Tree 11 := .close 4 0x6452654242a6a465
private theorem box36647_7_gram244_checked : box36647_7_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram242_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram244_run (by decide +kernel)

def box36647_7_gram242 : Tree 11 := .split 1 0x4251 4 6 (-121628468289458) box36647_7_gram243 box36647_7_gram244
private theorem box36647_7_gram242_checked : box36647_7_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram241_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram242_run box36647_7_gram242_left_eq box36647_7_gram242_right_eq box36647_7_gram243_checked box36647_7_gram244_checked

private def box36647_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram241_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_7_gram245_run0 : Option (Grid 11) := box36647_7_gram245_run0Rows.map Grid.ofRows
private theorem box36647_7_gram245_run0_eq : (box36647_7_gram241_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram245_run0 := by decide +kernel

private theorem box36647_7_gram245_run : box36647_7_gram241_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_7_gram245_run0 :=
  box36647_7_gram245_run0_eq

private def box36647_7_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram245_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram245_left : Option (Grid 11) := box36647_7_gram245_leftRows.map Grid.ofRows
private theorem box36647_7_gram245_left_eq : splitChild? row36647Orientation.signs box36647_7_gram245_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram245_left := by decide +kernel

private def box36647_7_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram245_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram245_right : Option (Grid 11) := box36647_7_gram245_rightRows.map Grid.ofRows
private theorem box36647_7_gram245_right_eq : splitChild? row36647Orientation.signs box36647_7_gram245_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram245_right := by decide +kernel

private def box36647_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram245_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_7_gram246_run0 : Option (Grid 11) := box36647_7_gram246_run0Rows.map Grid.ofRows
private theorem box36647_7_gram246_run0_eq : (box36647_7_gram245_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_7_gram246_run0 := by decide +kernel

private theorem box36647_7_gram246_run : box36647_7_gram245_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_7_gram246_run0 :=
  box36647_7_gram246_run0_eq

private def box36647_7_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram246_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram246_left : Option (Grid 11) := box36647_7_gram246_leftRows.map Grid.ofRows
private theorem box36647_7_gram246_left_eq : splitChild? row36647Orientation.signs box36647_7_gram246_run0 0 0 5 6 (121628468289456) false = box36647_7_gram246_left := by decide +kernel

private def box36647_7_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram246_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram246_right : Option (Grid 11) := box36647_7_gram246_rightRows.map Grid.ofRows
private theorem box36647_7_gram246_right_eq : splitChild? row36647Orientation.signs box36647_7_gram246_run0 0 0 5 6 (121628468289456) true = box36647_7_gram246_right := by decide +kernel

private def box36647_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram246_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_7_gram247_run0 : Option (Grid 11) := box36647_7_gram247_run0Rows.map Grid.ofRows
private theorem box36647_7_gram247_run0_eq : (box36647_7_gram246_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_7_gram247_run0 := by decide +kernel

private theorem box36647_7_gram247_run : box36647_7_gram246_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_7_gram247_run0 :=
  box36647_7_gram247_run0_eq

def box36647_7_gram247 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_7_gram247_checked : box36647_7_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram246_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram247_run (by decide +kernel)

private def box36647_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram246_right.bind (run row36647Orientation.signs 8 0xa654a4625462a4526452425142a621a5a465a265))).map Grid.toRows)
private def box36647_7_gram248_run0 : Option (Grid 11) := box36647_7_gram248_run0Rows.map Grid.ofRows
private theorem box36647_7_gram248_run0_eq : (box36647_7_gram246_right.bind (run row36647Orientation.signs 8 0xa654a4625462a4526452425142a621a5a465a265)) = box36647_7_gram248_run0 := by decide +kernel

private def box36647_7_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram248_run0.bind (run row36647Orientation.signs 2 0xa654a462))).map Grid.toRows)
private def box36647_7_gram248_run8 : Option (Grid 11) := box36647_7_gram248_run8Rows.map Grid.ofRows
private theorem box36647_7_gram248_run8_eq : (box36647_7_gram248_run0.bind (run row36647Orientation.signs 2 0xa654a462)) = box36647_7_gram248_run8 := by decide +kernel

private theorem box36647_7_gram248_run : box36647_7_gram246_right.bind (run row36647Orientation.signs 10 0xa654a4625462a4526452425142a621a5a465a265) = box36647_7_gram248_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa654a4625462a4526452425142a621a5a465a265 box36647_7_gram248_run0_eq (box36647_7_gram248_run8_eq)

def box36647_7_gram248 : Tree 11 := .close 10 0xa654a4625462a4526452425142a621a5a465a265
private theorem box36647_7_gram248_checked : box36647_7_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram246_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram248_run (by decide +kernel)

def box36647_7_gram246 : Tree 11 := .split 1 0x42a6 5 6 (121628468289456) box36647_7_gram247 box36647_7_gram248
private theorem box36647_7_gram246_checked : box36647_7_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram245_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram246_run box36647_7_gram246_left_eq box36647_7_gram246_right_eq box36647_7_gram247_checked box36647_7_gram248_checked

private def box36647_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram245_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265654242a6a465))).map Grid.toRows)
private def box36647_7_gram249_run0 : Option (Grid 11) := box36647_7_gram249_run0Rows.map Grid.ofRows
private theorem box36647_7_gram249_run0_eq : (box36647_7_gram245_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265654242a6a465)) = box36647_7_gram249_run0 := by decide +kernel

private theorem box36647_7_gram249_run : box36647_7_gram245_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265654242a6a465) = box36647_7_gram249_run0 :=
  box36647_7_gram249_run0_eq

def box36647_7_gram249 : Tree 11 := .close 7 0x425121a5a2654265654242a6a465
private theorem box36647_7_gram249_checked : box36647_7_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram245_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram249_run (by decide +kernel)

def box36647_7_gram245 : Tree 11 := .split 1 0x4251 4 6 (-121628468289458) box36647_7_gram246 box36647_7_gram249
private theorem box36647_7_gram245_checked : box36647_7_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram241_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram245_run box36647_7_gram245_left_eq box36647_7_gram245_right_eq box36647_7_gram246_checked box36647_7_gram249_checked

def box36647_7_gram241 : Tree 11 := .split 0 0x0 4 5 (70943010843551) box36647_7_gram242 box36647_7_gram245
theorem box36647_7_gram241_checked : box36647_7_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram241_run box36647_7_gram241_left_eq box36647_7_gram241_right_eq box36647_7_gram242_checked box36647_7_gram245_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
