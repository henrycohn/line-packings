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
private theorem box36647_6_gram205_run : box36647_6_gram163_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram163_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram163_right

private def box36647_6_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram163_right 0 0 4 5 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram205_left : Option (Grid 11) := box36647_6_gram205_leftRows.map Grid.ofRows
private theorem box36647_6_gram205_left_eq : splitChild? row36647Orientation.signs box36647_6_gram163_right 0 0 4 5 (70029626330934) false = box36647_6_gram205_left := by decide +kernel

private def box36647_6_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram163_right 0 0 4 5 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram205_right : Option (Grid 11) := box36647_6_gram205_rightRows.map Grid.ofRows
private theorem box36647_6_gram205_right_eq : splitChild? row36647Orientation.signs box36647_6_gram163_right 0 0 4 5 (70029626330934) true = box36647_6_gram205_right := by decide +kernel

private def box36647_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram205_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_6_gram206_run0 : Option (Grid 11) := box36647_6_gram206_run0Rows.map Grid.ofRows
private theorem box36647_6_gram206_run0_eq : (box36647_6_gram205_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_6_gram206_run0 := by decide +kernel

private theorem box36647_6_gram206_run : box36647_6_gram205_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_6_gram206_run0 :=
  box36647_6_gram206_run0_eq

private def box36647_6_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram206_run0 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram206_left : Option (Grid 11) := box36647_6_gram206_leftRows.map Grid.ofRows
private theorem box36647_6_gram206_left_eq : splitChild? row36647Orientation.signs box36647_6_gram206_run0 0 0 4 6 (-120908491555489) false = box36647_6_gram206_left := by decide +kernel

private def box36647_6_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram206_run0 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram206_right : Option (Grid 11) := box36647_6_gram206_rightRows.map Grid.ofRows
private theorem box36647_6_gram206_right_eq : splitChild? row36647Orientation.signs box36647_6_gram206_run0 0 0 4 6 (-120908491555489) true = box36647_6_gram206_right := by decide +kernel

private def box36647_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram206_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a66194915442a69564))).map Grid.toRows)
private def box36647_6_gram207_run0 : Option (Grid 11) := box36647_6_gram207_run0Rows.map Grid.ofRows
private theorem box36647_6_gram207_run0_eq : (box36647_6_gram206_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a66194915442a69564)) = box36647_6_gram207_run0 := by decide +kernel

private def box36647_6_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram207_run0.bind (run row36647Orientation.signs 3 0x615454626452))).map Grid.toRows)
private def box36647_6_gram207_run8 : Option (Grid 11) := box36647_6_gram207_run8Rows.map Grid.ofRows
private theorem box36647_6_gram207_run8_eq : (box36647_6_gram207_run0.bind (run row36647Orientation.signs 3 0x615454626452)) = box36647_6_gram207_run8 := by decide +kernel

private theorem box36647_6_gram207_run : box36647_6_gram206_left.bind (run row36647Orientation.signs 11 0x61545462645261526542425121a66194915442a69564) = box36647_6_gram207_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61545462645261526542425121a66194915442a69564 box36647_6_gram207_run0_eq (box36647_6_gram207_run8_eq)

def box36647_6_gram207 : Tree 11 := .close 11 0x61545462645261526542425121a66194915442a69564
private theorem box36647_6_gram207_checked : box36647_6_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram207_run (by decide +kernel)

private def box36647_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram206_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_6_gram208_run0 : Option (Grid 11) := box36647_6_gram208_run0Rows.map Grid.ofRows
private theorem box36647_6_gram208_run0_eq : (box36647_6_gram206_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_6_gram208_run0 := by decide +kernel

private theorem box36647_6_gram208_run : box36647_6_gram206_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_6_gram208_run0 :=
  box36647_6_gram208_run0_eq

def box36647_6_gram208 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_6_gram208_checked : box36647_6_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram208_run (by decide +kernel)

def box36647_6_gram206 : Tree 11 := .split 1 0x4251 4 6 (-120908491555489) box36647_6_gram207 box36647_6_gram208
private theorem box36647_6_gram206_checked : box36647_6_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram205_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram206_run box36647_6_gram206_left_eq box36647_6_gram206_right_eq box36647_6_gram207_checked box36647_6_gram208_checked

private def box36647_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram205_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_6_gram209_run0 : Option (Grid 11) := box36647_6_gram209_run0Rows.map Grid.ofRows
private theorem box36647_6_gram209_run0_eq : (box36647_6_gram205_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_6_gram209_run0 := by decide +kernel

private theorem box36647_6_gram209_run : box36647_6_gram205_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_6_gram209_run0 :=
  box36647_6_gram209_run0_eq

private def box36647_6_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram209_run0 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram209_left : Option (Grid 11) := box36647_6_gram209_leftRows.map Grid.ofRows
private theorem box36647_6_gram209_left_eq : splitChild? row36647Orientation.signs box36647_6_gram209_run0 0 0 4 6 (-120908491555489) false = box36647_6_gram209_left := by decide +kernel

private def box36647_6_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram209_run0 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram209_right : Option (Grid 11) := box36647_6_gram209_rightRows.map Grid.ofRows
private theorem box36647_6_gram209_right_eq : splitChild? row36647Orientation.signs box36647_6_gram209_run0 0 0 4 6 (-120908491555489) true = box36647_6_gram209_right := by decide +kernel

private def box36647_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram209_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_6_gram210_run0 : Option (Grid 11) := box36647_6_gram210_run0Rows.map Grid.ofRows
private theorem box36647_6_gram210_run0_eq : (box36647_6_gram209_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_6_gram210_run0 := by decide +kernel

private theorem box36647_6_gram210_run : box36647_6_gram209_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_6_gram210_run0 :=
  box36647_6_gram210_run0_eq

private def box36647_6_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram210_run0 0 0 5 6 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram210_left : Option (Grid 11) := box36647_6_gram210_leftRows.map Grid.ofRows
private theorem box36647_6_gram210_left_eq : splitChild? row36647Orientation.signs box36647_6_gram210_run0 0 0 5 6 (120908491555488) false = box36647_6_gram210_left := by decide +kernel

private def box36647_6_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram210_run0 0 0 5 6 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram210_right : Option (Grid 11) := box36647_6_gram210_rightRows.map Grid.ofRows
private theorem box36647_6_gram210_right_eq : splitChild? row36647Orientation.signs box36647_6_gram210_run0 0 0 5 6 (120908491555488) true = box36647_6_gram210_right := by decide +kernel

private def box36647_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram210_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_6_gram211_run0 : Option (Grid 11) := box36647_6_gram211_run0Rows.map Grid.ofRows
private theorem box36647_6_gram211_run0_eq : (box36647_6_gram210_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_6_gram211_run0 := by decide +kernel

private theorem box36647_6_gram211_run : box36647_6_gram210_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_6_gram211_run0 :=
  box36647_6_gram211_run0_eq

def box36647_6_gram211 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_6_gram211_checked : box36647_6_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram210_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram211_run (by decide +kernel)

private def box36647_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram210_right.bind (run row36647Orientation.signs 8 0xa654a4625462a452425142a621a5a465a265))).map Grid.toRows)
private def box36647_6_gram212_run0 : Option (Grid 11) := box36647_6_gram212_run0Rows.map Grid.ofRows
private theorem box36647_6_gram212_run0_eq : (box36647_6_gram210_right.bind (run row36647Orientation.signs 8 0xa654a4625462a452425142a621a5a465a265)) = box36647_6_gram212_run0 := by decide +kernel

private def box36647_6_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram212_run0.bind (run row36647Orientation.signs 1 0xa654))).map Grid.toRows)
private def box36647_6_gram212_run8 : Option (Grid 11) := box36647_6_gram212_run8Rows.map Grid.ofRows
private theorem box36647_6_gram212_run8_eq : (box36647_6_gram212_run0.bind (run row36647Orientation.signs 1 0xa654)) = box36647_6_gram212_run8 := by decide +kernel

private theorem box36647_6_gram212_run : box36647_6_gram210_right.bind (run row36647Orientation.signs 9 0xa654a4625462a452425142a621a5a465a265) = box36647_6_gram212_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa654a4625462a452425142a621a5a465a265 box36647_6_gram212_run0_eq (box36647_6_gram212_run8_eq)

def box36647_6_gram212 : Tree 11 := .close 9 0xa654a4625462a452425142a621a5a465a265
private theorem box36647_6_gram212_checked : box36647_6_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram210_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram212_run (by decide +kernel)

def box36647_6_gram210 : Tree 11 := .split 1 0x42a6 5 6 (120908491555488) box36647_6_gram211 box36647_6_gram212
private theorem box36647_6_gram210_checked : box36647_6_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram209_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram210_run box36647_6_gram210_left_eq box36647_6_gram210_right_eq box36647_6_gram211_checked box36647_6_gram212_checked

private def box36647_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram209_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265654242a6a465))).map Grid.toRows)
private def box36647_6_gram213_run0 : Option (Grid 11) := box36647_6_gram213_run0Rows.map Grid.ofRows
private theorem box36647_6_gram213_run0_eq : (box36647_6_gram209_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265654242a6a465)) = box36647_6_gram213_run0 := by decide +kernel

private theorem box36647_6_gram213_run : box36647_6_gram209_right.bind (run row36647Orientation.signs 7 0x425121a5a2654265654242a6a465) = box36647_6_gram213_run0 :=
  box36647_6_gram213_run0_eq

def box36647_6_gram213 : Tree 11 := .close 7 0x425121a5a2654265654242a6a465
private theorem box36647_6_gram213_checked : box36647_6_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram209_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram213_run (by decide +kernel)

def box36647_6_gram209 : Tree 11 := .split 1 0x4251 4 6 (-120908491555489) box36647_6_gram210 box36647_6_gram213
private theorem box36647_6_gram209_checked : box36647_6_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram205_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram209_run box36647_6_gram209_left_eq box36647_6_gram209_right_eq box36647_6_gram210_checked box36647_6_gram213_checked

def box36647_6_gram205 : Tree 11 := .split 0 0x0 4 5 (70029626330934) box36647_6_gram206 box36647_6_gram209
theorem box36647_6_gram205_checked : box36647_6_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram163_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram205_run box36647_6_gram205_left_eq box36647_6_gram205_right_eq box36647_6_gram206_checked box36647_6_gram209_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
