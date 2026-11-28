module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram345_run : box36647_9_gram273_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram273_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram273_right

private def box36647_9_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram273_right 0 0 4 5 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram345_left : Option (Grid 11) := box36647_9_gram345_leftRows.map Grid.ofRows
private theorem box36647_9_gram345_left_eq : splitChild? row36647Orientation.signs box36647_9_gram273_right 0 0 4 5 (72774703502950) false = box36647_9_gram345_left := by decide +kernel

private def box36647_9_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram273_right 0 0 4 5 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram345_right : Option (Grid 11) := box36647_9_gram345_rightRows.map Grid.ofRows
private theorem box36647_9_gram345_right_eq : splitChild? row36647Orientation.signs box36647_9_gram273_right 0 0 4 5 (72774703502950) true = box36647_9_gram345_right := by decide +kernel

private theorem box36647_9_gram346_run : box36647_9_gram345_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram345_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram345_left

private def box36647_9_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram345_left 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram346_left : Option (Grid 11) := box36647_9_gram346_leftRows.map Grid.ofRows
private theorem box36647_9_gram346_left_eq : splitChild? row36647Orientation.signs box36647_9_gram345_left 0 0 4 6 (-123071375937893) false = box36647_9_gram346_left := by decide +kernel

private def box36647_9_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram345_left 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram346_right : Option (Grid 11) := box36647_9_gram346_rightRows.map Grid.ofRows
private theorem box36647_9_gram346_right_eq : splitChild? row36647Orientation.signs box36647_9_gram345_left 0 0 4 6 (-123071375937893) true = box36647_9_gram346_right := by decide +kernel

private def box36647_9_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram346_left.bind (run row36647Orientation.signs 8 0x654242656542425142a621a6615221a6619491549564))).map Grid.toRows)
private def box36647_9_gram347_run0 : Option (Grid 11) := box36647_9_gram347_run0Rows.map Grid.ofRows
private theorem box36647_9_gram347_run0_eq : (box36647_9_gram346_left.bind (run row36647Orientation.signs 8 0x654242656542425142a621a6615221a6619491549564)) = box36647_9_gram347_run0 := by decide +kernel

private def box36647_9_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram347_run0.bind (run row36647Orientation.signs 3 0x654242656542))).map Grid.toRows)
private def box36647_9_gram347_run8 : Option (Grid 11) := box36647_9_gram347_run8Rows.map Grid.ofRows
private theorem box36647_9_gram347_run8_eq : (box36647_9_gram347_run0.bind (run row36647Orientation.signs 3 0x654242656542)) = box36647_9_gram347_run8 := by decide +kernel

private theorem box36647_9_gram347_run : box36647_9_gram346_left.bind (run row36647Orientation.signs 11 0x654242656542425142a621a6615221a6619491549564) = box36647_9_gram347_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x654242656542425142a621a6615221a6619491549564 box36647_9_gram347_run0_eq (box36647_9_gram347_run8_eq)

def box36647_9_gram347 : Tree 11 := .close 11 0x654242656542425142a621a6615221a6619491549564
private theorem box36647_9_gram347_checked : box36647_9_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram346_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram347_run (by decide +kernel)

private def box36647_9_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram346_right.bind (run row36647Orientation.signs 7 0x425121a642656194915442a69564))).map Grid.toRows)
private def box36647_9_gram348_run0 : Option (Grid 11) := box36647_9_gram348_run0Rows.map Grid.ofRows
private theorem box36647_9_gram348_run0_eq : (box36647_9_gram346_right.bind (run row36647Orientation.signs 7 0x425121a642656194915442a69564)) = box36647_9_gram348_run0 := by decide +kernel

private theorem box36647_9_gram348_run : box36647_9_gram346_right.bind (run row36647Orientation.signs 7 0x425121a642656194915442a69564) = box36647_9_gram348_run0 :=
  box36647_9_gram348_run0_eq

def box36647_9_gram348 : Tree 11 := .close 7 0x425121a642656194915442a69564
private theorem box36647_9_gram348_checked : box36647_9_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram346_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram348_run (by decide +kernel)

def box36647_9_gram346 : Tree 11 := .split 0 0x0 4 6 (-123071375937893) box36647_9_gram347 box36647_9_gram348
private theorem box36647_9_gram346_checked : box36647_9_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram345_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram346_run box36647_9_gram346_left_eq box36647_9_gram346_right_eq box36647_9_gram347_checked box36647_9_gram348_checked

private def box36647_9_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram345_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram349_run0 : Option (Grid 11) := box36647_9_gram349_run0Rows.map Grid.ofRows
private theorem box36647_9_gram349_run0_eq : (box36647_9_gram345_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram349_run0 := by decide +kernel

private theorem box36647_9_gram349_run : box36647_9_gram345_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram349_run0 :=
  box36647_9_gram349_run0_eq

private def box36647_9_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram349_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram349_left : Option (Grid 11) := box36647_9_gram349_leftRows.map Grid.ofRows
private theorem box36647_9_gram349_left_eq : splitChild? row36647Orientation.signs box36647_9_gram349_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram349_left := by decide +kernel

private def box36647_9_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram349_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram349_right : Option (Grid 11) := box36647_9_gram349_rightRows.map Grid.ofRows
private theorem box36647_9_gram349_right_eq : splitChild? row36647Orientation.signs box36647_9_gram349_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram349_right := by decide +kernel

private theorem box36647_9_gram350_run : box36647_9_gram349_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram349_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram349_left

private def box36647_9_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram349_left 0 0 5 6 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram350_left : Option (Grid 11) := box36647_9_gram350_leftRows.map Grid.ofRows
private theorem box36647_9_gram350_left_eq : splitChild? row36647Orientation.signs box36647_9_gram349_left 0 0 5 6 (123071375937892) false = box36647_9_gram350_left := by decide +kernel

private def box36647_9_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram349_left 0 0 5 6 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram350_right : Option (Grid 11) := box36647_9_gram350_rightRows.map Grid.ofRows
private theorem box36647_9_gram350_right_eq : splitChild? row36647Orientation.signs box36647_9_gram349_left 0 0 5 6 (123071375937892) true = box36647_9_gram350_right := by decide +kernel

private def box36647_9_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram350_left.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a5a465a265))).map Grid.toRows)
private def box36647_9_gram351_run0 : Option (Grid 11) := box36647_9_gram351_run0Rows.map Grid.ofRows
private theorem box36647_9_gram351_run0_eq : (box36647_9_gram350_left.bind (run row36647Orientation.signs 8 0x5264546264526542425142a621a5a465a265)) = box36647_9_gram351_run0 := by decide +kernel

private def box36647_9_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram351_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_9_gram351_run8 : Option (Grid 11) := box36647_9_gram351_run8Rows.map Grid.ofRows
private theorem box36647_9_gram351_run8_eq : (box36647_9_gram351_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_9_gram351_run8 := by decide +kernel

private theorem box36647_9_gram351_run : box36647_9_gram350_left.bind (run row36647Orientation.signs 9 0x5264546264526542425142a621a5a465a265) = box36647_9_gram351_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5264546264526542425142a621a5a465a265 box36647_9_gram351_run0_eq (box36647_9_gram351_run8_eq)

def box36647_9_gram351 : Tree 11 := .close 9 0x5264546264526542425142a621a5a465a265
private theorem box36647_9_gram351_checked : box36647_9_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram350_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram351_run (by decide +kernel)

private def box36647_9_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram350_right.bind (run row36647Orientation.signs 8 0x6542425121a992764265a9649154a452425142a621a5a465a2659564))).map Grid.toRows)
private def box36647_9_gram352_run0 : Option (Grid 11) := box36647_9_gram352_run0Rows.map Grid.ofRows
private theorem box36647_9_gram352_run0_eq : (box36647_9_gram350_right.bind (run row36647Orientation.signs 8 0x6542425121a992764265a9649154a452425142a621a5a465a2659564)) = box36647_9_gram352_run0 := by decide +kernel

private def box36647_9_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram352_run0.bind (run row36647Orientation.signs 6 0x6542425121a992764265a964))).map Grid.toRows)
private def box36647_9_gram352_run8 : Option (Grid 11) := box36647_9_gram352_run8Rows.map Grid.ofRows
private theorem box36647_9_gram352_run8_eq : (box36647_9_gram352_run0.bind (run row36647Orientation.signs 6 0x6542425121a992764265a964)) = box36647_9_gram352_run8 := by decide +kernel

private theorem box36647_9_gram352_run : box36647_9_gram350_right.bind (run row36647Orientation.signs 14 0x6542425121a992764265a9649154a452425142a621a5a465a2659564) = box36647_9_gram352_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x6542425121a992764265a9649154a452425142a621a5a465a2659564 box36647_9_gram352_run0_eq (box36647_9_gram352_run8_eq)

def box36647_9_gram352 : Tree 11 := .close 14 0x6542425121a992764265a9649154a452425142a621a5a465a2659564
private theorem box36647_9_gram352_checked : box36647_9_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram350_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram352_run (by decide +kernel)

def box36647_9_gram350 : Tree 11 := .split 0 0x0 5 6 (123071375937892) box36647_9_gram351 box36647_9_gram352
private theorem box36647_9_gram350_checked : box36647_9_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram349_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram350_run box36647_9_gram350_left_eq box36647_9_gram350_right_eq box36647_9_gram351_checked box36647_9_gram352_checked

private def box36647_9_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram349_right.bind (run row36647Orientation.signs 8 0x425121a5a26542656542426542a6a465))).map Grid.toRows)
private def box36647_9_gram353_run0 : Option (Grid 11) := box36647_9_gram353_run0Rows.map Grid.ofRows
private theorem box36647_9_gram353_run0_eq : (box36647_9_gram349_right.bind (run row36647Orientation.signs 8 0x425121a5a26542656542426542a6a465)) = box36647_9_gram353_run0 := by decide +kernel

private theorem box36647_9_gram353_run : box36647_9_gram349_right.bind (run row36647Orientation.signs 8 0x425121a5a26542656542426542a6a465) = box36647_9_gram353_run0 :=
  box36647_9_gram353_run0_eq

def box36647_9_gram353 : Tree 11 := .close 8 0x425121a5a26542656542426542a6a465
private theorem box36647_9_gram353_checked : box36647_9_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram349_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram353_run (by decide +kernel)

def box36647_9_gram349 : Tree 11 := .split 1 0x4251 4 6 (-123071375937893) box36647_9_gram350 box36647_9_gram353
private theorem box36647_9_gram349_checked : box36647_9_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram345_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram349_run box36647_9_gram349_left_eq box36647_9_gram349_right_eq box36647_9_gram350_checked box36647_9_gram353_checked

def box36647_9_gram345 : Tree 11 := .split 0 0x0 4 5 (72774703502950) box36647_9_gram346 box36647_9_gram349
theorem box36647_9_gram345_checked : box36647_9_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram273_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram345_run box36647_9_gram345_left_eq box36647_9_gram345_right_eq box36647_9_gram346_checked box36647_9_gram349_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
