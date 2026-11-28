module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram446_run : box36647_4_gram312_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram312_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram312_right

private def box36647_4_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram312_right 0 0 5 6 (93839636603959) false).map Grid.toRows)
private def box36647_4_gram446_left : Option (Grid 11) := box36647_4_gram446_leftRows.map Grid.ofRows
private theorem box36647_4_gram446_left_eq : splitChild? row36647Orientation.signs box36647_4_gram312_right 0 0 5 6 (93839636603959) false = box36647_4_gram446_left := by decide +kernel

private def box36647_4_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram312_right 0 0 5 6 (93839636603959) true).map Grid.toRows)
private def box36647_4_gram446_right : Option (Grid 11) := box36647_4_gram446_rightRows.map Grid.ofRows
private theorem box36647_4_gram446_right_eq : splitChild? row36647Orientation.signs box36647_4_gram312_right 0 0 5 6 (93839636603959) true = box36647_4_gram446_right := by decide +kernel

private def box36647_4_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram446_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_4_gram447_run0 : Option (Grid 11) := box36647_4_gram447_run0Rows.map Grid.ofRows
private theorem box36647_4_gram447_run0_eq : (box36647_4_gram446_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_4_gram447_run0 := by decide +kernel

private theorem box36647_4_gram447_run : box36647_4_gram446_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_4_gram447_run0 :=
  box36647_4_gram447_run0_eq

private def box36647_4_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram447_run0 0 0 4 5 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram447_left : Option (Grid 11) := box36647_4_gram447_leftRows.map Grid.ofRows
private theorem box36647_4_gram447_left_eq : splitChild? row36647Orientation.signs box36647_4_gram447_run0 0 0 4 5 (145103347932143) false = box36647_4_gram447_left := by decide +kernel

private def box36647_4_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram447_run0 0 0 4 5 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram447_right : Option (Grid 11) := box36647_4_gram447_rightRows.map Grid.ofRows
private theorem box36647_4_gram447_right_eq : splitChild? row36647Orientation.signs box36647_4_gram447_run0 0 0 4 5 (145103347932143) true = box36647_4_gram447_right := by decide +kernel

private def box36647_4_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram447_left.bind (run row36647Orientation.signs 4 0x425121a661949154))).map Grid.toRows)
private def box36647_4_gram448_run0 : Option (Grid 11) := box36647_4_gram448_run0Rows.map Grid.ofRows
private theorem box36647_4_gram448_run0_eq : (box36647_4_gram447_left.bind (run row36647Orientation.signs 4 0x425121a661949154)) = box36647_4_gram448_run0 := by decide +kernel

private theorem box36647_4_gram448_run : box36647_4_gram447_left.bind (run row36647Orientation.signs 4 0x425121a661949154) = box36647_4_gram448_run0 :=
  box36647_4_gram448_run0_eq

private def box36647_4_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram448_run0 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram448_left : Option (Grid 11) := box36647_4_gram448_leftRows.map Grid.ofRows
private theorem box36647_4_gram448_left_eq : splitChild? row36647Orientation.signs box36647_4_gram448_run0 0 0 4 6 (-42575925275775) false = box36647_4_gram448_left := by decide +kernel

private def box36647_4_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram448_run0 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram448_right : Option (Grid 11) := box36647_4_gram448_rightRows.map Grid.ofRows
private theorem box36647_4_gram448_right_eq : splitChild? row36647Orientation.signs box36647_4_gram448_run0 0 0 4 6 (-42575925275775) true = box36647_4_gram448_right := by decide +kernel

private def box36647_4_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram448_left.bind (run row36647Orientation.signs 3 0xa054a46242a6))).map Grid.toRows)
private def box36647_4_gram449_run0 : Option (Grid 11) := box36647_4_gram449_run0Rows.map Grid.ofRows
private theorem box36647_4_gram449_run0_eq : (box36647_4_gram448_left.bind (run row36647Orientation.signs 3 0xa054a46242a6)) = box36647_4_gram449_run0 := by decide +kernel

private theorem box36647_4_gram449_run : box36647_4_gram448_left.bind (run row36647Orientation.signs 3 0xa054a46242a6) = box36647_4_gram449_run0 :=
  box36647_4_gram449_run0_eq

def box36647_4_gram449 : Tree 11 := .close 3 0xa054a46242a6
private theorem box36647_4_gram449_checked : box36647_4_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram448_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram449_run (by decide +kernel)

private def box36647_4_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram448_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656541))).map Grid.toRows)
private def box36647_4_gram450_run0 : Option (Grid 11) := box36647_4_gram450_run0Rows.map Grid.ofRows
private theorem box36647_4_gram450_run0_eq : (box36647_4_gram448_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656541)) = box36647_4_gram450_run0 := by decide +kernel

private theorem box36647_4_gram450_run : box36647_4_gram448_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656541) = box36647_4_gram450_run0 :=
  box36647_4_gram450_run0_eq

def box36647_4_gram450 : Tree 11 := .close 4 0x42a6a465a2656541
private theorem box36647_4_gram450_checked : box36647_4_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram448_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram450_run (by decide +kernel)

def box36647_4_gram448 : Tree 11 := .split 4 0x425121a661949154 4 6 (-42575925275775) box36647_4_gram449 box36647_4_gram450
private theorem box36647_4_gram448_checked : box36647_4_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram447_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram448_run box36647_4_gram448_left_eq box36647_4_gram448_right_eq box36647_4_gram449_checked box36647_4_gram450_checked

private def box36647_4_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram447_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504142a6a4514051))).map Grid.toRows)
private def box36647_4_gram451_run0 : Option (Grid 11) := box36647_4_gram451_run0Rows.map Grid.ofRows
private theorem box36647_4_gram451_run0_eq : (box36647_4_gram447_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504142a6a4514051)) = box36647_4_gram451_run0 := by decide +kernel

private def box36647_4_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram451_run0.bind (run row36647Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36647_4_gram451_run8 : Option (Grid 11) := box36647_4_gram451_run8Rows.map Grid.ofRows
private theorem box36647_4_gram451_run8_eq : (box36647_4_gram451_run0.bind (run row36647Orientation.signs 2 0x42512150)) = box36647_4_gram451_run8 := by decide +kernel

private theorem box36647_4_gram451_run : box36647_4_gram447_right.bind (run row36647Orientation.signs 10 0x425121505041405150414051504142a6a4514051) = box36647_4_gram451_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x425121505041405150414051504142a6a4514051 box36647_4_gram451_run0_eq (box36647_4_gram451_run8_eq)

private def box36647_4_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram451_run8 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram451_left : Option (Grid 11) := box36647_4_gram451_leftRows.map Grid.ofRows
private theorem box36647_4_gram451_left_eq : splitChild? row36647Orientation.signs box36647_4_gram451_run8 0 0 4 6 (-42575925275775) false = box36647_4_gram451_left := by decide +kernel

private def box36647_4_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram451_run8 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram451_right : Option (Grid 11) := box36647_4_gram451_rightRows.map Grid.ofRows
private theorem box36647_4_gram451_right_eq : splitChild? row36647Orientation.signs box36647_4_gram451_run8 0 0 4 6 (-42575925275775) true = box36647_4_gram451_right := by decide +kernel

private def box36647_4_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram451_left.bind (run row36647Orientation.signs 8 0xa054a46242512150a2645042425121505042425140512150504242a6))).map Grid.toRows)
private def box36647_4_gram452_run0 : Option (Grid 11) := box36647_4_gram452_run0Rows.map Grid.ofRows
private theorem box36647_4_gram452_run0_eq : (box36647_4_gram451_left.bind (run row36647Orientation.signs 8 0xa054a46242512150a2645042425121505042425140512150504242a6)) = box36647_4_gram452_run0 := by decide +kernel

private def box36647_4_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram452_run0.bind (run row36647Orientation.signs 6 0xa054a46242512150a2645042))).map Grid.toRows)
private def box36647_4_gram452_run8 : Option (Grid 11) := box36647_4_gram452_run8Rows.map Grid.ofRows
private theorem box36647_4_gram452_run8_eq : (box36647_4_gram452_run0.bind (run row36647Orientation.signs 6 0xa054a46242512150a2645042)) = box36647_4_gram452_run8 := by decide +kernel

private theorem box36647_4_gram452_run : box36647_4_gram451_left.bind (run row36647Orientation.signs 14 0xa054a46242512150a2645042425121505042425140512150504242a6) = box36647_4_gram452_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa054a46242512150a2645042425121505042425140512150504242a6 box36647_4_gram452_run0_eq (box36647_4_gram452_run8_eq)

def box36647_4_gram452 : Tree 11 := .close 14 0xa054a46242512150a2645042425121505042425140512150504242a6
private theorem box36647_4_gram452_checked : box36647_4_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram451_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram452_run (by decide +kernel)

private def box36647_4_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram451_right.bind (run row36647Orientation.signs 6 0x42a664a5a465a26565a4a462))).map Grid.toRows)
private def box36647_4_gram453_run0 : Option (Grid 11) := box36647_4_gram453_run0Rows.map Grid.ofRows
private theorem box36647_4_gram453_run0_eq : (box36647_4_gram451_right.bind (run row36647Orientation.signs 6 0x42a664a5a465a26565a4a462)) = box36647_4_gram453_run0 := by decide +kernel

private theorem box36647_4_gram453_run : box36647_4_gram451_right.bind (run row36647Orientation.signs 6 0x42a664a5a465a26565a4a462) = box36647_4_gram453_run0 :=
  box36647_4_gram453_run0_eq

def box36647_4_gram453 : Tree 11 := .close 6 0x42a664a5a465a26565a4a462
private theorem box36647_4_gram453_checked : box36647_4_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram451_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram453_run (by decide +kernel)

def box36647_4_gram451 : Tree 11 := .split 10 0x425121505041405150414051504142a6a4514051 4 6 (-42575925275775) box36647_4_gram452 box36647_4_gram453
private theorem box36647_4_gram451_checked : box36647_4_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram447_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram451_run box36647_4_gram451_left_eq box36647_4_gram451_right_eq box36647_4_gram452_checked box36647_4_gram453_checked

def box36647_4_gram447 : Tree 11 := .split 2 0x61a5a265 4 5 (145103347932143) box36647_4_gram448 box36647_4_gram451
private theorem box36647_4_gram447_checked : box36647_4_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram446_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram447_run box36647_4_gram447_left_eq box36647_4_gram447_right_eq box36647_4_gram448_checked box36647_4_gram451_checked

private theorem box36647_4_gram454_run : box36647_4_gram446_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram446_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram446_right

private def box36647_4_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram446_right 0 0 4 5 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram454_left : Option (Grid 11) := box36647_4_gram454_leftRows.map Grid.ofRows
private theorem box36647_4_gram454_left_eq : splitChild? row36647Orientation.signs box36647_4_gram446_right 0 0 4 5 (145103347932143) false = box36647_4_gram454_left := by decide +kernel

private def box36647_4_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram446_right 0 0 4 5 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram454_right : Option (Grid 11) := box36647_4_gram454_rightRows.map Grid.ofRows
private theorem box36647_4_gram454_right_eq : splitChild? row36647Orientation.signs box36647_4_gram446_right 0 0 4 5 (145103347932143) true = box36647_4_gram454_right := by decide +kernel

private theorem box36647_4_gram455_run : box36647_4_gram454_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram454_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram454_left

private def box36647_4_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram454_left 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram455_left : Option (Grid 11) := box36647_4_gram455_leftRows.map Grid.ofRows
private theorem box36647_4_gram455_left_eq : splitChild? row36647Orientation.signs box36647_4_gram454_left 0 0 4 6 (-42575925275775) false = box36647_4_gram455_left := by decide +kernel

private def box36647_4_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram454_left 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram455_right : Option (Grid 11) := box36647_4_gram455_rightRows.map Grid.ofRows
private theorem box36647_4_gram455_right_eq : splitChild? row36647Orientation.signs box36647_4_gram454_left 0 0 4 6 (-42575925275775) true = box36647_4_gram455_right := by decide +kernel

private def box36647_4_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram455_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_4_gram456_run0 : Option (Grid 11) := box36647_4_gram456_run0Rows.map Grid.ofRows
private theorem box36647_4_gram456_run0_eq : (box36647_4_gram455_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_4_gram456_run0 := by decide +kernel

private theorem box36647_4_gram456_run : box36647_4_gram455_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_4_gram456_run0 :=
  box36647_4_gram456_run0_eq

private def box36647_4_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram456_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram456_left : Option (Grid 11) := box36647_4_gram456_leftRows.map Grid.ofRows
private theorem box36647_4_gram456_left_eq : splitChild? row36647Orientation.signs box36647_4_gram456_run0 0 0 5 6 (145103347932143) false = box36647_4_gram456_left := by decide +kernel

private def box36647_4_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram456_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram456_right : Option (Grid 11) := box36647_4_gram456_rightRows.map Grid.ofRows
private theorem box36647_4_gram456_right_eq : splitChild? row36647Orientation.signs box36647_4_gram456_run0 0 0 5 6 (145103347932143) true = box36647_4_gram456_right := by decide +kernel

private def box36647_4_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram456_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a26561949154546264526542425142a621a66194615221a5a265))).map Grid.toRows)
private def box36647_4_gram457_run0 : Option (Grid 11) := box36647_4_gram457_run0Rows.map Grid.ofRows
private theorem box36647_4_gram457_run0_eq : (box36647_4_gram456_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a26561949154546264526542425142a621a66194615221a5a265)) = box36647_4_gram457_run0 := by decide +kernel

private def box36647_4_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram457_run0.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a2656194915454626452))).map Grid.toRows)
private def box36647_4_gram457_run8 : Option (Grid 11) := box36647_4_gram457_run8Rows.map Grid.ofRows
private theorem box36647_4_gram457_run8_eq : (box36647_4_gram457_run0.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a2656194915454626452)) = box36647_4_gram457_run8 := by decide +kernel

private def box36647_4_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram457_run8.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram457_run16 : Option (Grid 11) := box36647_4_gram457_run16Rows.map Grid.ofRows
private theorem box36647_4_gram457_run16_eq : (box36647_4_gram457_run8.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram457_run16 := by decide +kernel

private theorem box36647_4_gram457_run : box36647_4_gram456_left.bind (run row36647Orientation.signs 18 0x6542425142a621a6a465a26561949154546264526542425142a621a66194615221a5a265) = box36647_4_gram457_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6542425142a621a6a465a26561949154546264526542425142a621a66194615221a5a265 box36647_4_gram457_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6542425142a621a6a465a2656194915454626452 box36647_4_gram457_run8_eq (box36647_4_gram457_run16_eq))

def box36647_4_gram457 : Tree 11 := .close 18 0x6542425142a621a6a465a26561949154546264526542425142a621a66194615221a5a265
private theorem box36647_4_gram457_checked : box36647_4_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram456_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram457_run (by decide +kernel)

private def box36647_4_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram456_right.bind (run row36647Orientation.signs 8 0x42514276217621a576946194a2649154715464727462a4526152429776947462425195a64296927621a5a2657652))).map Grid.toRows)
private def box36647_4_gram458_run0 : Option (Grid 11) := box36647_4_gram458_run0Rows.map Grid.ofRows
private theorem box36647_4_gram458_run0_eq : (box36647_4_gram456_right.bind (run row36647Orientation.signs 8 0x42514276217621a576946194a2649154715464727462a4526152429776947462425195a64296927621a5a2657652)) = box36647_4_gram458_run0 := by decide +kernel

private def box36647_4_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram458_run0.bind (run row36647Orientation.signs 8 0x42514276217621a576946194a2649154715464727462a452615242977694))).map Grid.toRows)
private def box36647_4_gram458_run8 : Option (Grid 11) := box36647_4_gram458_run8Rows.map Grid.ofRows
private theorem box36647_4_gram458_run8_eq : (box36647_4_gram458_run0.bind (run row36647Orientation.signs 8 0x42514276217621a576946194a2649154715464727462a452615242977694)) = box36647_4_gram458_run8 := by decide +kernel

private def box36647_4_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram458_run8.bind (run row36647Orientation.signs 7 0x42514276217621a576946194a264))).map Grid.toRows)
private def box36647_4_gram458_run16 : Option (Grid 11) := box36647_4_gram458_run16Rows.map Grid.ofRows
private theorem box36647_4_gram458_run16_eq : (box36647_4_gram458_run8.bind (run row36647Orientation.signs 7 0x42514276217621a576946194a264)) = box36647_4_gram458_run16 := by decide +kernel

private theorem box36647_4_gram458_run : box36647_4_gram456_right.bind (run row36647Orientation.signs 23 0x42514276217621a576946194a2649154715464727462a4526152429776947462425195a64296927621a5a2657652) = box36647_4_gram458_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x42514276217621a576946194a2649154715464727462a4526152429776947462425195a64296927621a5a2657652 box36647_4_gram458_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x42514276217621a576946194a2649154715464727462a452615242977694 box36647_4_gram458_run8_eq (box36647_4_gram458_run16_eq))

def box36647_4_gram458 : Tree 11 := .close 23 0x42514276217621a576946194a2649154715464727462a4526152429776947462425195a64296927621a5a2657652
private theorem box36647_4_gram458_checked : box36647_4_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram456_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram458_run (by decide +kernel)

def box36647_4_gram456 : Tree 11 := .split 2 0x91549564 5 6 (145103347932143) box36647_4_gram457 box36647_4_gram458
private theorem box36647_4_gram456_checked : box36647_4_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram455_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram456_run box36647_4_gram456_left_eq box36647_4_gram456_right_eq box36647_4_gram457_checked box36647_4_gram458_checked

private theorem box36647_4_gram459_run : box36647_4_gram455_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram455_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram455_right

private def box36647_4_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram455_right 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram459_left : Option (Grid 11) := box36647_4_gram459_leftRows.map Grid.ofRows
private theorem box36647_4_gram459_left_eq : splitChild? row36647Orientation.signs box36647_4_gram455_right 0 0 5 6 (145103347932143) false = box36647_4_gram459_left := by decide +kernel

private def box36647_4_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram455_right 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram459_right : Option (Grid 11) := box36647_4_gram459_rightRows.map Grid.ofRows
private theorem box36647_4_gram459_right_eq : splitChild? row36647Orientation.signs box36647_4_gram455_right 0 0 5 6 (145103347932143) true = box36647_4_gram459_right := by decide +kernel

private def box36647_4_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram459_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265))).map Grid.toRows)
private def box36647_4_gram460_run0 : Option (Grid 11) := box36647_4_gram460_run0Rows.map Grid.ofRows
private theorem box36647_4_gram460_run0_eq : (box36647_4_gram459_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265)) = box36647_4_gram460_run0 := by decide +kernel

private theorem box36647_4_gram460_run : box36647_4_gram459_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265) = box36647_4_gram460_run0 :=
  box36647_4_gram460_run0_eq

def box36647_4_gram460 : Tree 11 := .close 5 0x6542425142a621a5a265
private theorem box36647_4_gram460_checked : box36647_4_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram459_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram460_run (by decide +kernel)

private def box36647_4_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram459_right.bind (run row36647Orientation.signs 8 0x4296927676527642425142a621a5a265))).map Grid.toRows)
private def box36647_4_gram461_run0 : Option (Grid 11) := box36647_4_gram461_run0Rows.map Grid.ofRows
private theorem box36647_4_gram461_run0_eq : (box36647_4_gram459_right.bind (run row36647Orientation.signs 8 0x4296927676527642425142a621a5a265)) = box36647_4_gram461_run0 := by decide +kernel

private theorem box36647_4_gram461_run : box36647_4_gram459_right.bind (run row36647Orientation.signs 8 0x4296927676527642425142a621a5a265) = box36647_4_gram461_run0 :=
  box36647_4_gram461_run0_eq

def box36647_4_gram461 : Tree 11 := .close 8 0x4296927676527642425142a621a5a265
private theorem box36647_4_gram461_checked : box36647_4_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram459_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram461_run (by decide +kernel)

def box36647_4_gram459 : Tree 11 := .split 0 0x0 5 6 (145103347932143) box36647_4_gram460 box36647_4_gram461
private theorem box36647_4_gram459_checked : box36647_4_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram455_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram459_run box36647_4_gram459_left_eq box36647_4_gram459_right_eq box36647_4_gram460_checked box36647_4_gram461_checked

def box36647_4_gram455 : Tree 11 := .split 0 0x0 4 6 (-42575925275775) box36647_4_gram456 box36647_4_gram459
private theorem box36647_4_gram455_checked : box36647_4_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram454_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram455_run box36647_4_gram455_left_eq box36647_4_gram455_right_eq box36647_4_gram456_checked box36647_4_gram459_checked

private def box36647_4_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram454_right.bind (run row36647Orientation.signs 8 0x2150915442515041215040519541504140515041a45140515041))).map Grid.toRows)
private def box36647_4_gram462_run0 : Option (Grid 11) := box36647_4_gram462_run0Rows.map Grid.ofRows
private theorem box36647_4_gram462_run0_eq : (box36647_4_gram454_right.bind (run row36647Orientation.signs 8 0x2150915442515041215040519541504140515041a45140515041)) = box36647_4_gram462_run0 := by decide +kernel

private def box36647_4_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram462_run0.bind (run row36647Orientation.signs 5 0x21509154425150412150))).map Grid.toRows)
private def box36647_4_gram462_run8 : Option (Grid 11) := box36647_4_gram462_run8Rows.map Grid.ofRows
private theorem box36647_4_gram462_run8_eq : (box36647_4_gram462_run0.bind (run row36647Orientation.signs 5 0x21509154425150412150)) = box36647_4_gram462_run8 := by decide +kernel

private theorem box36647_4_gram462_run : box36647_4_gram454_right.bind (run row36647Orientation.signs 13 0x2150915442515041215040519541504140515041a45140515041) = box36647_4_gram462_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x2150915442515041215040519541504140515041a45140515041 box36647_4_gram462_run0_eq (box36647_4_gram462_run8_eq)

private def box36647_4_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram462_run8 0 0 4 6 (-42575925275775) false).map Grid.toRows)
private def box36647_4_gram462_left : Option (Grid 11) := box36647_4_gram462_leftRows.map Grid.ofRows
private theorem box36647_4_gram462_left_eq : splitChild? row36647Orientation.signs box36647_4_gram462_run8 0 0 4 6 (-42575925275775) false = box36647_4_gram462_left := by decide +kernel

private def box36647_4_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram462_run8 0 0 4 6 (-42575925275775) true).map Grid.toRows)
private def box36647_4_gram462_right : Option (Grid 11) := box36647_4_gram462_rightRows.map Grid.ofRows
private theorem box36647_4_gram462_right_eq : splitChild? row36647Orientation.signs box36647_4_gram462_run8 0 0 4 6 (-42575925275775) true = box36647_4_gram462_right := by decide +kernel

private def box36647_4_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram462_left.bind (run row36647Orientation.signs 2 0x6194a964))).map Grid.toRows)
private def box36647_4_gram463_run0 : Option (Grid 11) := box36647_4_gram463_run0Rows.map Grid.ofRows
private theorem box36647_4_gram463_run0_eq : (box36647_4_gram462_left.bind (run row36647Orientation.signs 2 0x6194a964)) = box36647_4_gram463_run0 := by decide +kernel

private theorem box36647_4_gram463_run : box36647_4_gram462_left.bind (run row36647Orientation.signs 2 0x6194a964) = box36647_4_gram463_run0 :=
  box36647_4_gram463_run0_eq

private def box36647_4_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram463_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram463_left : Option (Grid 11) := box36647_4_gram463_leftRows.map Grid.ofRows
private theorem box36647_4_gram463_left_eq : splitChild? row36647Orientation.signs box36647_4_gram463_run0 0 0 5 6 (145103347932143) false = box36647_4_gram463_left := by decide +kernel

private def box36647_4_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram463_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram463_right : Option (Grid 11) := box36647_4_gram463_rightRows.map Grid.ofRows
private theorem box36647_4_gram463_right_eq : splitChild? row36647Orientation.signs box36647_4_gram463_run0 0 0 5 6 (145103347932143) true = box36647_4_gram463_right := by decide +kernel

private def box36647_4_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram463_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_4_gram464_run0 : Option (Grid 11) := box36647_4_gram464_run0Rows.map Grid.ofRows
private theorem box36647_4_gram464_run0_eq : (box36647_4_gram463_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_4_gram464_run0 := by decide +kernel

private theorem box36647_4_gram464_run : box36647_4_gram463_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_4_gram464_run0 :=
  box36647_4_gram464_run0_eq

private def box36647_4_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram464_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram464_left : Option (Grid 11) := box36647_4_gram464_leftRows.map Grid.ofRows
private theorem box36647_4_gram464_left_eq : splitChild? row36647Orientation.signs box36647_4_gram464_run0 0 0 4 5 (170735203596235) false = box36647_4_gram464_left := by decide +kernel

private def box36647_4_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram464_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram464_right : Option (Grid 11) := box36647_4_gram464_rightRows.map Grid.ofRows
private theorem box36647_4_gram464_right_eq : splitChild? row36647Orientation.signs box36647_4_gram464_run0 0 0 4 5 (170735203596235) true = box36647_4_gram464_right := by decide +kernel

private def box36647_4_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram464_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a462645265424251))).map Grid.toRows)
private def box36647_4_gram465_run0 : Option (Grid 11) := box36647_4_gram465_run0Rows.map Grid.ofRows
private theorem box36647_4_gram465_run0_eq : (box36647_4_gram464_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a462645265424251)) = box36647_4_gram465_run0 := by decide +kernel

private theorem box36647_4_gram465_run : box36647_4_gram464_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a462645265424251) = box36647_4_gram465_run0 :=
  box36647_4_gram465_run0_eq

def box36647_4_gram465 : Tree 11 := .close 8 0x61a46194a1649154a462645265424251
private theorem box36647_4_gram465_checked : box36647_4_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram464_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram465_run (by decide +kernel)

private def box36647_4_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram464_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_4_gram466_run0 : Option (Grid 11) := box36647_4_gram466_run0Rows.map Grid.ofRows
private theorem box36647_4_gram466_run0_eq : (box36647_4_gram464_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_4_gram466_run0 := by decide +kernel

private theorem box36647_4_gram466_run : box36647_4_gram464_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_4_gram466_run0 :=
  box36647_4_gram466_run0_eq

def box36647_4_gram466 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_4_gram466_checked : box36647_4_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram464_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram466_run (by decide +kernel)

def box36647_4_gram464 : Tree 11 := .split 3 0x42a6a2656152 4 5 (170735203596235) box36647_4_gram465 box36647_4_gram466
private theorem box36647_4_gram464_checked : box36647_4_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram463_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram464_run box36647_4_gram464_left_eq box36647_4_gram464_right_eq box36647_4_gram465_checked box36647_4_gram466_checked

private def box36647_4_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram463_right.bind (run row36647Orientation.signs 8 0x42767451429692a191a49154954195a69276a265915495627652))).map Grid.toRows)
private def box36647_4_gram467_run0 : Option (Grid 11) := box36647_4_gram467_run0Rows.map Grid.ofRows
private theorem box36647_4_gram467_run0_eq : (box36647_4_gram463_right.bind (run row36647Orientation.signs 8 0x42767451429692a191a49154954195a69276a265915495627652)) = box36647_4_gram467_run0 := by decide +kernel

private def box36647_4_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram467_run0.bind (run row36647Orientation.signs 5 0x42767451429692a191a4))).map Grid.toRows)
private def box36647_4_gram467_run8 : Option (Grid 11) := box36647_4_gram467_run8Rows.map Grid.ofRows
private theorem box36647_4_gram467_run8_eq : (box36647_4_gram467_run0.bind (run row36647Orientation.signs 5 0x42767451429692a191a4)) = box36647_4_gram467_run8 := by decide +kernel

private theorem box36647_4_gram467_run : box36647_4_gram463_right.bind (run row36647Orientation.signs 13 0x42767451429692a191a49154954195a69276a265915495627652) = box36647_4_gram467_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42767451429692a191a49154954195a69276a265915495627652 box36647_4_gram467_run0_eq (box36647_4_gram467_run8_eq)

private def box36647_4_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram467_run8 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram467_left : Option (Grid 11) := box36647_4_gram467_leftRows.map Grid.ofRows
private theorem box36647_4_gram467_left_eq : splitChild? row36647Orientation.signs box36647_4_gram467_run8 0 0 4 5 (170735203596235) false = box36647_4_gram467_left := by decide +kernel

private def box36647_4_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram467_run8 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram467_right : Option (Grid 11) := box36647_4_gram467_rightRows.map Grid.ofRows
private theorem box36647_4_gram467_right_eq : splitChild? row36647Orientation.signs box36647_4_gram467_run8 0 0 4 5 (170735203596235) true = box36647_4_gram467_right := by decide +kernel

private def box36647_4_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram467_left.bind (run row36647Orientation.signs 8 0x76424251427621a47694a2647462a4524251))).map Grid.toRows)
private def box36647_4_gram468_run0 : Option (Grid 11) := box36647_4_gram468_run0Rows.map Grid.ofRows
private theorem box36647_4_gram468_run0_eq : (box36647_4_gram467_left.bind (run row36647Orientation.signs 8 0x76424251427621a47694a2647462a4524251)) = box36647_4_gram468_run0 := by decide +kernel

private def box36647_4_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram468_run0.bind (run row36647Orientation.signs 1 0x7642))).map Grid.toRows)
private def box36647_4_gram468_run8 : Option (Grid 11) := box36647_4_gram468_run8Rows.map Grid.ofRows
private theorem box36647_4_gram468_run8_eq : (box36647_4_gram468_run0.bind (run row36647Orientation.signs 1 0x7642)) = box36647_4_gram468_run8 := by decide +kernel

private theorem box36647_4_gram468_run : box36647_4_gram467_left.bind (run row36647Orientation.signs 9 0x76424251427621a47694a2647462a4524251) = box36647_4_gram468_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x76424251427621a47694a2647462a4524251 box36647_4_gram468_run0_eq (box36647_4_gram468_run8_eq)

def box36647_4_gram468 : Tree 11 := .close 9 0x76424251427621a47694a2647462a4524251
private theorem box36647_4_gram468_checked : box36647_4_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram467_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram468_run (by decide +kernel)

private def box36647_4_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram467_right.bind (run row36647Orientation.signs 5 0x42a5a26442a121a4a451))).map Grid.toRows)
private def box36647_4_gram469_run0 : Option (Grid 11) := box36647_4_gram469_run0Rows.map Grid.ofRows
private theorem box36647_4_gram469_run0_eq : (box36647_4_gram467_right.bind (run row36647Orientation.signs 5 0x42a5a26442a121a4a451)) = box36647_4_gram469_run0 := by decide +kernel

private theorem box36647_4_gram469_run : box36647_4_gram467_right.bind (run row36647Orientation.signs 5 0x42a5a26442a121a4a451) = box36647_4_gram469_run0 :=
  box36647_4_gram469_run0_eq

def box36647_4_gram469 : Tree 11 := .close 5 0x42a5a26442a121a4a451
private theorem box36647_4_gram469_checked : box36647_4_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram467_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram469_run (by decide +kernel)

def box36647_4_gram467 : Tree 11 := .split 13 0x42767451429692a191a49154954195a69276a265915495627652 4 5 (170735203596235) box36647_4_gram468 box36647_4_gram469
private theorem box36647_4_gram467_checked : box36647_4_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram463_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram467_run box36647_4_gram467_left_eq box36647_4_gram467_right_eq box36647_4_gram468_checked box36647_4_gram469_checked

def box36647_4_gram463 : Tree 11 := .split 2 0x6194a964 5 6 (145103347932143) box36647_4_gram464 box36647_4_gram467
private theorem box36647_4_gram463_checked : box36647_4_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram462_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram463_run box36647_4_gram463_left_eq box36647_4_gram463_right_eq box36647_4_gram464_checked box36647_4_gram467_checked

private def box36647_4_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram462_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_4_gram470_run0 : Option (Grid 11) := box36647_4_gram470_run0Rows.map Grid.ofRows
private theorem box36647_4_gram470_run0_eq : (box36647_4_gram462_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_4_gram470_run0 := by decide +kernel

private theorem box36647_4_gram470_run : box36647_4_gram462_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_4_gram470_run0 :=
  box36647_4_gram470_run0_eq

private def box36647_4_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram470_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram470_left : Option (Grid 11) := box36647_4_gram470_leftRows.map Grid.ofRows
private theorem box36647_4_gram470_left_eq : splitChild? row36647Orientation.signs box36647_4_gram470_run0 0 0 5 6 (145103347932143) false = box36647_4_gram470_left := by decide +kernel

private def box36647_4_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram470_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram470_right : Option (Grid 11) := box36647_4_gram470_rightRows.map Grid.ofRows
private theorem box36647_4_gram470_right_eq : splitChild? row36647Orientation.signs box36647_4_gram470_run0 0 0 5 6 (145103347932143) true = box36647_4_gram470_right := by decide +kernel

private def box36647_4_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram470_left.bind (run row36647Orientation.signs 8 0x654254a1a461425142a621a6a26561a46152))).map Grid.toRows)
private def box36647_4_gram471_run0 : Option (Grid 11) := box36647_4_gram471_run0Rows.map Grid.ofRows
private theorem box36647_4_gram471_run0_eq : (box36647_4_gram470_left.bind (run row36647Orientation.signs 8 0x654254a1a461425142a621a6a26561a46152)) = box36647_4_gram471_run0 := by decide +kernel

private def box36647_4_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram471_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_4_gram471_run8 : Option (Grid 11) := box36647_4_gram471_run8Rows.map Grid.ofRows
private theorem box36647_4_gram471_run8_eq : (box36647_4_gram471_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_4_gram471_run8 := by decide +kernel

private theorem box36647_4_gram471_run : box36647_4_gram470_left.bind (run row36647Orientation.signs 9 0x654254a1a461425142a621a6a26561a46152) = box36647_4_gram471_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654254a1a461425142a621a6a26561a46152 box36647_4_gram471_run0_eq (box36647_4_gram471_run8_eq)

def box36647_4_gram471 : Tree 11 := .close 9 0x654254a1a461425142a621a6a26561a46152
private theorem box36647_4_gram471_checked : box36647_4_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram470_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram471_run (by decide +kernel)

private def box36647_4_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram470_right.bind (run row36647Orientation.signs 8 0x76527642654242a1427642a521a4a26442a6a2657652))).map Grid.toRows)
private def box36647_4_gram472_run0 : Option (Grid 11) := box36647_4_gram472_run0Rows.map Grid.ofRows
private theorem box36647_4_gram472_run0_eq : (box36647_4_gram470_right.bind (run row36647Orientation.signs 8 0x76527642654242a1427642a521a4a26442a6a2657652)) = box36647_4_gram472_run0 := by decide +kernel

private def box36647_4_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram472_run0.bind (run row36647Orientation.signs 3 0x765276426542))).map Grid.toRows)
private def box36647_4_gram472_run8 : Option (Grid 11) := box36647_4_gram472_run8Rows.map Grid.ofRows
private theorem box36647_4_gram472_run8_eq : (box36647_4_gram472_run0.bind (run row36647Orientation.signs 3 0x765276426542)) = box36647_4_gram472_run8 := by decide +kernel

private theorem box36647_4_gram472_run : box36647_4_gram470_right.bind (run row36647Orientation.signs 11 0x76527642654242a1427642a521a4a26442a6a2657652) = box36647_4_gram472_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x76527642654242a1427642a521a4a26442a6a2657652 box36647_4_gram472_run0_eq (box36647_4_gram472_run8_eq)

def box36647_4_gram472 : Tree 11 := .close 11 0x76527642654242a1427642a521a4a26442a6a2657652
private theorem box36647_4_gram472_checked : box36647_4_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram470_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram472_run (by decide +kernel)

def box36647_4_gram470 : Tree 11 := .split 3 0x619491549564 5 6 (145103347932143) box36647_4_gram471 box36647_4_gram472
private theorem box36647_4_gram470_checked : box36647_4_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram462_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram470_run box36647_4_gram470_left_eq box36647_4_gram470_right_eq box36647_4_gram471_checked box36647_4_gram472_checked

def box36647_4_gram462 : Tree 11 := .split 13 0x2150915442515041215040519541504140515041a45140515041 4 6 (-42575925275775) box36647_4_gram463 box36647_4_gram470
private theorem box36647_4_gram462_checked : box36647_4_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram454_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram462_run box36647_4_gram462_left_eq box36647_4_gram462_right_eq box36647_4_gram463_checked box36647_4_gram470_checked

def box36647_4_gram454 : Tree 11 := .split 0 0x0 4 5 (145103347932143) box36647_4_gram455 box36647_4_gram462
private theorem box36647_4_gram454_checked : box36647_4_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram446_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram454_run box36647_4_gram454_left_eq box36647_4_gram454_right_eq box36647_4_gram455_checked box36647_4_gram462_checked

def box36647_4_gram446 : Tree 11 := .split 0 0x0 5 6 (93839636603959) box36647_4_gram447 box36647_4_gram454
theorem box36647_4_gram446_checked : box36647_4_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram312_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram446_run box36647_4_gram446_left_eq box36647_4_gram446_right_eq box36647_4_gram447_checked box36647_4_gram454_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
