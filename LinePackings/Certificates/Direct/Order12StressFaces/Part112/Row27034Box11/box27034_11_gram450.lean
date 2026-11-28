module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram382_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_11_gram450_run0 : Option (Grid 12) := box27034_11_gram450_run0Rows.map Grid.ofRows
private theorem box27034_11_gram450_run0_eq : (box27034_11_gram382_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_11_gram450_run0 := by decide +kernel

private theorem box27034_11_gram450_run : box27034_11_gram382_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_11_gram450_run0 :=
  box27034_11_gram450_run0_eq

private def box27034_11_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram450_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box27034_11_gram450_left : Option (Grid 12) := box27034_11_gram450_leftRows.map Grid.ofRows
private theorem box27034_11_gram450_left_eq : splitChild? row27034Orientation.signs box27034_11_gram450_run0 0 0 4 6 (-116858542213403) false = box27034_11_gram450_left := by decide +kernel

private def box27034_11_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram450_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box27034_11_gram450_right : Option (Grid 12) := box27034_11_gram450_rightRows.map Grid.ofRows
private theorem box27034_11_gram450_right_eq : splitChild? row27034Orientation.signs box27034_11_gram450_run0 0 0 4 6 (-116858542213403) true = box27034_11_gram450_right := by decide +kernel

private def box27034_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram450_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_11_gram451_run0 : Option (Grid 12) := box27034_11_gram451_run0Rows.map Grid.ofRows
private theorem box27034_11_gram451_run0_eq : (box27034_11_gram450_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_11_gram451_run0 := by decide +kernel

private theorem box27034_11_gram451_run : box27034_11_gram450_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_11_gram451_run0 :=
  box27034_11_gram451_run0_eq

private def box27034_11_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram451_run0 0 0 0 11 (161436592998150) false).map Grid.toRows)
private def box27034_11_gram451_left : Option (Grid 12) := box27034_11_gram451_leftRows.map Grid.ofRows
private theorem box27034_11_gram451_left_eq : splitChild? row27034Orientation.signs box27034_11_gram451_run0 0 0 0 11 (161436592998150) false = box27034_11_gram451_left := by decide +kernel

private def box27034_11_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram451_run0 0 0 0 11 (161436592998150) true).map Grid.toRows)
private def box27034_11_gram451_right : Option (Grid 12) := box27034_11_gram451_rightRows.map Grid.ofRows
private theorem box27034_11_gram451_right_eq : splitChild? row27034Orientation.signs box27034_11_gram451_run0 0 0 0 11 (161436592998150) true = box27034_11_gram451_right := by decide +kernel

private theorem box27034_11_gram452_run : box27034_11_gram451_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram451_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram451_left

private def box27034_11_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram451_left 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram452_left : Option (Grid 12) := box27034_11_gram452_leftRows.map Grid.ofRows
private theorem box27034_11_gram452_left_eq : splitChild? row27034Orientation.signs box27034_11_gram451_left 0 0 0 6 (162539828117554) false = box27034_11_gram452_left := by decide +kernel

private def box27034_11_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram451_left 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram452_right : Option (Grid 12) := box27034_11_gram452_rightRows.map Grid.ofRows
private theorem box27034_11_gram452_right_eq : splitChild? row27034Orientation.signs box27034_11_gram451_left 0 0 0 6 (162539828117554) true = box27034_11_gram452_right := by decide +kernel

private theorem box27034_11_gram453_run : box27034_11_gram452_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram452_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram452_left

private def box27034_11_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram452_left 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram453_left : Option (Grid 12) := box27034_11_gram453_leftRows.map Grid.ofRows
private theorem box27034_11_gram453_left_eq : splitChild? row27034Orientation.signs box27034_11_gram452_left 0 0 4 6 (-162539828117555) false = box27034_11_gram453_left := by decide +kernel

private def box27034_11_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram452_left 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram453_right : Option (Grid 12) := box27034_11_gram453_rightRows.map Grid.ofRows
private theorem box27034_11_gram453_right_eq : splitChild? row27034Orientation.signs box27034_11_gram452_left 0 0 4 6 (-162539828117555) true = box27034_11_gram453_right := by decide +kernel

private def box27034_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram453_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_11_gram454_run0 : Option (Grid 12) := box27034_11_gram454_run0Rows.map Grid.ofRows
private theorem box27034_11_gram454_run0_eq : (box27034_11_gram453_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_11_gram454_run0 := by decide +kernel

private theorem box27034_11_gram454_run : box27034_11_gram453_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_11_gram454_run0 :=
  box27034_11_gram454_run0_eq

private def box27034_11_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram454_run0 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram454_left : Option (Grid 12) := box27034_11_gram454_leftRows.map Grid.ofRows
private theorem box27034_11_gram454_left_eq : splitChild? row27034Orientation.signs box27034_11_gram454_run0 0 0 0 11 (138044332486371) false = box27034_11_gram454_left := by decide +kernel

private def box27034_11_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram454_run0 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram454_right : Option (Grid 12) := box27034_11_gram454_rightRows.map Grid.ofRows
private theorem box27034_11_gram454_right_eq : splitChild? row27034Orientation.signs box27034_11_gram454_run0 0 0 0 11 (138044332486371) true = box27034_11_gram454_right := by decide +kernel

private def box27034_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram454_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310))).map Grid.toRows)
private def box27034_11_gram455_run0 : Option (Grid 12) := box27034_11_gram455_run0Rows.map Grid.ofRows
private theorem box27034_11_gram455_run0_eq : (box27034_11_gram454_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310)) = box27034_11_gram455_run0 := by decide +kernel

private theorem box27034_11_gram455_run : box27034_11_gram454_left.bind (run row27034Orientation.signs 5 0x321021b0b260b140b310) = box27034_11_gram455_run0 :=
  box27034_11_gram455_run0_eq

private def box27034_11_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram455_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram455_left : Option (Grid 12) := box27034_11_gram455_leftRows.map Grid.ofRows
private theorem box27034_11_gram455_left_eq : splitChild? row27034Orientation.signs box27034_11_gram455_run0 0 0 0 6 (139699185165478) false = box27034_11_gram455_left := by decide +kernel

private def box27034_11_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram455_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram455_right : Option (Grid 12) := box27034_11_gram455_rightRows.map Grid.ofRows
private theorem box27034_11_gram455_right_eq : splitChild? row27034Orientation.signs box27034_11_gram455_run0 0 0 0 6 (139699185165478) true = box27034_11_gram455_right := by decide +kernel

private def box27034_11_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram455_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210429621b0b1209364b2606340))).map Grid.toRows)
private def box27034_11_gram456_run0 : Option (Grid 12) := box27034_11_gram456_run0Rows.map Grid.ofRows
private theorem box27034_11_gram456_run0_eq : (box27034_11_gram455_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210429621b0b1209364b2606340)) = box27034_11_gram456_run0 := by decide +kernel

private theorem box27034_11_gram456_run : box27034_11_gram455_left.bind (run row27034Orientation.signs 12 0x429692b3b9634231b3103210429621b0b1209364b2606340) = box27034_11_gram456_run0 :=
  box27034_11_gram456_run0_eq

private def box27034_11_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram456_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram456_left : Option (Grid 12) := box27034_11_gram456_leftRows.map Grid.ofRows
private theorem box27034_11_gram456_left_eq : splitChild? row27034Orientation.signs box27034_11_gram456_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram456_left := by decide +kernel

private def box27034_11_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram456_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram456_right : Option (Grid 12) := box27034_11_gram456_rightRows.map Grid.ofRows
private theorem box27034_11_gram456_right_eq : splitChild? row27034Orientation.signs box27034_11_gram456_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram456_right := by decide +kernel

private def box27034_11_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram456_left.bind (run row27034Orientation.signs 12 0x3240429692b4b46332412140b4964296639492b3b9636340))).map Grid.toRows)
private def box27034_11_gram457_run0 : Option (Grid 12) := box27034_11_gram457_run0Rows.map Grid.ofRows
private theorem box27034_11_gram457_run0_eq : (box27034_11_gram456_left.bind (run row27034Orientation.signs 12 0x3240429692b4b46332412140b4964296639492b3b9636340)) = box27034_11_gram457_run0 := by decide +kernel

private theorem box27034_11_gram457_run : box27034_11_gram456_left.bind (run row27034Orientation.signs 12 0x3240429692b4b46332412140b4964296639492b3b9636340) = box27034_11_gram457_run0 :=
  box27034_11_gram457_run0_eq

def box27034_11_gram457 : Tree 12 := .close 12 0x3240429692b4b46332412140b4964296639492b3b9636340
private theorem box27034_11_gram457_checked : box27034_11_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram456_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram457_run (by decide +kernel)

private def box27034_11_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram456_right.bind (run row27034Orientation.signs 5 0x429692b4b46342606340))).map Grid.toRows)
private def box27034_11_gram458_run0 : Option (Grid 12) := box27034_11_gram458_run0Rows.map Grid.ofRows
private theorem box27034_11_gram458_run0_eq : (box27034_11_gram456_right.bind (run row27034Orientation.signs 5 0x429692b4b46342606340)) = box27034_11_gram458_run0 := by decide +kernel

private theorem box27034_11_gram458_run : box27034_11_gram456_right.bind (run row27034Orientation.signs 5 0x429692b4b46342606340) = box27034_11_gram458_run0 :=
  box27034_11_gram458_run0_eq

def box27034_11_gram458 : Tree 12 := .close 5 0x429692b4b46342606340
private theorem box27034_11_gram458_checked : box27034_11_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram456_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram458_run (by decide +kernel)

def box27034_11_gram456 : Tree 12 := .split 12 0x429692b3b9634231b3103210429621b0b1209364b2606340 4 6 (-185380471069631) box27034_11_gram457 box27034_11_gram458
private theorem box27034_11_gram456_checked : box27034_11_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram455_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram456_run box27034_11_gram456_left_eq box27034_11_gram456_right_eq box27034_11_gram457_checked box27034_11_gram458_checked

private def box27034_11_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram455_right.bind (run row27034Orientation.signs 29 0x304242313240214042303210429692b4324142312140429692b4b963423121b0b120b410b31032104296936492b3b96321b0b260b16063406120))).map Grid.toRows)
private def box27034_11_gram459_run0 : Option (Grid 12) := box27034_11_gram459_run0Rows.map Grid.ofRows
private theorem box27034_11_gram459_run0_eq : (box27034_11_gram455_right.bind (run row27034Orientation.signs 29 0x304242313240214042303210429692b4324142312140429692b4b963423121b0b120b410b31032104296936492b3b96321b0b260b16063406120)) = box27034_11_gram459_run0 := by decide +kernel

private theorem box27034_11_gram459_run : box27034_11_gram455_right.bind (run row27034Orientation.signs 29 0x304242313240214042303210429692b4324142312140429692b4b963423121b0b120b410b31032104296936492b3b96321b0b260b16063406120) = box27034_11_gram459_run0 :=
  box27034_11_gram459_run0_eq

def box27034_11_gram459 : Tree 12 := .close 29 0x304242313240214042303210429692b4324142312140429692b4b963423121b0b120b410b31032104296936492b3b96321b0b260b16063406120
private theorem box27034_11_gram459_checked : box27034_11_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram455_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram459_run (by decide +kernel)

def box27034_11_gram455 : Tree 12 := .split 5 0x321021b0b260b140b310 0 6 (139699185165478) box27034_11_gram456 box27034_11_gram459
private theorem box27034_11_gram455_checked : box27034_11_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram454_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram455_run box27034_11_gram455_left_eq box27034_11_gram455_right_eq box27034_11_gram456_checked box27034_11_gram459_checked

private def box27034_11_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram454_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130))).map Grid.toRows)
private def box27034_11_gram460_run0 : Option (Grid 12) := box27034_11_gram460_run0Rows.map Grid.ofRows
private theorem box27034_11_gram460_run0_eq : (box27034_11_gram454_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130)) = box27034_11_gram460_run0 := by decide +kernel

private theorem box27034_11_gram460_run : box27034_11_gram454_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130) = box27034_11_gram460_run0 :=
  box27034_11_gram460_run0_eq

private def box27034_11_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram460_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram460_left : Option (Grid 12) := box27034_11_gram460_leftRows.map Grid.ofRows
private theorem box27034_11_gram460_left_eq : splitChild? row27034Orientation.signs box27034_11_gram460_run0 0 0 0 6 (139699185165478) false = box27034_11_gram460_left := by decide +kernel

private def box27034_11_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram460_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram460_right : Option (Grid 12) := box27034_11_gram460_rightRows.map Grid.ofRows
private theorem box27034_11_gram460_right_eq : splitChild? row27034Orientation.signs box27034_11_gram460_run0 0 0 0 6 (139699185165478) true = box27034_11_gram460_right := by decide +kernel

private def box27034_11_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram460_left.bind (run row27034Orientation.signs 32 0x403242313240214042303210429692b3b963324121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340))).map Grid.toRows)
private def box27034_11_gram461_run0 : Option (Grid 12) := box27034_11_gram461_run0Rows.map Grid.ofRows
private theorem box27034_11_gram461_run0_eq : (box27034_11_gram460_left.bind (run row27034Orientation.signs 32 0x403242313240214042303210429692b3b963324121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340)) = box27034_11_gram461_run0 := by decide +kernel

private def box27034_11_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram461_run0.bind (run row27034Orientation.signs 2 0x40324231))).map Grid.toRows)
private def box27034_11_gram461_run32 : Option (Grid 12) := box27034_11_gram461_run32Rows.map Grid.ofRows
private theorem box27034_11_gram461_run32_eq : (box27034_11_gram461_run0.bind (run row27034Orientation.signs 2 0x40324231)) = box27034_11_gram461_run32 := by decide +kernel

private theorem box27034_11_gram461_run : box27034_11_gram460_left.bind (run row27034Orientation.signs 34 0x403242313240214042303210429692b3b963324121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340) = box27034_11_gram461_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0x403242313240214042303210429692b3b963324121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340 box27034_11_gram461_run0_eq (box27034_11_gram461_run32_eq)

def box27034_11_gram461 : Tree 12 := .close 34 0x403242313240214042303210429692b3b963324121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340
private theorem box27034_11_gram461_checked : box27034_11_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram460_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram461_run (by decide +kernel)

private def box27034_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram460_right.bind (run row27034Orientation.signs 24 0x319491626132324021403210429692b43241423121404230b4103210429692b3b963423132b021b0b260b16063406120))).map Grid.toRows)
private def box27034_11_gram462_run0 : Option (Grid 12) := box27034_11_gram462_run0Rows.map Grid.ofRows
private theorem box27034_11_gram462_run0_eq : (box27034_11_gram460_right.bind (run row27034Orientation.signs 24 0x319491626132324021403210429692b43241423121404230b4103210429692b3b963423132b021b0b260b16063406120)) = box27034_11_gram462_run0 := by decide +kernel

private theorem box27034_11_gram462_run : box27034_11_gram460_right.bind (run row27034Orientation.signs 24 0x319491626132324021403210429692b43241423121404230b4103210429692b3b963423132b021b0b260b16063406120) = box27034_11_gram462_run0 :=
  box27034_11_gram462_run0_eq

def box27034_11_gram462 : Tree 12 := .close 24 0x319491626132324021403210429692b43241423121404230b4103210429692b3b963423132b021b0b260b16063406120
private theorem box27034_11_gram462_checked : box27034_11_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram460_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram462_run (by decide +kernel)

def box27034_11_gram460 : Tree 12 := .split 8 0x4296b310321021b0b120b210b260b130 0 6 (139699185165478) box27034_11_gram461 box27034_11_gram462
private theorem box27034_11_gram460_checked : box27034_11_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram454_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram460_run box27034_11_gram460_left_eq box27034_11_gram460_right_eq box27034_11_gram461_checked box27034_11_gram462_checked

def box27034_11_gram454 : Tree 12 := .split 4 0x9364b49663946340 0 11 (138044332486371) box27034_11_gram455 box27034_11_gram460
private theorem box27034_11_gram454_checked : box27034_11_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram453_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram454_run box27034_11_gram454_left_eq box27034_11_gram454_right_eq box27034_11_gram455_checked box27034_11_gram460_checked

private theorem box27034_11_gram463_run : box27034_11_gram453_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram453_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram453_right

private def box27034_11_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram453_right 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram463_left : Option (Grid 12) := box27034_11_gram463_leftRows.map Grid.ofRows
private theorem box27034_11_gram463_left_eq : splitChild? row27034Orientation.signs box27034_11_gram453_right 0 0 0 11 (138044332486371) false = box27034_11_gram463_left := by decide +kernel

private def box27034_11_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram453_right 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram463_right : Option (Grid 12) := box27034_11_gram463_rightRows.map Grid.ofRows
private theorem box27034_11_gram463_right_eq : splitChild? row27034Orientation.signs box27034_11_gram453_right 0 0 0 11 (138044332486371) true = box27034_11_gram463_right := by decide +kernel

private def box27034_11_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram463_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130))).map Grid.toRows)
private def box27034_11_gram464_run0 : Option (Grid 12) := box27034_11_gram464_run0Rows.map Grid.ofRows
private theorem box27034_11_gram464_run0_eq : (box27034_11_gram463_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130)) = box27034_11_gram464_run0 := by decide +kernel

private theorem box27034_11_gram464_run : box27034_11_gram463_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130) = box27034_11_gram464_run0 :=
  box27034_11_gram464_run0_eq

private def box27034_11_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram464_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram464_left : Option (Grid 12) := box27034_11_gram464_leftRows.map Grid.ofRows
private theorem box27034_11_gram464_left_eq : splitChild? row27034Orientation.signs box27034_11_gram464_run0 0 0 0 6 (139699185165478) false = box27034_11_gram464_left := by decide +kernel

private def box27034_11_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram464_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram464_right : Option (Grid 12) := box27034_11_gram464_rightRows.map Grid.ofRows
private theorem box27034_11_gram464_right_eq : splitChild? row27034Orientation.signs box27034_11_gram464_run0 0 0 0 6 (139699185165478) true = box27034_11_gram464_right := by decide +kernel

private def box27034_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram464_left.bind (run row27034Orientation.signs 3 0x631061b0b260))).map Grid.toRows)
private def box27034_11_gram465_run0 : Option (Grid 12) := box27034_11_gram465_run0Rows.map Grid.ofRows
private theorem box27034_11_gram465_run0_eq : (box27034_11_gram464_left.bind (run row27034Orientation.signs 3 0x631061b0b260)) = box27034_11_gram465_run0 := by decide +kernel

private theorem box27034_11_gram465_run : box27034_11_gram464_left.bind (run row27034Orientation.signs 3 0x631061b0b260) = box27034_11_gram465_run0 :=
  box27034_11_gram465_run0_eq

private def box27034_11_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram465_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram465_left : Option (Grid 12) := box27034_11_gram465_leftRows.map Grid.ofRows
private theorem box27034_11_gram465_left_eq : splitChild? row27034Orientation.signs box27034_11_gram465_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram465_left := by decide +kernel

private def box27034_11_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram465_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram465_right : Option (Grid 12) := box27034_11_gram465_rightRows.map Grid.ofRows
private theorem box27034_11_gram465_right_eq : splitChild? row27034Orientation.signs box27034_11_gram465_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram465_right := by decide +kernel

private def box27034_11_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram465_left.bind (run row27034Orientation.signs 13 0xb294b96492b3b96342b0b460b410b31063109364b16063406140))).map Grid.toRows)
private def box27034_11_gram466_run0 : Option (Grid 12) := box27034_11_gram466_run0Rows.map Grid.ofRows
private theorem box27034_11_gram466_run0_eq : (box27034_11_gram465_left.bind (run row27034Orientation.signs 13 0xb294b96492b3b96342b0b460b410b31063109364b16063406140)) = box27034_11_gram466_run0 := by decide +kernel

private theorem box27034_11_gram466_run : box27034_11_gram465_left.bind (run row27034Orientation.signs 13 0xb294b96492b3b96342b0b460b410b31063109364b16063406140) = box27034_11_gram466_run0 :=
  box27034_11_gram466_run0_eq

def box27034_11_gram466 : Tree 12 := .close 13 0xb294b96492b3b96342b0b460b410b31063109364b16063406140
private theorem box27034_11_gram466_checked : box27034_11_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram465_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram466_run (by decide +kernel)

private def box27034_11_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram465_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_11_gram467_run0 : Option (Grid 12) := box27034_11_gram467_run0Rows.map Grid.ofRows
private theorem box27034_11_gram467_run0_eq : (box27034_11_gram465_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_11_gram467_run0 := by decide +kernel

private theorem box27034_11_gram467_run : box27034_11_gram465_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_11_gram467_run0 :=
  box27034_11_gram467_run0_eq

def box27034_11_gram467 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_11_gram467_checked : box27034_11_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram465_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram467_run (by decide +kernel)

def box27034_11_gram465 : Tree 12 := .split 3 0x631061b0b260 4 6 (-139699185165479) box27034_11_gram466 box27034_11_gram467
private theorem box27034_11_gram465_checked : box27034_11_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram464_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram465_run box27034_11_gram465_left_eq box27034_11_gram465_right_eq box27034_11_gram466_checked box27034_11_gram467_checked

private def box27034_11_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram464_right.bind (run row27034Orientation.signs 4 0xb410b120b2606120))).map Grid.toRows)
private def box27034_11_gram468_run0 : Option (Grid 12) := box27034_11_gram468_run0Rows.map Grid.ofRows
private theorem box27034_11_gram468_run0_eq : (box27034_11_gram464_right.bind (run row27034Orientation.signs 4 0xb410b120b2606120)) = box27034_11_gram468_run0 := by decide +kernel

private theorem box27034_11_gram468_run : box27034_11_gram464_right.bind (run row27034Orientation.signs 4 0xb410b120b2606120) = box27034_11_gram468_run0 :=
  box27034_11_gram468_run0_eq

private def box27034_11_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram468_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram468_left : Option (Grid 12) := box27034_11_gram468_leftRows.map Grid.ofRows
private theorem box27034_11_gram468_left_eq : splitChild? row27034Orientation.signs box27034_11_gram468_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram468_left := by decide +kernel

private def box27034_11_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram468_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram468_right : Option (Grid 12) := box27034_11_gram468_rightRows.map Grid.ofRows
private theorem box27034_11_gram468_right_eq : splitChild? row27034Orientation.signs box27034_11_gram468_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram468_right := by decide +kernel

private def box27034_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram468_left.bind (run row27034Orientation.signs 15 0x429692b4b96492b3b96342b0b460b410b310639493644260b16063406140))).map Grid.toRows)
private def box27034_11_gram469_run0 : Option (Grid 12) := box27034_11_gram469_run0Rows.map Grid.ofRows
private theorem box27034_11_gram469_run0_eq : (box27034_11_gram468_left.bind (run row27034Orientation.signs 15 0x429692b4b96492b3b96342b0b460b410b310639493644260b16063406140)) = box27034_11_gram469_run0 := by decide +kernel

private theorem box27034_11_gram469_run : box27034_11_gram468_left.bind (run row27034Orientation.signs 15 0x429692b4b96492b3b96342b0b460b410b310639493644260b16063406140) = box27034_11_gram469_run0 :=
  box27034_11_gram469_run0_eq

def box27034_11_gram469 : Tree 12 := .close 15 0x429692b4b96492b3b96342b0b460b410b310639493644260b16063406140
private theorem box27034_11_gram469_checked : box27034_11_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram468_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram469_run (by decide +kernel)

private def box27034_11_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram468_right.bind (run row27034Orientation.signs 7 0x209692b490b4b964906442b0b460))).map Grid.toRows)
private def box27034_11_gram470_run0 : Option (Grid 12) := box27034_11_gram470_run0Rows.map Grid.ofRows
private theorem box27034_11_gram470_run0_eq : (box27034_11_gram468_right.bind (run row27034Orientation.signs 7 0x209692b490b4b964906442b0b460)) = box27034_11_gram470_run0 := by decide +kernel

private theorem box27034_11_gram470_run : box27034_11_gram468_right.bind (run row27034Orientation.signs 7 0x209692b490b4b964906442b0b460) = box27034_11_gram470_run0 :=
  box27034_11_gram470_run0_eq

def box27034_11_gram470 : Tree 12 := .close 7 0x209692b490b4b964906442b0b460
private theorem box27034_11_gram470_checked : box27034_11_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram468_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram470_run (by decide +kernel)

def box27034_11_gram468 : Tree 12 := .split 4 0xb410b120b2606120 4 6 (-139699185165479) box27034_11_gram469 box27034_11_gram470
private theorem box27034_11_gram468_checked : box27034_11_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram464_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram468_run box27034_11_gram468_left_eq box27034_11_gram468_right_eq box27034_11_gram469_checked box27034_11_gram470_checked

def box27034_11_gram464 : Tree 12 := .split 7 0x42314210321021b0b260b430b130 0 6 (139699185165478) box27034_11_gram465 box27034_11_gram468
private theorem box27034_11_gram464_checked : box27034_11_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram463_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram464_run box27034_11_gram464_left_eq box27034_11_gram464_right_eq box27034_11_gram465_checked box27034_11_gram468_checked

private def box27034_11_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram463_right.bind (run row27034Orientation.signs 10 0x423121b0b120b2104210321021b0b260b430b130))).map Grid.toRows)
private def box27034_11_gram471_run0 : Option (Grid 12) := box27034_11_gram471_run0Rows.map Grid.ofRows
private theorem box27034_11_gram471_run0_eq : (box27034_11_gram463_right.bind (run row27034Orientation.signs 10 0x423121b0b120b2104210321021b0b260b430b130)) = box27034_11_gram471_run0 := by decide +kernel

private theorem box27034_11_gram471_run : box27034_11_gram463_right.bind (run row27034Orientation.signs 10 0x423121b0b120b2104210321021b0b260b430b130) = box27034_11_gram471_run0 :=
  box27034_11_gram471_run0_eq

private def box27034_11_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram471_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram471_left : Option (Grid 12) := box27034_11_gram471_leftRows.map Grid.ofRows
private theorem box27034_11_gram471_left_eq : splitChild? row27034Orientation.signs box27034_11_gram471_run0 0 0 0 6 (139699185165478) false = box27034_11_gram471_left := by decide +kernel

private def box27034_11_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram471_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram471_right : Option (Grid 12) := box27034_11_gram471_rightRows.map Grid.ofRows
private theorem box27034_11_gram471_right_eq : splitChild? row27034Orientation.signs box27034_11_gram471_run0 0 0 0 6 (139699185165478) true = box27034_11_gram471_right := by decide +kernel

private def box27034_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram471_left.bind (run row27034Orientation.signs 4 0x42b6b460b2604260))).map Grid.toRows)
private def box27034_11_gram472_run0 : Option (Grid 12) := box27034_11_gram472_run0Rows.map Grid.ofRows
private theorem box27034_11_gram472_run0_eq : (box27034_11_gram471_left.bind (run row27034Orientation.signs 4 0x42b6b460b2604260)) = box27034_11_gram472_run0 := by decide +kernel

private theorem box27034_11_gram472_run : box27034_11_gram471_left.bind (run row27034Orientation.signs 4 0x42b6b460b2604260) = box27034_11_gram472_run0 :=
  box27034_11_gram472_run0_eq

def box27034_11_gram472 : Tree 12 := .close 4 0x42b6b460b2604260
private theorem box27034_11_gram472_checked : box27034_11_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram471_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram472_run (by decide +kernel)

private def box27034_11_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram471_right.bind (run row27034Orientation.signs 14 0x6420429692b3b96332109364b310631061b0b2604260b16063406120))).map Grid.toRows)
private def box27034_11_gram473_run0 : Option (Grid 12) := box27034_11_gram473_run0Rows.map Grid.ofRows
private theorem box27034_11_gram473_run0_eq : (box27034_11_gram471_right.bind (run row27034Orientation.signs 14 0x6420429692b3b96332109364b310631061b0b2604260b16063406120)) = box27034_11_gram473_run0 := by decide +kernel

private theorem box27034_11_gram473_run : box27034_11_gram471_right.bind (run row27034Orientation.signs 14 0x6420429692b3b96332109364b310631061b0b2604260b16063406120) = box27034_11_gram473_run0 :=
  box27034_11_gram473_run0_eq

def box27034_11_gram473 : Tree 12 := .close 14 0x6420429692b3b96332109364b310631061b0b2604260b16063406120
private theorem box27034_11_gram473_checked : box27034_11_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram471_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram473_run (by decide +kernel)

def box27034_11_gram471 : Tree 12 := .split 10 0x423121b0b120b2104210321021b0b260b430b130 0 6 (139699185165478) box27034_11_gram472 box27034_11_gram473
private theorem box27034_11_gram471_checked : box27034_11_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram463_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram471_run box27034_11_gram471_left_eq box27034_11_gram471_right_eq box27034_11_gram472_checked box27034_11_gram473_checked

def box27034_11_gram463 : Tree 12 := .split 0 0x0 0 11 (138044332486371) box27034_11_gram464 box27034_11_gram471
private theorem box27034_11_gram463_checked : box27034_11_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram453_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram463_run box27034_11_gram463_left_eq box27034_11_gram463_right_eq box27034_11_gram464_checked box27034_11_gram471_checked

def box27034_11_gram453 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram454 box27034_11_gram463
private theorem box27034_11_gram453_checked : box27034_11_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram452_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram453_run box27034_11_gram453_left_eq box27034_11_gram453_right_eq box27034_11_gram454_checked box27034_11_gram463_checked

private def box27034_11_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram452_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120))).map Grid.toRows)
private def box27034_11_gram474_run0 : Option (Grid 12) := box27034_11_gram474_run0Rows.map Grid.ofRows
private theorem box27034_11_gram474_run0_eq : (box27034_11_gram452_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120)) = box27034_11_gram474_run0 := by decide +kernel

private theorem box27034_11_gram474_run : box27034_11_gram452_right.bind (run row27034Orientation.signs 4 0xb310b120b2606120) = box27034_11_gram474_run0 :=
  box27034_11_gram474_run0_eq

private def box27034_11_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram474_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram474_left : Option (Grid 12) := box27034_11_gram474_leftRows.map Grid.ofRows
private theorem box27034_11_gram474_left_eq : splitChild? row27034Orientation.signs box27034_11_gram474_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram474_left := by decide +kernel

private def box27034_11_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram474_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram474_right : Option (Grid 12) := box27034_11_gram474_rightRows.map Grid.ofRows
private theorem box27034_11_gram474_right_eq : splitChild? row27034Orientation.signs box27034_11_gram474_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram474_right := by decide +kernel

private def box27034_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram474_left.bind (run row27034Orientation.signs 23 0x321032962196916492b3b96361436431b2603260216063406140b3109364b1636431603163406394643163406140))).map Grid.toRows)
private def box27034_11_gram475_run0 : Option (Grid 12) := box27034_11_gram475_run0Rows.map Grid.ofRows
private theorem box27034_11_gram475_run0_eq : (box27034_11_gram474_left.bind (run row27034Orientation.signs 23 0x321032962196916492b3b96361436431b2603260216063406140b3109364b1636431603163406394643163406140)) = box27034_11_gram475_run0 := by decide +kernel

private theorem box27034_11_gram475_run : box27034_11_gram474_left.bind (run row27034Orientation.signs 23 0x321032962196916492b3b96361436431b2603260216063406140b3109364b1636431603163406394643163406140) = box27034_11_gram475_run0 :=
  box27034_11_gram475_run0_eq

def box27034_11_gram475 : Tree 12 := .close 23 0x321032962196916492b3b96361436431b2603260216063406140b3109364b1636431603163406394643163406140
private theorem box27034_11_gram475_checked : box27034_11_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram474_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram475_run (by decide +kernel)

private def box27034_11_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram474_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_11_gram476_run0 : Option (Grid 12) := box27034_11_gram476_run0Rows.map Grid.ofRows
private theorem box27034_11_gram476_run0_eq : (box27034_11_gram474_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_11_gram476_run0 := by decide +kernel

private theorem box27034_11_gram476_run : box27034_11_gram474_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_11_gram476_run0 :=
  box27034_11_gram476_run0_eq

private def box27034_11_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram476_run0 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram476_left : Option (Grid 12) := box27034_11_gram476_leftRows.map Grid.ofRows
private theorem box27034_11_gram476_left_eq : splitChild? row27034Orientation.signs box27034_11_gram476_run0 0 0 0 11 (138044332486371) false = box27034_11_gram476_left := by decide +kernel

private def box27034_11_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram476_run0 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram476_right : Option (Grid 12) := box27034_11_gram476_rightRows.map Grid.ofRows
private theorem box27034_11_gram476_right_eq : splitChild? row27034Orientation.signs box27034_11_gram476_run0 0 0 0 11 (138044332486371) true = box27034_11_gram476_right := by decide +kernel

private def box27034_11_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram476_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_11_gram477_run0 : Option (Grid 12) := box27034_11_gram477_run0Rows.map Grid.ofRows
private theorem box27034_11_gram477_run0_eq : (box27034_11_gram476_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_11_gram477_run0 := by decide +kernel

private theorem box27034_11_gram477_run : box27034_11_gram476_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_11_gram477_run0 :=
  box27034_11_gram477_run0_eq

private def box27034_11_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram477_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram477_left : Option (Grid 12) := box27034_11_gram477_leftRows.map Grid.ofRows
private theorem box27034_11_gram477_left_eq : splitChild? row27034Orientation.signs box27034_11_gram477_run0 0 0 0 6 (185380471069630) false = box27034_11_gram477_left := by decide +kernel

private def box27034_11_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram477_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram477_right : Option (Grid 12) := box27034_11_gram477_rightRows.map Grid.ofRows
private theorem box27034_11_gram477_right_eq : splitChild? row27034Orientation.signs box27034_11_gram477_run0 0 0 0 6 (185380471069630) true = box27034_11_gram477_right := by decide +kernel

private def box27034_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram477_left.bind (run row27034Orientation.signs 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340))).map Grid.toRows)
private def box27034_11_gram478_run0 : Option (Grid 12) := box27034_11_gram478_run0Rows.map Grid.ofRows
private theorem box27034_11_gram478_run0_eq : (box27034_11_gram477_left.bind (run row27034Orientation.signs 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340)) = box27034_11_gram478_run0 := by decide +kernel

private theorem box27034_11_gram478_run : box27034_11_gram477_left.bind (run row27034Orientation.signs 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340) = box27034_11_gram478_run0 :=
  box27034_11_gram478_run0_eq

private def box27034_11_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram478_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram478_left : Option (Grid 12) := box27034_11_gram478_leftRows.map Grid.ofRows
private theorem box27034_11_gram478_left_eq : splitChild? row27034Orientation.signs box27034_11_gram478_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram478_left := by decide +kernel

private def box27034_11_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram478_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram478_right : Option (Grid 12) := box27034_11_gram478_rightRows.map Grid.ofRows
private theorem box27034_11_gram478_right_eq : splitChild? row27034Orientation.signs box27034_11_gram478_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram478_right := by decide +kernel

private def box27034_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram478_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340))).map Grid.toRows)
private def box27034_11_gram479_run0 : Option (Grid 12) := box27034_11_gram479_run0Rows.map Grid.ofRows
private theorem box27034_11_gram479_run0_eq : (box27034_11_gram478_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340)) = box27034_11_gram479_run0 := by decide +kernel

private theorem box27034_11_gram479_run : box27034_11_gram478_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340) = box27034_11_gram479_run0 :=
  box27034_11_gram479_run0_eq

def box27034_11_gram479 : Tree 12 := .close 9 0x423042963296936492b3b963639493646340
private theorem box27034_11_gram479_checked : box27034_11_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram478_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram479_run (by decide +kernel)

private def box27034_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram478_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340))).map Grid.toRows)
private def box27034_11_gram480_run0 : Option (Grid 12) := box27034_11_gram480_run0Rows.map Grid.ofRows
private theorem box27034_11_gram480_run0_eq : (box27034_11_gram478_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340)) = box27034_11_gram480_run0 := by decide +kernel

private theorem box27034_11_gram480_run : box27034_11_gram478_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340) = box27034_11_gram480_run0 :=
  box27034_11_gram480_run0_eq

def box27034_11_gram480 : Tree 12 := .close 8 0x429692b4b96492b3b963b46342606340
private theorem box27034_11_gram480_checked : box27034_11_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram478_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram480_run (by decide +kernel)

def box27034_11_gram478 : Tree 12 := .split 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340 4 6 (-139699185165479) box27034_11_gram479 box27034_11_gram480
private theorem box27034_11_gram478_checked : box27034_11_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram477_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram478_run box27034_11_gram478_left_eq box27034_11_gram478_right_eq box27034_11_gram479_checked box27034_11_gram480_checked

private def box27034_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram477_right.bind (run row27034Orientation.signs 23 0x42303210429692b4324142312140b420b410429692b3b9634231b320b1203210936432b021b0b260b16063406120))).map Grid.toRows)
private def box27034_11_gram481_run0 : Option (Grid 12) := box27034_11_gram481_run0Rows.map Grid.ofRows
private theorem box27034_11_gram481_run0_eq : (box27034_11_gram477_right.bind (run row27034Orientation.signs 23 0x42303210429692b4324142312140b420b410429692b3b9634231b320b1203210936432b021b0b260b16063406120)) = box27034_11_gram481_run0 := by decide +kernel

private theorem box27034_11_gram481_run : box27034_11_gram477_right.bind (run row27034Orientation.signs 23 0x42303210429692b4324142312140b420b410429692b3b9634231b320b1203210936432b021b0b260b16063406120) = box27034_11_gram481_run0 :=
  box27034_11_gram481_run0_eq

def box27034_11_gram481 : Tree 12 := .close 23 0x42303210429692b4324142312140b420b410429692b3b9634231b320b1203210936432b021b0b260b16063406120
private theorem box27034_11_gram481_checked : box27034_11_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram477_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram481_run (by decide +kernel)

def box27034_11_gram477 : Tree 12 := .split 2 0xb430b130 0 6 (185380471069630) box27034_11_gram478 box27034_11_gram481
private theorem box27034_11_gram477_checked : box27034_11_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram476_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram477_run box27034_11_gram477_left_eq box27034_11_gram477_right_eq box27034_11_gram478_checked box27034_11_gram481_checked

private def box27034_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram476_right.bind (run row27034Orientation.signs 25 0x42303210429692b4324142312140429692b3b963423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120))).map Grid.toRows)
private def box27034_11_gram482_run0 : Option (Grid 12) := box27034_11_gram482_run0Rows.map Grid.ofRows
private theorem box27034_11_gram482_run0_eq : (box27034_11_gram476_right.bind (run row27034Orientation.signs 25 0x42303210429692b4324142312140429692b3b963423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120)) = box27034_11_gram482_run0 := by decide +kernel

private theorem box27034_11_gram482_run : box27034_11_gram476_right.bind (run row27034Orientation.signs 25 0x42303210429692b4324142312140429692b3b963423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120) = box27034_11_gram482_run0 :=
  box27034_11_gram482_run0_eq

def box27034_11_gram482 : Tree 12 := .close 25 0x42303210429692b4324142312140429692b3b963423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120
private theorem box27034_11_gram482_checked : box27034_11_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram476_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram482_run (by decide +kernel)

def box27034_11_gram476 : Tree 12 := .split 1 0x6340 0 11 (138044332486371) box27034_11_gram477 box27034_11_gram482
private theorem box27034_11_gram476_checked : box27034_11_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram474_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram476_run box27034_11_gram476_left_eq box27034_11_gram476_right_eq box27034_11_gram477_checked box27034_11_gram482_checked

def box27034_11_gram474 : Tree 12 := .split 4 0xb310b120b2606120 4 6 (-162539828117555) box27034_11_gram475 box27034_11_gram476
private theorem box27034_11_gram474_checked : box27034_11_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram452_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram474_run box27034_11_gram474_left_eq box27034_11_gram474_right_eq box27034_11_gram475_checked box27034_11_gram476_checked

def box27034_11_gram452 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27034_11_gram453 box27034_11_gram474
private theorem box27034_11_gram452_checked : box27034_11_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram451_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram452_run box27034_11_gram452_left_eq box27034_11_gram452_right_eq box27034_11_gram453_checked box27034_11_gram474_checked

private def box27034_11_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram451_right.bind (run row27034Orientation.signs 6 0x541054b350b3b430b130b310))).map Grid.toRows)
private def box27034_11_gram483_run0 : Option (Grid 12) := box27034_11_gram483_run0Rows.map Grid.ofRows
private theorem box27034_11_gram483_run0_eq : (box27034_11_gram451_right.bind (run row27034Orientation.signs 6 0x541054b350b3b430b130b310)) = box27034_11_gram483_run0 := by decide +kernel

private theorem box27034_11_gram483_run : box27034_11_gram451_right.bind (run row27034Orientation.signs 6 0x541054b350b3b430b130b310) = box27034_11_gram483_run0 :=
  box27034_11_gram483_run0_eq

private def box27034_11_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram483_run0 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram483_left : Option (Grid 12) := box27034_11_gram483_leftRows.map Grid.ofRows
private theorem box27034_11_gram483_left_eq : splitChild? row27034Orientation.signs box27034_11_gram483_run0 0 0 0 6 (162539828117554) false = box27034_11_gram483_left := by decide +kernel

private def box27034_11_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram483_run0 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram483_right : Option (Grid 12) := box27034_11_gram483_rightRows.map Grid.ofRows
private theorem box27034_11_gram483_right_eq : splitChild? row27034Orientation.signs box27034_11_gram483_run0 0 0 0 6 (162539828117554) true = box27034_11_gram483_right := by decide +kernel

private def box27034_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram483_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_11_gram484_run0 : Option (Grid 12) := box27034_11_gram484_run0Rows.map Grid.ofRows
private theorem box27034_11_gram484_run0_eq : (box27034_11_gram483_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_11_gram484_run0 := by decide +kernel

private theorem box27034_11_gram484_run : box27034_11_gram483_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_11_gram484_run0 :=
  box27034_11_gram484_run0_eq

private def box27034_11_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram484_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram484_left : Option (Grid 12) := box27034_11_gram484_leftRows.map Grid.ofRows
private theorem box27034_11_gram484_left_eq : splitChild? row27034Orientation.signs box27034_11_gram484_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram484_left := by decide +kernel

private def box27034_11_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram484_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram484_right : Option (Grid 12) := box27034_11_gram484_rightRows.map Grid.ofRows
private theorem box27034_11_gram484_right_eq : splitChild? row27034Orientation.signs box27034_11_gram484_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram484_right := by decide +kernel

private theorem box27034_11_gram485_run : box27034_11_gram484_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram484_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram484_left

private def box27034_11_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram484_left 0 0 0 11 (184828853509928) false).map Grid.toRows)
private def box27034_11_gram485_left : Option (Grid 12) := box27034_11_gram485_leftRows.map Grid.ofRows
private theorem box27034_11_gram485_left_eq : splitChild? row27034Orientation.signs box27034_11_gram484_left 0 0 0 11 (184828853509928) false = box27034_11_gram485_left := by decide +kernel

private def box27034_11_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram484_left 0 0 0 11 (184828853509928) true).map Grid.toRows)
private def box27034_11_gram485_right : Option (Grid 12) := box27034_11_gram485_rightRows.map Grid.ofRows
private theorem box27034_11_gram485_right_eq : splitChild? row27034Orientation.signs box27034_11_gram484_left 0 0 0 11 (184828853509928) true = box27034_11_gram485_right := by decide +kernel

private def box27034_11_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram485_left.bind (run row27034Orientation.signs 17 0x32404230321042b63241b431423121b0b120b210321042b621b0b260b430b130b410))).map Grid.toRows)
private def box27034_11_gram486_run0 : Option (Grid 12) := box27034_11_gram486_run0Rows.map Grid.ofRows
private theorem box27034_11_gram486_run0_eq : (box27034_11_gram485_left.bind (run row27034Orientation.signs 17 0x32404230321042b63241b431423121b0b120b210321042b621b0b260b430b130b410)) = box27034_11_gram486_run0 := by decide +kernel

private theorem box27034_11_gram486_run : box27034_11_gram485_left.bind (run row27034Orientation.signs 17 0x32404230321042b63241b431423121b0b120b210321042b621b0b260b430b130b410) = box27034_11_gram486_run0 :=
  box27034_11_gram486_run0_eq

def box27034_11_gram486 : Tree 12 := .close 17 0x32404230321042b63241b431423121b0b120b210321042b621b0b260b430b130b410
private theorem box27034_11_gram486_checked : box27034_11_gram486.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram485_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram486_run (by decide +kernel)

private def box27034_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram485_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_11_gram487_run0 : Option (Grid 12) := box27034_11_gram487_run0Rows.map Grid.ofRows
private theorem box27034_11_gram487_run0_eq : (box27034_11_gram485_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_11_gram487_run0 := by decide +kernel

private theorem box27034_11_gram487_run : box27034_11_gram485_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_11_gram487_run0 :=
  box27034_11_gram487_run0_eq

def box27034_11_gram487 : Tree 12 := .close 1 0xb130
private theorem box27034_11_gram487_checked : box27034_11_gram487.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram485_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram487_run (by decide +kernel)

def box27034_11_gram485 : Tree 12 := .split 0 0x0 0 11 (184828853509928) box27034_11_gram486 box27034_11_gram487
private theorem box27034_11_gram485_checked : box27034_11_gram485.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram484_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram485_run box27034_11_gram485_left_eq box27034_11_gram485_right_eq box27034_11_gram486_checked box27034_11_gram487_checked

private def box27034_11_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram484_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_11_gram488_run0 : Option (Grid 12) := box27034_11_gram488_run0Rows.map Grid.ofRows
private theorem box27034_11_gram488_run0_eq : (box27034_11_gram484_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_11_gram488_run0 := by decide +kernel

private theorem box27034_11_gram488_run : box27034_11_gram484_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_11_gram488_run0 :=
  box27034_11_gram488_run0_eq

private def box27034_11_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram488_run0 0 0 0 11 (184828853509928) false).map Grid.toRows)
private def box27034_11_gram488_left : Option (Grid 12) := box27034_11_gram488_leftRows.map Grid.ofRows
private theorem box27034_11_gram488_left_eq : splitChild? row27034Orientation.signs box27034_11_gram488_run0 0 0 0 11 (184828853509928) false = box27034_11_gram488_left := by decide +kernel

private def box27034_11_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram488_run0 0 0 0 11 (184828853509928) true).map Grid.toRows)
private def box27034_11_gram488_right : Option (Grid 12) := box27034_11_gram488_rightRows.map Grid.ofRows
private theorem box27034_11_gram488_right_eq : splitChild? row27034Orientation.signs box27034_11_gram488_run0 0 0 0 11 (184828853509928) true = box27034_11_gram488_right := by decide +kernel

private def box27034_11_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram488_left.bind (run row27034Orientation.signs 13 0x214042302130321042b632b6635465b365b021b0b260b410b310))).map Grid.toRows)
private def box27034_11_gram489_run0 : Option (Grid 12) := box27034_11_gram489_run0Rows.map Grid.ofRows
private theorem box27034_11_gram489_run0_eq : (box27034_11_gram488_left.bind (run row27034Orientation.signs 13 0x214042302130321042b632b6635465b365b021b0b260b410b310)) = box27034_11_gram489_run0 := by decide +kernel

private theorem box27034_11_gram489_run : box27034_11_gram488_left.bind (run row27034Orientation.signs 13 0x214042302130321042b632b6635465b365b021b0b260b410b310) = box27034_11_gram489_run0 :=
  box27034_11_gram489_run0_eq

def box27034_11_gram489 : Tree 12 := .close 13 0x214042302130321042b632b6635465b365b021b0b260b410b310
private theorem box27034_11_gram489_checked : box27034_11_gram489.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram488_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram489_run (by decide +kernel)

private def box27034_11_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram488_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_11_gram490_run0 : Option (Grid 12) := box27034_11_gram490_run0Rows.map Grid.ofRows
private theorem box27034_11_gram490_run0_eq : (box27034_11_gram488_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_11_gram490_run0 := by decide +kernel

private theorem box27034_11_gram490_run : box27034_11_gram488_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_11_gram490_run0 :=
  box27034_11_gram490_run0_eq

def box27034_11_gram490 : Tree 12 := .close 1 0xb130
private theorem box27034_11_gram490_checked : box27034_11_gram490.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram488_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram490_run (by decide +kernel)

def box27034_11_gram488 : Tree 12 := .split 1 0x6340 0 11 (184828853509928) box27034_11_gram489 box27034_11_gram490
private theorem box27034_11_gram488_checked : box27034_11_gram488.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram484_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram488_run box27034_11_gram488_left_eq box27034_11_gram488_right_eq box27034_11_gram489_checked box27034_11_gram490_checked

def box27034_11_gram484 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-162539828117555) box27034_11_gram485 box27034_11_gram488
private theorem box27034_11_gram484_checked : box27034_11_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram483_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram484_run box27034_11_gram484_left_eq box27034_11_gram484_right_eq box27034_11_gram485_checked box27034_11_gram488_checked

private def box27034_11_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram483_right.bind (run row27034Orientation.signs 3 0x10b3b062b210))).map Grid.toRows)
private def box27034_11_gram491_run0 : Option (Grid 12) := box27034_11_gram491_run0Rows.map Grid.ofRows
private theorem box27034_11_gram491_run0_eq : (box27034_11_gram483_right.bind (run row27034Orientation.signs 3 0x10b3b062b210)) = box27034_11_gram491_run0 := by decide +kernel

private theorem box27034_11_gram491_run : box27034_11_gram483_right.bind (run row27034Orientation.signs 3 0x10b3b062b210) = box27034_11_gram491_run0 :=
  box27034_11_gram491_run0_eq

def box27034_11_gram491 : Tree 12 := .close 3 0x10b3b062b210
private theorem box27034_11_gram491_checked : box27034_11_gram491.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram483_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram491_run (by decide +kernel)

def box27034_11_gram483 : Tree 12 := .split 6 0x541054b350b3b430b130b310 0 6 (162539828117554) box27034_11_gram484 box27034_11_gram491
private theorem box27034_11_gram483_checked : box27034_11_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram451_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram483_run box27034_11_gram483_left_eq box27034_11_gram483_right_eq box27034_11_gram484_checked box27034_11_gram491_checked

def box27034_11_gram451 : Tree 12 := .split 1 0x6394 0 11 (161436592998150) box27034_11_gram452 box27034_11_gram483
private theorem box27034_11_gram451_checked : box27034_11_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram451_run box27034_11_gram451_left_eq box27034_11_gram451_right_eq box27034_11_gram452_checked box27034_11_gram483_checked

private theorem box27034_11_gram492_run : box27034_11_gram450_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram450_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram450_right

private def box27034_11_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram450_right 0 0 0 11 (161436592998150) false).map Grid.toRows)
private def box27034_11_gram492_left : Option (Grid 12) := box27034_11_gram492_leftRows.map Grid.ofRows
private theorem box27034_11_gram492_left_eq : splitChild? row27034Orientation.signs box27034_11_gram450_right 0 0 0 11 (161436592998150) false = box27034_11_gram492_left := by decide +kernel

private def box27034_11_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram450_right 0 0 0 11 (161436592998150) true).map Grid.toRows)
private def box27034_11_gram492_right : Option (Grid 12) := box27034_11_gram492_rightRows.map Grid.ofRows
private theorem box27034_11_gram492_right_eq : splitChild? row27034Orientation.signs box27034_11_gram450_right 0 0 0 11 (161436592998150) true = box27034_11_gram492_right := by decide +kernel

private def box27034_11_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram492_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_11_gram493_run0 : Option (Grid 12) := box27034_11_gram493_run0Rows.map Grid.ofRows
private theorem box27034_11_gram493_run0_eq : (box27034_11_gram492_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_11_gram493_run0 := by decide +kernel

private theorem box27034_11_gram493_run : box27034_11_gram492_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_11_gram493_run0 :=
  box27034_11_gram493_run0_eq

private def box27034_11_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram493_run0 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram493_left : Option (Grid 12) := box27034_11_gram493_leftRows.map Grid.ofRows
private theorem box27034_11_gram493_left_eq : splitChild? row27034Orientation.signs box27034_11_gram493_run0 0 0 0 6 (162539828117554) false = box27034_11_gram493_left := by decide +kernel

private def box27034_11_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram493_run0 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram493_right : Option (Grid 12) := box27034_11_gram493_rightRows.map Grid.ofRows
private theorem box27034_11_gram493_right_eq : splitChild? row27034Orientation.signs box27034_11_gram493_run0 0 0 0 6 (162539828117554) true = box27034_11_gram493_right := by decide +kernel

private def box27034_11_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram493_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram494_run0 : Option (Grid 12) := box27034_11_gram494_run0Rows.map Grid.ofRows
private theorem box27034_11_gram494_run0_eq : (box27034_11_gram493_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram494_run0 := by decide +kernel

private theorem box27034_11_gram494_run : box27034_11_gram493_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram494_run0 :=
  box27034_11_gram494_run0_eq

private def box27034_11_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram494_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram494_left : Option (Grid 12) := box27034_11_gram494_leftRows.map Grid.ofRows
private theorem box27034_11_gram494_left_eq : splitChild? row27034Orientation.signs box27034_11_gram494_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram494_left := by decide +kernel

private def box27034_11_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram494_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram494_right : Option (Grid 12) := box27034_11_gram494_rightRows.map Grid.ofRows
private theorem box27034_11_gram494_right_eq : splitChild? row27034Orientation.signs box27034_11_gram494_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram494_right := by decide +kernel

private theorem box27034_11_gram495_run : box27034_11_gram494_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram494_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram494_left

private def box27034_11_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram494_left 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram495_left : Option (Grid 12) := box27034_11_gram495_leftRows.map Grid.ofRows
private theorem box27034_11_gram495_left_eq : splitChild? row27034Orientation.signs box27034_11_gram494_left 0 0 0 11 (138044332486371) false = box27034_11_gram495_left := by decide +kernel

private def box27034_11_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram494_left 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram495_right : Option (Grid 12) := box27034_11_gram495_rightRows.map Grid.ofRows
private theorem box27034_11_gram495_right_eq : splitChild? row27034Orientation.signs box27034_11_gram494_left 0 0 0 11 (138044332486371) true = box27034_11_gram495_right := by decide +kernel

private def box27034_11_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram495_left.bind (run row27034Orientation.signs 21 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b130b410b310))).map Grid.toRows)
private def box27034_11_gram496_run0 : Option (Grid 12) := box27034_11_gram496_run0Rows.map Grid.ofRows
private theorem box27034_11_gram496_run0_eq : (box27034_11_gram495_left.bind (run row27034Orientation.signs 21 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b130b410b310)) = box27034_11_gram496_run0 := by decide +kernel

private theorem box27034_11_gram496_run : box27034_11_gram495_left.bind (run row27034Orientation.signs 21 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b130b410b310) = box27034_11_gram496_run0 :=
  box27034_11_gram496_run0_eq

def box27034_11_gram496 : Tree 12 := .close 21 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b130b410b310
private theorem box27034_11_gram496_checked : box27034_11_gram496.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram495_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram496_run (by decide +kernel)

private def box27034_11_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram495_right.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260))).map Grid.toRows)
private def box27034_11_gram497_run0 : Option (Grid 12) := box27034_11_gram497_run0Rows.map Grid.ofRows
private theorem box27034_11_gram497_run0_eq : (box27034_11_gram495_right.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260)) = box27034_11_gram497_run0 := by decide +kernel

private theorem box27034_11_gram497_run : box27034_11_gram495_right.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260) = box27034_11_gram497_run0 :=
  box27034_11_gram497_run0_eq

def box27034_11_gram497 : Tree 12 := .close 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260
private theorem box27034_11_gram497_checked : box27034_11_gram497.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram495_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram497_run (by decide +kernel)

def box27034_11_gram495 : Tree 12 := .split 0 0x0 0 11 (138044332486371) box27034_11_gram496 box27034_11_gram497
private theorem box27034_11_gram495_checked : box27034_11_gram495.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram494_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram495_run box27034_11_gram495_left_eq box27034_11_gram495_right_eq box27034_11_gram496_checked box27034_11_gram497_checked

private def box27034_11_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram494_right.bind (run row27034Orientation.signs 13 0x6042423121b03240b2104210321042b621b0b140b210b143b460))).map Grid.toRows)
private def box27034_11_gram498_run0 : Option (Grid 12) := box27034_11_gram498_run0Rows.map Grid.ofRows
private theorem box27034_11_gram498_run0_eq : (box27034_11_gram494_right.bind (run row27034Orientation.signs 13 0x6042423121b03240b2104210321042b621b0b140b210b143b460)) = box27034_11_gram498_run0 := by decide +kernel

private theorem box27034_11_gram498_run : box27034_11_gram494_right.bind (run row27034Orientation.signs 13 0x6042423121b03240b2104210321042b621b0b140b210b143b460) = box27034_11_gram498_run0 :=
  box27034_11_gram498_run0_eq

def box27034_11_gram498 : Tree 12 := .close 13 0x6042423121b03240b2104210321042b621b0b140b210b143b460
private theorem box27034_11_gram498_checked : box27034_11_gram498.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram494_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram498_run (by decide +kernel)

def box27034_11_gram494 : Tree 12 := .split 1 0xb260 4 6 (-71177256309251) box27034_11_gram495 box27034_11_gram498
private theorem box27034_11_gram494_checked : box27034_11_gram494.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram493_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram494_run box27034_11_gram494_left_eq box27034_11_gram494_right_eq box27034_11_gram495_checked box27034_11_gram498_checked

private def box27034_11_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram493_right.bind (run row27034Orientation.signs 6 0x4210321021b0b120b2606120))).map Grid.toRows)
private def box27034_11_gram499_run0 : Option (Grid 12) := box27034_11_gram499_run0Rows.map Grid.ofRows
private theorem box27034_11_gram499_run0_eq : (box27034_11_gram493_right.bind (run row27034Orientation.signs 6 0x4210321021b0b120b2606120)) = box27034_11_gram499_run0 := by decide +kernel

private theorem box27034_11_gram499_run : box27034_11_gram493_right.bind (run row27034Orientation.signs 6 0x4210321021b0b120b2606120) = box27034_11_gram499_run0 :=
  box27034_11_gram499_run0_eq

private def box27034_11_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram499_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram499_left : Option (Grid 12) := box27034_11_gram499_leftRows.map Grid.ofRows
private theorem box27034_11_gram499_left_eq : splitChild? row27034Orientation.signs box27034_11_gram499_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram499_left := by decide +kernel

private def box27034_11_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram499_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram499_right : Option (Grid 12) := box27034_11_gram499_rightRows.map Grid.ofRows
private theorem box27034_11_gram499_right_eq : splitChild? row27034Orientation.signs box27034_11_gram499_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram499_right := by decide +kernel

private theorem box27034_11_gram500_run : box27034_11_gram499_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram499_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram499_left

private def box27034_11_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram499_left 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram500_left : Option (Grid 12) := box27034_11_gram500_leftRows.map Grid.ofRows
private theorem box27034_11_gram500_left_eq : splitChild? row27034Orientation.signs box27034_11_gram499_left 0 0 0 11 (138044332486371) false = box27034_11_gram500_left := by decide +kernel

private def box27034_11_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram499_left 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram500_right : Option (Grid 12) := box27034_11_gram500_rightRows.map Grid.ofRows
private theorem box27034_11_gram500_right_eq : splitChild? row27034Orientation.signs box27034_11_gram499_left 0 0 0 11 (138044332486371) true = box27034_11_gram500_right := by decide +kernel

private def box27034_11_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram500_left.bind (run row27034Orientation.signs 3 0x61b0b430b130))).map Grid.toRows)
private def box27034_11_gram501_run0 : Option (Grid 12) := box27034_11_gram501_run0Rows.map Grid.ofRows
private theorem box27034_11_gram501_run0_eq : (box27034_11_gram500_left.bind (run row27034Orientation.signs 3 0x61b0b430b130)) = box27034_11_gram501_run0 := by decide +kernel

private theorem box27034_11_gram501_run : box27034_11_gram500_left.bind (run row27034Orientation.signs 3 0x61b0b430b130) = box27034_11_gram501_run0 :=
  box27034_11_gram501_run0_eq

private def box27034_11_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram501_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram501_left : Option (Grid 12) := box27034_11_gram501_leftRows.map Grid.ofRows
private theorem box27034_11_gram501_left_eq : splitChild? row27034Orientation.signs box27034_11_gram501_run0 0 0 0 6 (185380471069630) false = box27034_11_gram501_left := by decide +kernel

private def box27034_11_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram501_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram501_right : Option (Grid 12) := box27034_11_gram501_rightRows.map Grid.ofRows
private theorem box27034_11_gram501_right_eq : splitChild? row27034Orientation.signs box27034_11_gram501_run0 0 0 0 6 (185380471069630) true = box27034_11_gram501_right := by decide +kernel

private def box27034_11_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram501_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310))).map Grid.toRows)
private def box27034_11_gram502_run0 : Option (Grid 12) := box27034_11_gram502_run0Rows.map Grid.ofRows
private theorem box27034_11_gram502_run0_eq : (box27034_11_gram501_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310)) = box27034_11_gram502_run0 := by decide +kernel

private theorem box27034_11_gram502_run : box27034_11_gram501_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310) = box27034_11_gram502_run0 :=
  box27034_11_gram502_run0_eq

def box27034_11_gram502 : Tree 12 := .close 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310
private theorem box27034_11_gram502_checked : box27034_11_gram502.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram501_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram502_run (by decide +kernel)

private def box27034_11_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram501_right.bind (run row27034Orientation.signs 25 0x429692b4b96442312140b4206420b410429692b3423121b0b120b3103210b964936421b0b120b4106310b260b16063406120))).map Grid.toRows)
private def box27034_11_gram503_run0 : Option (Grid 12) := box27034_11_gram503_run0Rows.map Grid.ofRows
private theorem box27034_11_gram503_run0_eq : (box27034_11_gram501_right.bind (run row27034Orientation.signs 25 0x429692b4b96442312140b4206420b410429692b3423121b0b120b3103210b964936421b0b120b4106310b260b16063406120)) = box27034_11_gram503_run0 := by decide +kernel

private theorem box27034_11_gram503_run : box27034_11_gram501_right.bind (run row27034Orientation.signs 25 0x429692b4b96442312140b4206420b410429692b3423121b0b120b3103210b964936421b0b120b4106310b260b16063406120) = box27034_11_gram503_run0 :=
  box27034_11_gram503_run0_eq

def box27034_11_gram503 : Tree 12 := .close 25 0x429692b4b96442312140b4206420b410429692b3423121b0b120b3103210b964936421b0b120b4106310b260b16063406120
private theorem box27034_11_gram503_checked : box27034_11_gram503.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram501_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram503_run (by decide +kernel)

def box27034_11_gram501 : Tree 12 := .split 3 0x61b0b430b130 0 6 (185380471069630) box27034_11_gram502 box27034_11_gram503
private theorem box27034_11_gram501_checked : box27034_11_gram501.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram500_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram501_run box27034_11_gram501_left_eq box27034_11_gram501_right_eq box27034_11_gram502_checked box27034_11_gram503_checked

private def box27034_11_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram500_right.bind (run row27034Orientation.signs 13 0x43213240321042b6423132b021b0b410b210b260b430b130b120))).map Grid.toRows)
private def box27034_11_gram504_run0 : Option (Grid 12) := box27034_11_gram504_run0Rows.map Grid.ofRows
private theorem box27034_11_gram504_run0_eq : (box27034_11_gram500_right.bind (run row27034Orientation.signs 13 0x43213240321042b6423132b021b0b410b210b260b430b130b120)) = box27034_11_gram504_run0 := by decide +kernel

private theorem box27034_11_gram504_run : box27034_11_gram500_right.bind (run row27034Orientation.signs 13 0x43213240321042b6423132b021b0b410b210b260b430b130b120) = box27034_11_gram504_run0 :=
  box27034_11_gram504_run0_eq

def box27034_11_gram504 : Tree 12 := .close 13 0x43213240321042b6423132b021b0b410b210b260b430b130b120
private theorem box27034_11_gram504_checked : box27034_11_gram504.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram500_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram504_run (by decide +kernel)

def box27034_11_gram500 : Tree 12 := .split 0 0x0 0 11 (138044332486371) box27034_11_gram501 box27034_11_gram504
private theorem box27034_11_gram500_checked : box27034_11_gram500.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram499_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram500_run box27034_11_gram500_left_eq box27034_11_gram500_right_eq box27034_11_gram501_checked box27034_11_gram504_checked

private def box27034_11_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram499_right.bind (run row27034Orientation.signs 8 0x604242313240421042b621b0b143b460))).map Grid.toRows)
private def box27034_11_gram505_run0 : Option (Grid 12) := box27034_11_gram505_run0Rows.map Grid.ofRows
private theorem box27034_11_gram505_run0_eq : (box27034_11_gram499_right.bind (run row27034Orientation.signs 8 0x604242313240421042b621b0b143b460)) = box27034_11_gram505_run0 := by decide +kernel

private theorem box27034_11_gram505_run : box27034_11_gram499_right.bind (run row27034Orientation.signs 8 0x604242313240421042b621b0b143b460) = box27034_11_gram505_run0 :=
  box27034_11_gram505_run0_eq

def box27034_11_gram505 : Tree 12 := .close 8 0x604242313240421042b621b0b143b460
private theorem box27034_11_gram505_checked : box27034_11_gram505.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram499_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram505_run (by decide +kernel)

def box27034_11_gram499 : Tree 12 := .split 6 0x4210321021b0b120b2606120 4 6 (-71177256309251) box27034_11_gram500 box27034_11_gram505
private theorem box27034_11_gram499_checked : box27034_11_gram499.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram493_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram499_run box27034_11_gram499_left_eq box27034_11_gram499_right_eq box27034_11_gram500_checked box27034_11_gram505_checked

def box27034_11_gram493 : Tree 12 := .split 2 0xb430b310 0 6 (162539828117554) box27034_11_gram494 box27034_11_gram499
private theorem box27034_11_gram493_checked : box27034_11_gram493.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram492_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram493_run box27034_11_gram493_left_eq box27034_11_gram493_right_eq box27034_11_gram494_checked box27034_11_gram499_checked

private def box27034_11_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram492_right.bind (run row27034Orientation.signs 6 0xb143541054b350b3b430b310))).map Grid.toRows)
private def box27034_11_gram506_run0 : Option (Grid 12) := box27034_11_gram506_run0Rows.map Grid.ofRows
private theorem box27034_11_gram506_run0_eq : (box27034_11_gram492_right.bind (run row27034Orientation.signs 6 0xb143541054b350b3b430b310)) = box27034_11_gram506_run0 := by decide +kernel

private theorem box27034_11_gram506_run : box27034_11_gram492_right.bind (run row27034Orientation.signs 6 0xb143541054b350b3b430b310) = box27034_11_gram506_run0 :=
  box27034_11_gram506_run0_eq

private def box27034_11_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram506_run0 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram506_left : Option (Grid 12) := box27034_11_gram506_leftRows.map Grid.ofRows
private theorem box27034_11_gram506_left_eq : splitChild? row27034Orientation.signs box27034_11_gram506_run0 0 0 0 6 (162539828117554) false = box27034_11_gram506_left := by decide +kernel

private def box27034_11_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram506_run0 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram506_right : Option (Grid 12) := box27034_11_gram506_rightRows.map Grid.ofRows
private theorem box27034_11_gram506_right_eq : splitChild? row27034Orientation.signs box27034_11_gram506_run0 0 0 0 6 (162539828117554) true = box27034_11_gram506_right := by decide +kernel

private def box27034_11_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram506_left.bind (run row27034Orientation.signs 13 0x4210218082b686408430b21080b3b453b143b310b12065b0b260))).map Grid.toRows)
private def box27034_11_gram507_run0 : Option (Grid 12) := box27034_11_gram507_run0Rows.map Grid.ofRows
private theorem box27034_11_gram507_run0_eq : (box27034_11_gram506_left.bind (run row27034Orientation.signs 13 0x4210218082b686408430b21080b3b453b143b310b12065b0b260)) = box27034_11_gram507_run0 := by decide +kernel

private theorem box27034_11_gram507_run : box27034_11_gram506_left.bind (run row27034Orientation.signs 13 0x4210218082b686408430b21080b3b453b143b310b12065b0b260) = box27034_11_gram507_run0 :=
  box27034_11_gram507_run0_eq

private def box27034_11_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram507_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram507_left : Option (Grid 12) := box27034_11_gram507_leftRows.map Grid.ofRows
private theorem box27034_11_gram507_left_eq : splitChild? row27034Orientation.signs box27034_11_gram507_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram507_left := by decide +kernel

private def box27034_11_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram507_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram507_right : Option (Grid 12) := box27034_11_gram507_rightRows.map Grid.ofRows
private theorem box27034_11_gram507_right_eq : splitChild? row27034Orientation.signs box27034_11_gram507_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram507_right := by decide +kernel

private def box27034_11_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram507_left.bind (run row27034Orientation.signs 14 0x3021324021404230213042b6b4633241218063b882b642b663b48640))).map Grid.toRows)
private def box27034_11_gram508_run0 : Option (Grid 12) := box27034_11_gram508_run0Rows.map Grid.ofRows
private theorem box27034_11_gram508_run0_eq : (box27034_11_gram507_left.bind (run row27034Orientation.signs 14 0x3021324021404230213042b6b4633241218063b882b642b663b48640)) = box27034_11_gram508_run0 := by decide +kernel

private theorem box27034_11_gram508_run : box27034_11_gram507_left.bind (run row27034Orientation.signs 14 0x3021324021404230213042b6b4633241218063b882b642b663b48640) = box27034_11_gram508_run0 :=
  box27034_11_gram508_run0_eq

def box27034_11_gram508 : Tree 12 := .close 14 0x3021324021404230213042b6b4633241218063b882b642b663b48640
private theorem box27034_11_gram508_checked : box27034_11_gram508.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram507_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram508_run (by decide +kernel)

private def box27034_11_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram507_right.bind (run row27034Orientation.signs 4 0x50b660b550646540))).map Grid.toRows)
private def box27034_11_gram509_run0 : Option (Grid 12) := box27034_11_gram509_run0Rows.map Grid.ofRows
private theorem box27034_11_gram509_run0_eq : (box27034_11_gram507_right.bind (run row27034Orientation.signs 4 0x50b660b550646540)) = box27034_11_gram509_run0 := by decide +kernel

private theorem box27034_11_gram509_run : box27034_11_gram507_right.bind (run row27034Orientation.signs 4 0x50b660b550646540) = box27034_11_gram509_run0 :=
  box27034_11_gram509_run0_eq

def box27034_11_gram509 : Tree 12 := .close 4 0x50b660b550646540
private theorem box27034_11_gram509_checked : box27034_11_gram509.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram507_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram509_run (by decide +kernel)

def box27034_11_gram507 : Tree 12 := .split 13 0x4210218082b686408430b21080b3b453b143b310b12065b0b260 4 6 (-71177256309251) box27034_11_gram508 box27034_11_gram509
private theorem box27034_11_gram507_checked : box27034_11_gram507.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram506_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram507_run box27034_11_gram507_left_eq box27034_11_gram507_right_eq box27034_11_gram508_checked box27034_11_gram509_checked

private def box27034_11_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram506_right.bind (run row27034Orientation.signs 3 0x10b3b062b210))).map Grid.toRows)
private def box27034_11_gram510_run0 : Option (Grid 12) := box27034_11_gram510_run0Rows.map Grid.ofRows
private theorem box27034_11_gram510_run0_eq : (box27034_11_gram506_right.bind (run row27034Orientation.signs 3 0x10b3b062b210)) = box27034_11_gram510_run0 := by decide +kernel

private theorem box27034_11_gram510_run : box27034_11_gram506_right.bind (run row27034Orientation.signs 3 0x10b3b062b210) = box27034_11_gram510_run0 :=
  box27034_11_gram510_run0_eq

def box27034_11_gram510 : Tree 12 := .close 3 0x10b3b062b210
private theorem box27034_11_gram510_checked : box27034_11_gram510.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram506_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram510_run (by decide +kernel)

def box27034_11_gram506 : Tree 12 := .split 6 0xb143541054b350b3b430b310 0 6 (162539828117554) box27034_11_gram507 box27034_11_gram510
private theorem box27034_11_gram506_checked : box27034_11_gram506.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram492_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram506_run box27034_11_gram506_left_eq box27034_11_gram506_right_eq box27034_11_gram507_checked box27034_11_gram510_checked

def box27034_11_gram492 : Tree 12 := .split 0 0x0 0 11 (161436592998150) box27034_11_gram493 box27034_11_gram506
private theorem box27034_11_gram492_checked : box27034_11_gram492.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram450_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram492_run box27034_11_gram492_left_eq box27034_11_gram492_right_eq box27034_11_gram493_checked box27034_11_gram506_checked

def box27034_11_gram450 : Tree 12 := .split 1 0x6120 4 6 (-116858542213403) box27034_11_gram451 box27034_11_gram492
theorem box27034_11_gram450_checked : box27034_11_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram382_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram450_run box27034_11_gram450_left_eq box27034_11_gram450_right_eq box27034_11_gram451_checked box27034_11_gram492_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
