module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram362_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_9_gram434_run0 : Option (Grid 12) := box27034_9_gram434_run0Rows.map Grid.ofRows
private theorem box27034_9_gram434_run0_eq : (box27034_9_gram362_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_9_gram434_run0 := by decide +kernel

private theorem box27034_9_gram434_run : box27034_9_gram362_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_9_gram434_run0 :=
  box27034_9_gram434_run0_eq

private def box27034_9_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram434_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box27034_9_gram434_left : Option (Grid 12) := box27034_9_gram434_leftRows.map Grid.ofRows
private theorem box27034_9_gram434_left_eq : splitChild? row27034Orientation.signs box27034_9_gram434_run0 0 0 4 6 (-115399824534878) false = box27034_9_gram434_left := by decide +kernel

private def box27034_9_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram434_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box27034_9_gram434_right : Option (Grid 12) := box27034_9_gram434_rightRows.map Grid.ofRows
private theorem box27034_9_gram434_right_eq : splitChild? row27034Orientation.signs box27034_9_gram434_run0 0 0 4 6 (-115399824534878) true = box27034_9_gram434_right := by decide +kernel

private def box27034_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram434_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_9_gram435_run0 : Option (Grid 12) := box27034_9_gram435_run0Rows.map Grid.ofRows
private theorem box27034_9_gram435_run0_eq : (box27034_9_gram434_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_9_gram435_run0 := by decide +kernel

private theorem box27034_9_gram435_run : box27034_9_gram434_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_9_gram435_run0 :=
  box27034_9_gram435_run0_eq

private def box27034_9_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram435_run0 0 0 0 11 (160487578222319) false).map Grid.toRows)
private def box27034_9_gram435_left : Option (Grid 12) := box27034_9_gram435_leftRows.map Grid.ofRows
private theorem box27034_9_gram435_left_eq : splitChild? row27034Orientation.signs box27034_9_gram435_run0 0 0 0 11 (160487578222319) false = box27034_9_gram435_left := by decide +kernel

private def box27034_9_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram435_run0 0 0 0 11 (160487578222319) true).map Grid.toRows)
private def box27034_9_gram435_right : Option (Grid 12) := box27034_9_gram435_rightRows.map Grid.ofRows
private theorem box27034_9_gram435_right_eq : splitChild? row27034Orientation.signs box27034_9_gram435_run0 0 0 0 11 (160487578222319) true = box27034_9_gram435_right := by decide +kernel

private theorem box27034_9_gram436_run : box27034_9_gram435_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram435_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram435_left

private def box27034_9_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram435_left 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram436_left : Option (Grid 12) := box27034_9_gram436_leftRows.map Grid.ofRows
private theorem box27034_9_gram436_left_eq : splitChild? row27034Orientation.signs box27034_9_gram435_left 0 0 0 6 (161441033371359) false = box27034_9_gram436_left := by decide +kernel

private def box27034_9_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram435_left 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram436_right : Option (Grid 12) := box27034_9_gram436_rightRows.map Grid.ofRows
private theorem box27034_9_gram436_right_eq : splitChild? row27034Orientation.signs box27034_9_gram435_left 0 0 0 6 (161441033371359) true = box27034_9_gram436_right := by decide +kernel

private theorem box27034_9_gram437_run : box27034_9_gram436_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram436_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram436_left

private def box27034_9_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram436_left 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram437_left : Option (Grid 12) := box27034_9_gram437_leftRows.map Grid.ofRows
private theorem box27034_9_gram437_left_eq : splitChild? row27034Orientation.signs box27034_9_gram436_left 0 0 4 6 (-161441033371360) false = box27034_9_gram437_left := by decide +kernel

private def box27034_9_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram436_left 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram437_right : Option (Grid 12) := box27034_9_gram437_rightRows.map Grid.ofRows
private theorem box27034_9_gram437_right_eq : splitChild? row27034Orientation.signs box27034_9_gram436_left 0 0 4 6 (-161441033371360) true = box27034_9_gram437_right := by decide +kernel

private def box27034_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram437_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_9_gram438_run0 : Option (Grid 12) := box27034_9_gram438_run0Rows.map Grid.ofRows
private theorem box27034_9_gram438_run0_eq : (box27034_9_gram437_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_9_gram438_run0 := by decide +kernel

private theorem box27034_9_gram438_run : box27034_9_gram437_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_9_gram438_run0 :=
  box27034_9_gram438_run0_eq

private def box27034_9_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram438_run0 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram438_left : Option (Grid 12) := box27034_9_gram438_leftRows.map Grid.ofRows
private theorem box27034_9_gram438_left_eq : splitChild? row27034Orientation.signs box27034_9_gram438_run0 0 0 0 11 (136990246229558) false = box27034_9_gram438_left := by decide +kernel

private def box27034_9_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram438_run0 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram438_right : Option (Grid 12) := box27034_9_gram438_rightRows.map Grid.ofRows
private theorem box27034_9_gram438_right_eq : splitChild? row27034Orientation.signs box27034_9_gram438_run0 0 0 0 11 (136990246229558) true = box27034_9_gram438_right := by decide +kernel

private def box27034_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram438_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_9_gram439_run0 : Option (Grid 12) := box27034_9_gram439_run0Rows.map Grid.ofRows
private theorem box27034_9_gram439_run0_eq : (box27034_9_gram438_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_9_gram439_run0 := by decide +kernel

private theorem box27034_9_gram439_run : box27034_9_gram438_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_9_gram439_run0 :=
  box27034_9_gram439_run0_eq

private def box27034_9_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram439_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram439_left : Option (Grid 12) := box27034_9_gram439_leftRows.map Grid.ofRows
private theorem box27034_9_gram439_left_eq : splitChild? row27034Orientation.signs box27034_9_gram439_run0 0 0 0 6 (138420428953118) false = box27034_9_gram439_left := by decide +kernel

private def box27034_9_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram439_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram439_right : Option (Grid 12) := box27034_9_gram439_rightRows.map Grid.ofRows
private theorem box27034_9_gram439_right_eq : splitChild? row27034Orientation.signs box27034_9_gram439_run0 0 0 0 6 (138420428953118) true = box27034_9_gram439_right := by decide +kernel

private def box27034_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram439_left.bind (run row27034Orientation.signs 32 0x31203240429692b492b33241423121403210429692b3423121403210429692b3423121403210423121403210429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340))).map Grid.toRows)
private def box27034_9_gram440_run0 : Option (Grid 12) := box27034_9_gram440_run0Rows.map Grid.ofRows
private theorem box27034_9_gram440_run0_eq : (box27034_9_gram439_left.bind (run row27034Orientation.signs 32 0x31203240429692b492b33241423121403210429692b3423121403210429692b3423121403210423121403210429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340)) = box27034_9_gram440_run0 := by decide +kernel

private def box27034_9_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram440_run0.bind (run row27034Orientation.signs 10 0x31203240429692b492b332414231214032104296))).map Grid.toRows)
private def box27034_9_gram440_run32 : Option (Grid 12) := box27034_9_gram440_run32Rows.map Grid.ofRows
private theorem box27034_9_gram440_run32_eq : (box27034_9_gram440_run0.bind (run row27034Orientation.signs 10 0x31203240429692b492b332414231214032104296)) = box27034_9_gram440_run32 := by decide +kernel

private theorem box27034_9_gram440_run : box27034_9_gram439_left.bind (run row27034Orientation.signs 42 0x31203240429692b492b33241423121403210429692b3423121403210429692b3423121403210423121403210429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340) = box27034_9_gram440_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x31203240429692b492b33241423121403210429692b3423121403210429692b3423121403210423121403210429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340 box27034_9_gram440_run0_eq (box27034_9_gram440_run32_eq)

def box27034_9_gram440 : Tree 12 := .close 42 0x31203240429692b492b33241423121403210429692b3423121403210429692b3423121403210423121403210429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340
private theorem box27034_9_gram440_checked : box27034_9_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram439_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram440_run (by decide +kernel)

private def box27034_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram439_right.bind (run row27034Orientation.signs 22 0x32403210429692b4324142312140b410429692b3b9634231b120b31032104296936421b0b260b16061206310))).map Grid.toRows)
private def box27034_9_gram441_run0 : Option (Grid 12) := box27034_9_gram441_run0Rows.map Grid.ofRows
private theorem box27034_9_gram441_run0_eq : (box27034_9_gram439_right.bind (run row27034Orientation.signs 22 0x32403210429692b4324142312140b410429692b3b9634231b120b31032104296936421b0b260b16061206310)) = box27034_9_gram441_run0 := by decide +kernel

private theorem box27034_9_gram441_run : box27034_9_gram439_right.bind (run row27034Orientation.signs 22 0x32403210429692b4324142312140b410429692b3b9634231b120b31032104296936421b0b260b16061206310) = box27034_9_gram441_run0 :=
  box27034_9_gram441_run0_eq

def box27034_9_gram441 : Tree 12 := .close 22 0x32403210429692b4324142312140b410429692b3b9634231b120b31032104296936421b0b260b16061206310
private theorem box27034_9_gram441_checked : box27034_9_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram441_run (by decide +kernel)

def box27034_9_gram439 : Tree 12 := .split 1 0xb140 0 6 (138420428953118) box27034_9_gram440 box27034_9_gram441
private theorem box27034_9_gram439_checked : box27034_9_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram438_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram439_run box27034_9_gram439_left_eq box27034_9_gram439_right_eq box27034_9_gram440_checked box27034_9_gram441_checked

private def box27034_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram438_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130))).map Grid.toRows)
private def box27034_9_gram442_run0 : Option (Grid 12) := box27034_9_gram442_run0Rows.map Grid.ofRows
private theorem box27034_9_gram442_run0_eq : (box27034_9_gram438_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130)) = box27034_9_gram442_run0 := by decide +kernel

private theorem box27034_9_gram442_run : box27034_9_gram438_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130) = box27034_9_gram442_run0 :=
  box27034_9_gram442_run0_eq

private def box27034_9_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram442_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram442_left : Option (Grid 12) := box27034_9_gram442_leftRows.map Grid.ofRows
private theorem box27034_9_gram442_left_eq : splitChild? row27034Orientation.signs box27034_9_gram442_run0 0 0 0 6 (138420428953118) false = box27034_9_gram442_left := by decide +kernel

private def box27034_9_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram442_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram442_right : Option (Grid 12) := box27034_9_gram442_rightRows.map Grid.ofRows
private theorem box27034_9_gram442_right_eq : splitChild? row27034Orientation.signs box27034_9_gram442_run0 0 0 0 6 (138420428953118) true = box27034_9_gram442_right := by decide +kernel

private def box27034_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram442_left.bind (run row27034Orientation.signs 24 0x31203240429692b4b963324142312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340))).map Grid.toRows)
private def box27034_9_gram443_run0 : Option (Grid 12) := box27034_9_gram443_run0Rows.map Grid.ofRows
private theorem box27034_9_gram443_run0_eq : (box27034_9_gram442_left.bind (run row27034Orientation.signs 24 0x31203240429692b4b963324142312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340)) = box27034_9_gram443_run0 := by decide +kernel

private theorem box27034_9_gram443_run : box27034_9_gram442_left.bind (run row27034Orientation.signs 24 0x31203240429692b4b963324142312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340) = box27034_9_gram443_run0 :=
  box27034_9_gram443_run0_eq

def box27034_9_gram443 : Tree 12 := .close 24 0x31203240429692b4b963324142312140b410b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340
private theorem box27034_9_gram443_checked : box27034_9_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram442_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram443_run (by decide +kernel)

private def box27034_9_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram442_right.bind (run row27034Orientation.signs 25 0x403242313240214042303210429692b3b963324121404230b31032104296936492b3b963423132b021b0b260b16063406120))).map Grid.toRows)
private def box27034_9_gram444_run0 : Option (Grid 12) := box27034_9_gram444_run0Rows.map Grid.ofRows
private theorem box27034_9_gram444_run0_eq : (box27034_9_gram442_right.bind (run row27034Orientation.signs 25 0x403242313240214042303210429692b3b963324121404230b31032104296936492b3b963423132b021b0b260b16063406120)) = box27034_9_gram444_run0 := by decide +kernel

private theorem box27034_9_gram444_run : box27034_9_gram442_right.bind (run row27034Orientation.signs 25 0x403242313240214042303210429692b3b963324121404230b31032104296936492b3b963423132b021b0b260b16063406120) = box27034_9_gram444_run0 :=
  box27034_9_gram444_run0_eq

def box27034_9_gram444 : Tree 12 := .close 25 0x403242313240214042303210429692b3b963324121404230b31032104296936492b3b963423132b021b0b260b16063406120
private theorem box27034_9_gram444_checked : box27034_9_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram442_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram444_run (by decide +kernel)

def box27034_9_gram442 : Tree 12 := .split 8 0x4296b310321021b0b120b210b260b130 0 6 (138420428953118) box27034_9_gram443 box27034_9_gram444
private theorem box27034_9_gram442_checked : box27034_9_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram438_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram442_run box27034_9_gram442_left_eq box27034_9_gram442_right_eq box27034_9_gram443_checked box27034_9_gram444_checked

def box27034_9_gram438 : Tree 12 := .split 4 0x9364b49663946340 0 11 (136990246229558) box27034_9_gram439 box27034_9_gram442
private theorem box27034_9_gram438_checked : box27034_9_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram437_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram438_run box27034_9_gram438_left_eq box27034_9_gram438_right_eq box27034_9_gram439_checked box27034_9_gram442_checked

private theorem box27034_9_gram445_run : box27034_9_gram437_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram437_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram437_right

private def box27034_9_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram437_right 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram445_left : Option (Grid 12) := box27034_9_gram445_leftRows.map Grid.ofRows
private theorem box27034_9_gram445_left_eq : splitChild? row27034Orientation.signs box27034_9_gram437_right 0 0 0 11 (136990246229558) false = box27034_9_gram445_left := by decide +kernel

private def box27034_9_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram437_right 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram445_right : Option (Grid 12) := box27034_9_gram445_rightRows.map Grid.ofRows
private theorem box27034_9_gram445_right_eq : splitChild? row27034Orientation.signs box27034_9_gram437_right 0 0 0 11 (136990246229558) true = box27034_9_gram445_right := by decide +kernel

private def box27034_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram445_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130))).map Grid.toRows)
private def box27034_9_gram446_run0 : Option (Grid 12) := box27034_9_gram446_run0Rows.map Grid.ofRows
private theorem box27034_9_gram446_run0_eq : (box27034_9_gram445_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130)) = box27034_9_gram446_run0 := by decide +kernel

private theorem box27034_9_gram446_run : box27034_9_gram445_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130) = box27034_9_gram446_run0 :=
  box27034_9_gram446_run0_eq

private def box27034_9_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram446_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram446_left : Option (Grid 12) := box27034_9_gram446_leftRows.map Grid.ofRows
private theorem box27034_9_gram446_left_eq : splitChild? row27034Orientation.signs box27034_9_gram446_run0 0 0 0 6 (138420428953118) false = box27034_9_gram446_left := by decide +kernel

private def box27034_9_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram446_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram446_right : Option (Grid 12) := box27034_9_gram446_rightRows.map Grid.ofRows
private theorem box27034_9_gram446_right_eq : splitChild? row27034Orientation.signs box27034_9_gram446_run0 0 0 0 6 (138420428953118) true = box27034_9_gram446_right := by decide +kernel

private def box27034_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram446_left.bind (run row27034Orientation.signs 3 0x631061b0b260))).map Grid.toRows)
private def box27034_9_gram447_run0 : Option (Grid 12) := box27034_9_gram447_run0Rows.map Grid.ofRows
private theorem box27034_9_gram447_run0_eq : (box27034_9_gram446_left.bind (run row27034Orientation.signs 3 0x631061b0b260)) = box27034_9_gram447_run0 := by decide +kernel

private theorem box27034_9_gram447_run : box27034_9_gram446_left.bind (run row27034Orientation.signs 3 0x631061b0b260) = box27034_9_gram447_run0 :=
  box27034_9_gram447_run0_eq

private def box27034_9_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram447_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram447_left : Option (Grid 12) := box27034_9_gram447_leftRows.map Grid.ofRows
private theorem box27034_9_gram447_left_eq : splitChild? row27034Orientation.signs box27034_9_gram447_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram447_left := by decide +kernel

private def box27034_9_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram447_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram447_right : Option (Grid 12) := box27034_9_gram447_rightRows.map Grid.ofRows
private theorem box27034_9_gram447_right_eq : splitChild? row27034Orientation.signs box27034_9_gram447_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram447_right := by decide +kernel

private def box27034_9_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram447_left.bind (run row27034Orientation.signs 12 0xb29492b3b96342b0b460b410b31063109364b16063406140))).map Grid.toRows)
private def box27034_9_gram448_run0 : Option (Grid 12) := box27034_9_gram448_run0Rows.map Grid.ofRows
private theorem box27034_9_gram448_run0_eq : (box27034_9_gram447_left.bind (run row27034Orientation.signs 12 0xb29492b3b96342b0b460b410b31063109364b16063406140)) = box27034_9_gram448_run0 := by decide +kernel

private theorem box27034_9_gram448_run : box27034_9_gram447_left.bind (run row27034Orientation.signs 12 0xb29492b3b96342b0b460b410b31063109364b16063406140) = box27034_9_gram448_run0 :=
  box27034_9_gram448_run0_eq

def box27034_9_gram448 : Tree 12 := .close 12 0xb29492b3b96342b0b460b410b31063109364b16063406140
private theorem box27034_9_gram448_checked : box27034_9_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram447_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram448_run (by decide +kernel)

private def box27034_9_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram447_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_9_gram449_run0 : Option (Grid 12) := box27034_9_gram449_run0Rows.map Grid.ofRows
private theorem box27034_9_gram449_run0_eq : (box27034_9_gram447_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_9_gram449_run0 := by decide +kernel

private theorem box27034_9_gram449_run : box27034_9_gram447_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_9_gram449_run0 :=
  box27034_9_gram449_run0_eq

def box27034_9_gram449 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_9_gram449_checked : box27034_9_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram447_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram449_run (by decide +kernel)

def box27034_9_gram447 : Tree 12 := .split 3 0x631061b0b260 4 6 (-138420428953119) box27034_9_gram448 box27034_9_gram449
private theorem box27034_9_gram447_checked : box27034_9_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram446_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram447_run box27034_9_gram447_left_eq box27034_9_gram447_right_eq box27034_9_gram448_checked box27034_9_gram449_checked

private def box27034_9_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram446_right.bind (run row27034Orientation.signs 14 0x429692b3b963b410b3103210936421b0b120631061b0b26063406120))).map Grid.toRows)
private def box27034_9_gram450_run0 : Option (Grid 12) := box27034_9_gram450_run0Rows.map Grid.ofRows
private theorem box27034_9_gram450_run0_eq : (box27034_9_gram446_right.bind (run row27034Orientation.signs 14 0x429692b3b963b410b3103210936421b0b120631061b0b26063406120)) = box27034_9_gram450_run0 := by decide +kernel

private theorem box27034_9_gram450_run : box27034_9_gram446_right.bind (run row27034Orientation.signs 14 0x429692b3b963b410b3103210936421b0b120631061b0b26063406120) = box27034_9_gram450_run0 :=
  box27034_9_gram450_run0_eq

private def box27034_9_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram450_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram450_left : Option (Grid 12) := box27034_9_gram450_leftRows.map Grid.ofRows
private theorem box27034_9_gram450_left_eq : splitChild? row27034Orientation.signs box27034_9_gram450_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram450_left := by decide +kernel

private def box27034_9_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram450_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram450_right : Option (Grid 12) := box27034_9_gram450_rightRows.map Grid.ofRows
private theorem box27034_9_gram450_right_eq : splitChild? row27034Orientation.signs box27034_9_gram450_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram450_right := by decide +kernel

private def box27034_9_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram450_left.bind (run row27034Orientation.signs 7 0x429692b3b9636340631042606140))).map Grid.toRows)
private def box27034_9_gram451_run0 : Option (Grid 12) := box27034_9_gram451_run0Rows.map Grid.ofRows
private theorem box27034_9_gram451_run0_eq : (box27034_9_gram450_left.bind (run row27034Orientation.signs 7 0x429692b3b9636340631042606140)) = box27034_9_gram451_run0 := by decide +kernel

private theorem box27034_9_gram451_run : box27034_9_gram450_left.bind (run row27034Orientation.signs 7 0x429692b3b9636340631042606140) = box27034_9_gram451_run0 :=
  box27034_9_gram451_run0_eq

def box27034_9_gram451 : Tree 12 := .close 7 0x429692b3b9636340631042606140
private theorem box27034_9_gram451_checked : box27034_9_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram450_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram451_run (by decide +kernel)

private def box27034_9_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram450_right.bind (run row27034Orientation.signs 7 0xb294b96492b3b963b46042606340))).map Grid.toRows)
private def box27034_9_gram452_run0 : Option (Grid 12) := box27034_9_gram452_run0Rows.map Grid.ofRows
private theorem box27034_9_gram452_run0_eq : (box27034_9_gram450_right.bind (run row27034Orientation.signs 7 0xb294b96492b3b963b46042606340)) = box27034_9_gram452_run0 := by decide +kernel

private theorem box27034_9_gram452_run : box27034_9_gram450_right.bind (run row27034Orientation.signs 7 0xb294b96492b3b963b46042606340) = box27034_9_gram452_run0 :=
  box27034_9_gram452_run0_eq

def box27034_9_gram452 : Tree 12 := .close 7 0xb294b96492b3b963b46042606340
private theorem box27034_9_gram452_checked : box27034_9_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram450_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram452_run (by decide +kernel)

def box27034_9_gram450 : Tree 12 := .split 14 0x429692b3b963b410b3103210936421b0b120631061b0b26063406120 4 6 (-138420428953119) box27034_9_gram451 box27034_9_gram452
private theorem box27034_9_gram450_checked : box27034_9_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram446_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram450_run box27034_9_gram450_left_eq box27034_9_gram450_right_eq box27034_9_gram451_checked box27034_9_gram452_checked

def box27034_9_gram446 : Tree 12 := .split 7 0x42314210321021b0b260b430b130 0 6 (138420428953118) box27034_9_gram447 box27034_9_gram450
private theorem box27034_9_gram446_checked : box27034_9_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram445_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram446_run box27034_9_gram446_left_eq box27034_9_gram446_right_eq box27034_9_gram447_checked box27034_9_gram450_checked

private def box27034_9_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram445_right.bind (run row27034Orientation.signs 6 0x61b0b120b260b430b130b310))).map Grid.toRows)
private def box27034_9_gram453_run0 : Option (Grid 12) := box27034_9_gram453_run0Rows.map Grid.ofRows
private theorem box27034_9_gram453_run0_eq : (box27034_9_gram445_right.bind (run row27034Orientation.signs 6 0x61b0b120b260b430b130b310)) = box27034_9_gram453_run0 := by decide +kernel

private theorem box27034_9_gram453_run : box27034_9_gram445_right.bind (run row27034Orientation.signs 6 0x61b0b120b260b430b130b310) = box27034_9_gram453_run0 :=
  box27034_9_gram453_run0_eq

private def box27034_9_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram453_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram453_left : Option (Grid 12) := box27034_9_gram453_leftRows.map Grid.ofRows
private theorem box27034_9_gram453_left_eq : splitChild? row27034Orientation.signs box27034_9_gram453_run0 0 0 0 6 (138420428953118) false = box27034_9_gram453_left := by decide +kernel

private def box27034_9_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram453_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram453_right : Option (Grid 12) := box27034_9_gram453_rightRows.map Grid.ofRows
private theorem box27034_9_gram453_right_eq : splitChild? row27034Orientation.signs box27034_9_gram453_run0 0 0 0 6 (138420428953118) true = box27034_9_gram453_right := by decide +kernel

private def box27034_9_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram453_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_9_gram454_run0 : Option (Grid 12) := box27034_9_gram454_run0Rows.map Grid.ofRows
private theorem box27034_9_gram454_run0_eq : (box27034_9_gram453_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_9_gram454_run0 := by decide +kernel

private theorem box27034_9_gram454_run : box27034_9_gram453_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_9_gram454_run0 :=
  box27034_9_gram454_run0_eq

def box27034_9_gram454 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_9_gram454_checked : box27034_9_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram453_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram454_run (by decide +kernel)

private def box27034_9_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram453_right.bind (run row27034Orientation.signs 18 0x6420429692b3b9639364423121b0b120b3106310321061b021b0b2604260b16063406120))).map Grid.toRows)
private def box27034_9_gram455_run0 : Option (Grid 12) := box27034_9_gram455_run0Rows.map Grid.ofRows
private theorem box27034_9_gram455_run0_eq : (box27034_9_gram453_right.bind (run row27034Orientation.signs 18 0x6420429692b3b9639364423121b0b120b3106310321061b021b0b2604260b16063406120)) = box27034_9_gram455_run0 := by decide +kernel

private theorem box27034_9_gram455_run : box27034_9_gram453_right.bind (run row27034Orientation.signs 18 0x6420429692b3b9639364423121b0b120b3106310321061b021b0b2604260b16063406120) = box27034_9_gram455_run0 :=
  box27034_9_gram455_run0_eq

def box27034_9_gram455 : Tree 12 := .close 18 0x6420429692b3b9639364423121b0b120b3106310321061b021b0b2604260b16063406120
private theorem box27034_9_gram455_checked : box27034_9_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram453_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram455_run (by decide +kernel)

def box27034_9_gram453 : Tree 12 := .split 6 0x61b0b120b260b430b130b310 0 6 (138420428953118) box27034_9_gram454 box27034_9_gram455
private theorem box27034_9_gram453_checked : box27034_9_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram445_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram453_run box27034_9_gram453_left_eq box27034_9_gram453_right_eq box27034_9_gram454_checked box27034_9_gram455_checked

def box27034_9_gram445 : Tree 12 := .split 0 0x0 0 11 (136990246229558) box27034_9_gram446 box27034_9_gram453
private theorem box27034_9_gram445_checked : box27034_9_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram437_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram445_run box27034_9_gram445_left_eq box27034_9_gram445_right_eq box27034_9_gram446_checked box27034_9_gram453_checked

def box27034_9_gram437 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram438 box27034_9_gram445
private theorem box27034_9_gram437_checked : box27034_9_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram436_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram437_run box27034_9_gram437_left_eq box27034_9_gram437_right_eq box27034_9_gram438_checked box27034_9_gram445_checked

private def box27034_9_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram436_right.bind (run row27034Orientation.signs 6 0xb3104261b120b26061406120))).map Grid.toRows)
private def box27034_9_gram456_run0 : Option (Grid 12) := box27034_9_gram456_run0Rows.map Grid.ofRows
private theorem box27034_9_gram456_run0_eq : (box27034_9_gram436_right.bind (run row27034Orientation.signs 6 0xb3104261b120b26061406120)) = box27034_9_gram456_run0 := by decide +kernel

private theorem box27034_9_gram456_run : box27034_9_gram436_right.bind (run row27034Orientation.signs 6 0xb3104261b120b26061406120) = box27034_9_gram456_run0 :=
  box27034_9_gram456_run0_eq

private def box27034_9_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram456_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram456_left : Option (Grid 12) := box27034_9_gram456_leftRows.map Grid.ofRows
private theorem box27034_9_gram456_left_eq : splitChild? row27034Orientation.signs box27034_9_gram456_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram456_left := by decide +kernel

private def box27034_9_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram456_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram456_right : Option (Grid 12) := box27034_9_gram456_rightRows.map Grid.ofRows
private theorem box27034_9_gram456_right_eq : splitChild? row27034Orientation.signs box27034_9_gram456_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram456_right := by decide +kernel

private def box27034_9_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram456_left.bind (run row27034Orientation.signs 31 0x3240423032104296329692b3b9636431b2606340614021404296936492b3b963426164316031b26021606340614032109364643160316394216063406140))).map Grid.toRows)
private def box27034_9_gram457_run0 : Option (Grid 12) := box27034_9_gram457_run0Rows.map Grid.ofRows
private theorem box27034_9_gram457_run0_eq : (box27034_9_gram456_left.bind (run row27034Orientation.signs 31 0x3240423032104296329692b3b9636431b2606340614021404296936492b3b963426164316031b26021606340614032109364643160316394216063406140)) = box27034_9_gram457_run0 := by decide +kernel

private theorem box27034_9_gram457_run : box27034_9_gram456_left.bind (run row27034Orientation.signs 31 0x3240423032104296329692b3b9636431b2606340614021404296936492b3b963426164316031b26021606340614032109364643160316394216063406140) = box27034_9_gram457_run0 :=
  box27034_9_gram457_run0_eq

def box27034_9_gram457 : Tree 12 := .close 31 0x3240423032104296329692b3b9636431b2606340614021404296936492b3b963426164316031b26021606340614032109364643160316394216063406140
private theorem box27034_9_gram457_checked : box27034_9_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram456_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram457_run (by decide +kernel)

private def box27034_9_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram456_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_9_gram458_run0 : Option (Grid 12) := box27034_9_gram458_run0Rows.map Grid.ofRows
private theorem box27034_9_gram458_run0_eq : (box27034_9_gram456_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_9_gram458_run0 := by decide +kernel

private theorem box27034_9_gram458_run : box27034_9_gram456_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_9_gram458_run0 :=
  box27034_9_gram458_run0_eq

private def box27034_9_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram458_run0 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram458_left : Option (Grid 12) := box27034_9_gram458_leftRows.map Grid.ofRows
private theorem box27034_9_gram458_left_eq : splitChild? row27034Orientation.signs box27034_9_gram458_run0 0 0 0 11 (136990246229558) false = box27034_9_gram458_left := by decide +kernel

private def box27034_9_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram458_run0 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram458_right : Option (Grid 12) := box27034_9_gram458_rightRows.map Grid.ofRows
private theorem box27034_9_gram458_right_eq : splitChild? row27034Orientation.signs box27034_9_gram458_run0 0 0 0 11 (136990246229558) true = box27034_9_gram458_right := by decide +kernel

private def box27034_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram458_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_9_gram459_run0 : Option (Grid 12) := box27034_9_gram459_run0Rows.map Grid.ofRows
private theorem box27034_9_gram459_run0_eq : (box27034_9_gram458_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_9_gram459_run0 := by decide +kernel

private theorem box27034_9_gram459_run : box27034_9_gram458_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_9_gram459_run0 :=
  box27034_9_gram459_run0_eq

private def box27034_9_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram459_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram459_left : Option (Grid 12) := box27034_9_gram459_leftRows.map Grid.ofRows
private theorem box27034_9_gram459_left_eq : splitChild? row27034Orientation.signs box27034_9_gram459_run0 0 0 0 6 (184461637789600) false = box27034_9_gram459_left := by decide +kernel

private def box27034_9_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram459_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram459_right : Option (Grid 12) := box27034_9_gram459_rightRows.map Grid.ofRows
private theorem box27034_9_gram459_right_eq : splitChild? row27034Orientation.signs box27034_9_gram459_run0 0 0 0 6 (184461637789600) true = box27034_9_gram459_right := by decide +kernel

private def box27034_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram459_left.bind (run row27034Orientation.signs 8 0xb410b3104231b120321021b0b260b160))).map Grid.toRows)
private def box27034_9_gram460_run0 : Option (Grid 12) := box27034_9_gram460_run0Rows.map Grid.ofRows
private theorem box27034_9_gram460_run0_eq : (box27034_9_gram459_left.bind (run row27034Orientation.signs 8 0xb410b3104231b120321021b0b260b160)) = box27034_9_gram460_run0 := by decide +kernel

private theorem box27034_9_gram460_run : box27034_9_gram459_left.bind (run row27034Orientation.signs 8 0xb410b3104231b120321021b0b260b160) = box27034_9_gram460_run0 :=
  box27034_9_gram460_run0_eq

private def box27034_9_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram460_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram460_left : Option (Grid 12) := box27034_9_gram460_leftRows.map Grid.ofRows
private theorem box27034_9_gram460_left_eq : splitChild? row27034Orientation.signs box27034_9_gram460_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram460_left := by decide +kernel

private def box27034_9_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram460_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram460_right : Option (Grid 12) := box27034_9_gram460_rightRows.map Grid.ofRows
private theorem box27034_9_gram460_right_eq : splitChild? row27034Orientation.signs box27034_9_gram460_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram460_right := by decide +kernel

private def box27034_9_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram460_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340))).map Grid.toRows)
private def box27034_9_gram461_run0 : Option (Grid 12) := box27034_9_gram461_run0Rows.map Grid.ofRows
private theorem box27034_9_gram461_run0_eq : (box27034_9_gram460_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340)) = box27034_9_gram461_run0 := by decide +kernel

private theorem box27034_9_gram461_run : box27034_9_gram460_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340) = box27034_9_gram461_run0 :=
  box27034_9_gram461_run0_eq

def box27034_9_gram461 : Tree 12 := .close 9 0x423042963296936492b3b963639493646340
private theorem box27034_9_gram461_checked : box27034_9_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram460_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram461_run (by decide +kernel)

private def box27034_9_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram460_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46042606340))).map Grid.toRows)
private def box27034_9_gram462_run0 : Option (Grid 12) := box27034_9_gram462_run0Rows.map Grid.ofRows
private theorem box27034_9_gram462_run0_eq : (box27034_9_gram460_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46042606340)) = box27034_9_gram462_run0 := by decide +kernel

private theorem box27034_9_gram462_run : box27034_9_gram460_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46042606340) = box27034_9_gram462_run0 :=
  box27034_9_gram462_run0_eq

def box27034_9_gram462 : Tree 12 := .close 8 0x429692b4b96492b3b963b46042606340
private theorem box27034_9_gram462_checked : box27034_9_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram460_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram462_run (by decide +kernel)

def box27034_9_gram460 : Tree 12 := .split 8 0xb410b3104231b120321021b0b260b160 4 6 (-138420428953119) box27034_9_gram461 box27034_9_gram462
private theorem box27034_9_gram460_checked : box27034_9_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram459_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram460_run box27034_9_gram460_left_eq box27034_9_gram460_right_eq box27034_9_gram461_checked box27034_9_gram462_checked

private def box27034_9_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram459_right.bind (run row27034Orientation.signs 26 0x43203210429692b4b963324142312140b420b4104296936492b3b963423121b0b120b31063103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_9_gram463_run0 : Option (Grid 12) := box27034_9_gram463_run0Rows.map Grid.ofRows
private theorem box27034_9_gram463_run0_eq : (box27034_9_gram459_right.bind (run row27034Orientation.signs 26 0x43203210429692b4b963324142312140b420b4104296936492b3b963423121b0b120b31063103210936421b0b260b16063406120)) = box27034_9_gram463_run0 := by decide +kernel

private theorem box27034_9_gram463_run : box27034_9_gram459_right.bind (run row27034Orientation.signs 26 0x43203210429692b4b963324142312140b420b4104296936492b3b963423121b0b120b31063103210936421b0b260b16063406120) = box27034_9_gram463_run0 :=
  box27034_9_gram463_run0_eq

def box27034_9_gram463 : Tree 12 := .close 26 0x43203210429692b4b963324142312140b420b4104296936492b3b963423121b0b120b31063103210936421b0b260b16063406120
private theorem box27034_9_gram463_checked : box27034_9_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram459_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram463_run (by decide +kernel)

def box27034_9_gram459 : Tree 12 := .split 2 0xb430b130 0 6 (184461637789600) box27034_9_gram460 box27034_9_gram463
private theorem box27034_9_gram459_checked : box27034_9_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram458_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram459_run box27034_9_gram459_left_eq box27034_9_gram459_right_eq box27034_9_gram460_checked box27034_9_gram463_checked

private def box27034_9_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram458_right.bind (run row27034Orientation.signs 29 0x31203240429692b33241423121403210429692b342312140429693b4b96492b34231b410b3103210b96421b0b120b410b210b260b430b130b120))).map Grid.toRows)
private def box27034_9_gram464_run0 : Option (Grid 12) := box27034_9_gram464_run0Rows.map Grid.ofRows
private theorem box27034_9_gram464_run0_eq : (box27034_9_gram458_right.bind (run row27034Orientation.signs 29 0x31203240429692b33241423121403210429692b342312140429693b4b96492b34231b410b3103210b96421b0b120b410b210b260b430b130b120)) = box27034_9_gram464_run0 := by decide +kernel

private theorem box27034_9_gram464_run : box27034_9_gram458_right.bind (run row27034Orientation.signs 29 0x31203240429692b33241423121403210429692b342312140429693b4b96492b34231b410b3103210b96421b0b120b410b210b260b430b130b120) = box27034_9_gram464_run0 :=
  box27034_9_gram464_run0_eq

def box27034_9_gram464 : Tree 12 := .close 29 0x31203240429692b33241423121403210429692b342312140429693b4b96492b34231b410b3103210b96421b0b120b410b210b260b430b130b120
private theorem box27034_9_gram464_checked : box27034_9_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram458_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram464_run (by decide +kernel)

def box27034_9_gram458 : Tree 12 := .split 2 0x93646340 0 11 (136990246229558) box27034_9_gram459 box27034_9_gram464
private theorem box27034_9_gram458_checked : box27034_9_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram456_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram458_run box27034_9_gram458_left_eq box27034_9_gram458_right_eq box27034_9_gram459_checked box27034_9_gram464_checked

def box27034_9_gram456 : Tree 12 := .split 6 0xb3104261b120b26061406120 4 6 (-161441033371360) box27034_9_gram457 box27034_9_gram458
private theorem box27034_9_gram456_checked : box27034_9_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram436_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram456_run box27034_9_gram456_left_eq box27034_9_gram456_right_eq box27034_9_gram457_checked box27034_9_gram458_checked

def box27034_9_gram436 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box27034_9_gram437 box27034_9_gram456
private theorem box27034_9_gram436_checked : box27034_9_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram435_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram436_run box27034_9_gram436_left_eq box27034_9_gram436_right_eq box27034_9_gram437_checked box27034_9_gram456_checked

private def box27034_9_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram435_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_9_gram465_run0 : Option (Grid 12) := box27034_9_gram465_run0Rows.map Grid.ofRows
private theorem box27034_9_gram465_run0_eq : (box27034_9_gram435_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_9_gram465_run0 := by decide +kernel

private theorem box27034_9_gram465_run : box27034_9_gram435_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_9_gram465_run0 :=
  box27034_9_gram465_run0_eq

private def box27034_9_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram465_run0 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram465_left : Option (Grid 12) := box27034_9_gram465_leftRows.map Grid.ofRows
private theorem box27034_9_gram465_left_eq : splitChild? row27034Orientation.signs box27034_9_gram465_run0 0 0 0 6 (161441033371359) false = box27034_9_gram465_left := by decide +kernel

private def box27034_9_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram465_run0 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram465_right : Option (Grid 12) := box27034_9_gram465_rightRows.map Grid.ofRows
private theorem box27034_9_gram465_right_eq : splitChild? row27034Orientation.signs box27034_9_gram465_run0 0 0 0 6 (161441033371359) true = box27034_9_gram465_right := by decide +kernel

private def box27034_9_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram465_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_9_gram466_run0 : Option (Grid 12) := box27034_9_gram466_run0Rows.map Grid.ofRows
private theorem box27034_9_gram466_run0_eq : (box27034_9_gram465_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_9_gram466_run0 := by decide +kernel

private theorem box27034_9_gram466_run : box27034_9_gram465_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_9_gram466_run0 :=
  box27034_9_gram466_run0_eq

private def box27034_9_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram466_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram466_left : Option (Grid 12) := box27034_9_gram466_leftRows.map Grid.ofRows
private theorem box27034_9_gram466_left_eq : splitChild? row27034Orientation.signs box27034_9_gram466_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram466_left := by decide +kernel

private def box27034_9_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram466_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram466_right : Option (Grid 12) := box27034_9_gram466_rightRows.map Grid.ofRows
private theorem box27034_9_gram466_right_eq : splitChild? row27034Orientation.signs box27034_9_gram466_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram466_right := by decide +kernel

private def box27034_9_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram466_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_9_gram467_run0 : Option (Grid 12) := box27034_9_gram467_run0Rows.map Grid.ofRows
private theorem box27034_9_gram467_run0_eq : (box27034_9_gram466_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_9_gram467_run0 := by decide +kernel

private theorem box27034_9_gram467_run : box27034_9_gram466_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_9_gram467_run0 :=
  box27034_9_gram467_run0_eq

private def box27034_9_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram467_run0 0 0 0 11 (183984910215080) false).map Grid.toRows)
private def box27034_9_gram467_left : Option (Grid 12) := box27034_9_gram467_leftRows.map Grid.ofRows
private theorem box27034_9_gram467_left_eq : splitChild? row27034Orientation.signs box27034_9_gram467_run0 0 0 0 11 (183984910215080) false = box27034_9_gram467_left := by decide +kernel

private def box27034_9_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram467_run0 0 0 0 11 (183984910215080) true).map Grid.toRows)
private def box27034_9_gram467_right : Option (Grid 12) := box27034_9_gram467_rightRows.map Grid.ofRows
private theorem box27034_9_gram467_right_eq : splitChild? row27034Orientation.signs box27034_9_gram467_run0 0 0 0 11 (183984910215080) true = box27034_9_gram467_right := by decide +kernel

private def box27034_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram467_left.bind (run row27034Orientation.signs 32 0x2194926492b3b943914393b29162b942b261b431423161b021404230b120321092b693b492b3b963b943b261324161b02140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_9_gram468_run0 : Option (Grid 12) := box27034_9_gram468_run0Rows.map Grid.ofRows
private theorem box27034_9_gram468_run0_eq : (box27034_9_gram467_left.bind (run row27034Orientation.signs 32 0x2194926492b3b943914393b29162b942b261b431423161b021404230b120321092b693b492b3b963b943b261324161b02140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130)) = box27034_9_gram468_run0 := by decide +kernel

private def box27034_9_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram468_run0.bind (run row27034Orientation.signs 8 0x2194926492b3b943914393b29162b942))).map Grid.toRows)
private def box27034_9_gram468_run32 : Option (Grid 12) := box27034_9_gram468_run32Rows.map Grid.ofRows
private theorem box27034_9_gram468_run32_eq : (box27034_9_gram468_run0.bind (run row27034Orientation.signs 8 0x2194926492b3b943914393b29162b942)) = box27034_9_gram468_run32 := by decide +kernel

private theorem box27034_9_gram468_run : box27034_9_gram467_left.bind (run row27034Orientation.signs 40 0x2194926492b3b943914393b29162b942b261b431423161b021404230b120321092b693b492b3b963b943b261324161b02140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130) = box27034_9_gram468_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0x2194926492b3b943914393b29162b942b261b431423161b021404230b120321092b693b492b3b963b943b261324161b02140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130 box27034_9_gram468_run0_eq (box27034_9_gram468_run32_eq)

def box27034_9_gram468 : Tree 12 := .close 40 0x2194926492b3b943914393b29162b942b261b431423161b021404230b120321092b693b492b3b963b943b261324161b02140b410b310321042b6b431423121b0b120b210321042b621b0b260b430b130
private theorem box27034_9_gram468_checked : box27034_9_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram467_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram468_run (by decide +kernel)

private def box27034_9_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram467_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram469_run0 : Option (Grid 12) := box27034_9_gram469_run0Rows.map Grid.ofRows
private theorem box27034_9_gram469_run0_eq : (box27034_9_gram467_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram469_run0 := by decide +kernel

private theorem box27034_9_gram469_run : box27034_9_gram467_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram469_run0 :=
  box27034_9_gram469_run0_eq

def box27034_9_gram469 : Tree 12 := .close 1 0xb130
private theorem box27034_9_gram469_checked : box27034_9_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram467_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram469_run (by decide +kernel)

def box27034_9_gram467 : Tree 12 := .split 3 0x936463946340 0 11 (183984910215080) box27034_9_gram468 box27034_9_gram469
private theorem box27034_9_gram467_checked : box27034_9_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram466_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram467_run box27034_9_gram467_left_eq box27034_9_gram467_right_eq box27034_9_gram468_checked box27034_9_gram469_checked

private theorem box27034_9_gram470_run : box27034_9_gram466_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram466_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram466_right

private def box27034_9_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram466_right 0 0 0 11 (183984910215080) false).map Grid.toRows)
private def box27034_9_gram470_left : Option (Grid 12) := box27034_9_gram470_leftRows.map Grid.ofRows
private theorem box27034_9_gram470_left_eq : splitChild? row27034Orientation.signs box27034_9_gram466_right 0 0 0 11 (183984910215080) false = box27034_9_gram470_left := by decide +kernel

private def box27034_9_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram466_right 0 0 0 11 (183984910215080) true).map Grid.toRows)
private def box27034_9_gram470_right : Option (Grid 12) := box27034_9_gram470_rightRows.map Grid.ofRows
private theorem box27034_9_gram470_right_eq : splitChild? row27034Orientation.signs box27034_9_gram466_right 0 0 0 11 (183984910215080) true = box27034_9_gram470_right := by decide +kernel

private def box27034_9_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram470_left.bind (run row27034Orientation.signs 13 0x423121b03240b120b2104210321042b621b0b260b430b130b410))).map Grid.toRows)
private def box27034_9_gram471_run0 : Option (Grid 12) := box27034_9_gram471_run0Rows.map Grid.ofRows
private theorem box27034_9_gram471_run0_eq : (box27034_9_gram470_left.bind (run row27034Orientation.signs 13 0x423121b03240b120b2104210321042b621b0b260b430b130b410)) = box27034_9_gram471_run0 := by decide +kernel

private theorem box27034_9_gram471_run : box27034_9_gram470_left.bind (run row27034Orientation.signs 13 0x423121b03240b120b2104210321042b621b0b260b430b130b410) = box27034_9_gram471_run0 :=
  box27034_9_gram471_run0_eq

def box27034_9_gram471 : Tree 12 := .close 13 0x423121b03240b120b2104210321042b621b0b260b430b130b410
private theorem box27034_9_gram471_checked : box27034_9_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram470_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram471_run (by decide +kernel)

private def box27034_9_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram470_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram472_run0 : Option (Grid 12) := box27034_9_gram472_run0Rows.map Grid.ofRows
private theorem box27034_9_gram472_run0_eq : (box27034_9_gram470_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram472_run0 := by decide +kernel

private theorem box27034_9_gram472_run : box27034_9_gram470_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram472_run0 :=
  box27034_9_gram472_run0_eq

def box27034_9_gram472 : Tree 12 := .close 1 0xb130
private theorem box27034_9_gram472_checked : box27034_9_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram470_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram472_run (by decide +kernel)

def box27034_9_gram470 : Tree 12 := .split 0 0x0 0 11 (183984910215080) box27034_9_gram471 box27034_9_gram472
private theorem box27034_9_gram470_checked : box27034_9_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram466_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram470_run box27034_9_gram470_left_eq box27034_9_gram470_right_eq box27034_9_gram471_checked box27034_9_gram472_checked

def box27034_9_gram466 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-161441033371360) box27034_9_gram467 box27034_9_gram470
private theorem box27034_9_gram466_checked : box27034_9_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram465_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram466_run box27034_9_gram466_left_eq box27034_9_gram466_right_eq box27034_9_gram467_checked box27034_9_gram470_checked

private def box27034_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram465_right.bind (run row27034Orientation.signs 3 0x10b8b062b260))).map Grid.toRows)
private def box27034_9_gram473_run0 : Option (Grid 12) := box27034_9_gram473_run0Rows.map Grid.ofRows
private theorem box27034_9_gram473_run0_eq : (box27034_9_gram465_right.bind (run row27034Orientation.signs 3 0x10b8b062b260)) = box27034_9_gram473_run0 := by decide +kernel

private theorem box27034_9_gram473_run : box27034_9_gram465_right.bind (run row27034Orientation.signs 3 0x10b8b062b260) = box27034_9_gram473_run0 :=
  box27034_9_gram473_run0_eq

def box27034_9_gram473 : Tree 12 := .close 3 0x10b8b062b260
private theorem box27034_9_gram473_checked : box27034_9_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram465_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram473_run (by decide +kernel)

def box27034_9_gram465 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (161441033371359) box27034_9_gram466 box27034_9_gram473
private theorem box27034_9_gram465_checked : box27034_9_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram435_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram465_run box27034_9_gram465_left_eq box27034_9_gram465_right_eq box27034_9_gram466_checked box27034_9_gram473_checked

def box27034_9_gram435 : Tree 12 := .split 1 0x6394 0 11 (160487578222319) box27034_9_gram436 box27034_9_gram465
private theorem box27034_9_gram435_checked : box27034_9_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram434_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram435_run box27034_9_gram435_left_eq box27034_9_gram435_right_eq box27034_9_gram436_checked box27034_9_gram465_checked

private theorem box27034_9_gram474_run : box27034_9_gram434_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram434_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram434_right

private def box27034_9_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram434_right 0 0 0 11 (160487578222319) false).map Grid.toRows)
private def box27034_9_gram474_left : Option (Grid 12) := box27034_9_gram474_leftRows.map Grid.ofRows
private theorem box27034_9_gram474_left_eq : splitChild? row27034Orientation.signs box27034_9_gram434_right 0 0 0 11 (160487578222319) false = box27034_9_gram474_left := by decide +kernel

private def box27034_9_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram434_right 0 0 0 11 (160487578222319) true).map Grid.toRows)
private def box27034_9_gram474_right : Option (Grid 12) := box27034_9_gram474_rightRows.map Grid.ofRows
private theorem box27034_9_gram474_right_eq : splitChild? row27034Orientation.signs box27034_9_gram434_right 0 0 0 11 (160487578222319) true = box27034_9_gram474_right := by decide +kernel

private def box27034_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram474_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_9_gram475_run0 : Option (Grid 12) := box27034_9_gram475_run0Rows.map Grid.ofRows
private theorem box27034_9_gram475_run0_eq : (box27034_9_gram474_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_9_gram475_run0 := by decide +kernel

private theorem box27034_9_gram475_run : box27034_9_gram474_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_9_gram475_run0 :=
  box27034_9_gram475_run0_eq

private def box27034_9_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram475_run0 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram475_left : Option (Grid 12) := box27034_9_gram475_leftRows.map Grid.ofRows
private theorem box27034_9_gram475_left_eq : splitChild? row27034Orientation.signs box27034_9_gram475_run0 0 0 0 6 (161441033371359) false = box27034_9_gram475_left := by decide +kernel

private def box27034_9_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram475_run0 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram475_right : Option (Grid 12) := box27034_9_gram475_rightRows.map Grid.ofRows
private theorem box27034_9_gram475_right_eq : splitChild? row27034Orientation.signs box27034_9_gram475_run0 0 0 0 6 (161441033371359) true = box27034_9_gram475_right := by decide +kernel

private def box27034_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram475_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram476_run0 : Option (Grid 12) := box27034_9_gram476_run0Rows.map Grid.ofRows
private theorem box27034_9_gram476_run0_eq : (box27034_9_gram475_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram476_run0 := by decide +kernel

private theorem box27034_9_gram476_run : box27034_9_gram475_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram476_run0 :=
  box27034_9_gram476_run0_eq

private def box27034_9_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram476_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram476_left : Option (Grid 12) := box27034_9_gram476_leftRows.map Grid.ofRows
private theorem box27034_9_gram476_left_eq : splitChild? row27034Orientation.signs box27034_9_gram476_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram476_left := by decide +kernel

private def box27034_9_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram476_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram476_right : Option (Grid 12) := box27034_9_gram476_rightRows.map Grid.ofRows
private theorem box27034_9_gram476_right_eq : splitChild? row27034Orientation.signs box27034_9_gram476_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram476_right := by decide +kernel

private theorem box27034_9_gram477_run : box27034_9_gram476_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram476_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram476_left

private def box27034_9_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram476_left 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram477_left : Option (Grid 12) := box27034_9_gram477_leftRows.map Grid.ofRows
private theorem box27034_9_gram477_left_eq : splitChild? row27034Orientation.signs box27034_9_gram476_left 0 0 0 11 (136990246229558) false = box27034_9_gram477_left := by decide +kernel

private def box27034_9_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram476_left 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram477_right : Option (Grid 12) := box27034_9_gram477_rightRows.map Grid.ofRows
private theorem box27034_9_gram477_right_eq : splitChild? row27034Orientation.signs box27034_9_gram476_left 0 0 0 11 (136990246229558) true = box27034_9_gram477_right := by decide +kernel

private def box27034_9_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram477_left.bind (run row27034Orientation.signs 20 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b410b310))).map Grid.toRows)
private def box27034_9_gram478_run0 : Option (Grid 12) := box27034_9_gram478_run0Rows.map Grid.ofRows
private theorem box27034_9_gram478_run0_eq : (box27034_9_gram477_left.bind (run row27034Orientation.signs 20 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b410b310)) = box27034_9_gram478_run0 := by decide +kernel

private theorem box27034_9_gram478_run : box27034_9_gram477_left.bind (run row27034Orientation.signs 20 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b410b310) = box27034_9_gram478_run0 :=
  box27034_9_gram478_run0_eq

def box27034_9_gram478 : Tree 12 := .close 20 0x603232616341324161b021b0b1406320b120b2104210321042b663b4b14321b0b460b260b410b310
private theorem box27034_9_gram478_checked : box27034_9_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram477_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram478_run (by decide +kernel)

private def box27034_9_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram477_right.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260))).map Grid.toRows)
private def box27034_9_gram479_run0 : Option (Grid 12) := box27034_9_gram479_run0Rows.map Grid.ofRows
private theorem box27034_9_gram479_run0_eq : (box27034_9_gram477_right.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260)) = box27034_9_gram479_run0 := by decide +kernel

private theorem box27034_9_gram479_run : box27034_9_gram477_right.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260) = box27034_9_gram479_run0 :=
  box27034_9_gram479_run0_eq

def box27034_9_gram479 : Tree 12 := .close 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260
private theorem box27034_9_gram479_checked : box27034_9_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram477_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram479_run (by decide +kernel)

def box27034_9_gram477 : Tree 12 := .split 0 0x0 0 11 (136990246229558) box27034_9_gram478 box27034_9_gram479
private theorem box27034_9_gram477_checked : box27034_9_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram476_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram477_run box27034_9_gram477_left_eq box27034_9_gram477_right_eq box27034_9_gram478_checked box27034_9_gram479_checked

private def box27034_9_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram476_right.bind (run row27034Orientation.signs 11 0x2041423121b042606420b210421042b621b0b140b460))).map Grid.toRows)
private def box27034_9_gram480_run0 : Option (Grid 12) := box27034_9_gram480_run0Rows.map Grid.ofRows
private theorem box27034_9_gram480_run0_eq : (box27034_9_gram476_right.bind (run row27034Orientation.signs 11 0x2041423121b042606420b210421042b621b0b140b460)) = box27034_9_gram480_run0 := by decide +kernel

private theorem box27034_9_gram480_run : box27034_9_gram476_right.bind (run row27034Orientation.signs 11 0x2041423121b042606420b210421042b621b0b140b460) = box27034_9_gram480_run0 :=
  box27034_9_gram480_run0_eq

def box27034_9_gram480 : Tree 12 := .close 11 0x2041423121b042606420b210421042b621b0b140b460
private theorem box27034_9_gram480_checked : box27034_9_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram476_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram480_run (by decide +kernel)

def box27034_9_gram476 : Tree 12 := .split 1 0xb260 4 6 (-69358615698396) box27034_9_gram477 box27034_9_gram480
private theorem box27034_9_gram476_checked : box27034_9_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram475_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram476_run box27034_9_gram476_left_eq box27034_9_gram476_right_eq box27034_9_gram477_checked box27034_9_gram480_checked

private def box27034_9_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram475_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120))).map Grid.toRows)
private def box27034_9_gram481_run0 : Option (Grid 12) := box27034_9_gram481_run0Rows.map Grid.ofRows
private theorem box27034_9_gram481_run0_eq : (box27034_9_gram475_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120)) = box27034_9_gram481_run0 := by decide +kernel

private theorem box27034_9_gram481_run : box27034_9_gram475_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120) = box27034_9_gram481_run0 :=
  box27034_9_gram481_run0_eq

private def box27034_9_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram481_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram481_left : Option (Grid 12) := box27034_9_gram481_leftRows.map Grid.ofRows
private theorem box27034_9_gram481_left_eq : splitChild? row27034Orientation.signs box27034_9_gram481_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram481_left := by decide +kernel

private def box27034_9_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram481_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram481_right : Option (Grid 12) := box27034_9_gram481_rightRows.map Grid.ofRows
private theorem box27034_9_gram481_right_eq : splitChild? row27034Orientation.signs box27034_9_gram481_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram481_right := by decide +kernel

private theorem box27034_9_gram482_run : box27034_9_gram481_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram481_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram481_left

private def box27034_9_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram481_left 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram482_left : Option (Grid 12) := box27034_9_gram482_leftRows.map Grid.ofRows
private theorem box27034_9_gram482_left_eq : splitChild? row27034Orientation.signs box27034_9_gram481_left 0 0 0 11 (136990246229558) false = box27034_9_gram482_left := by decide +kernel

private def box27034_9_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram481_left 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram482_right : Option (Grid 12) := box27034_9_gram482_rightRows.map Grid.ofRows
private theorem box27034_9_gram482_right_eq : splitChild? row27034Orientation.signs box27034_9_gram481_left 0 0 0 11 (136990246229558) true = box27034_9_gram482_right := by decide +kernel

private def box27034_9_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram482_left.bind (run row27034Orientation.signs 2 0x61b0b130))).map Grid.toRows)
private def box27034_9_gram483_run0 : Option (Grid 12) := box27034_9_gram483_run0Rows.map Grid.ofRows
private theorem box27034_9_gram483_run0_eq : (box27034_9_gram482_left.bind (run row27034Orientation.signs 2 0x61b0b130)) = box27034_9_gram483_run0 := by decide +kernel

private theorem box27034_9_gram483_run : box27034_9_gram482_left.bind (run row27034Orientation.signs 2 0x61b0b130) = box27034_9_gram483_run0 :=
  box27034_9_gram483_run0_eq

private def box27034_9_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram483_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram483_left : Option (Grid 12) := box27034_9_gram483_leftRows.map Grid.ofRows
private theorem box27034_9_gram483_left_eq : splitChild? row27034Orientation.signs box27034_9_gram483_run0 0 0 0 6 (184461637789600) false = box27034_9_gram483_left := by decide +kernel

private def box27034_9_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram483_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram483_right : Option (Grid 12) := box27034_9_gram483_rightRows.map Grid.ofRows
private theorem box27034_9_gram483_right_eq : splitChild? row27034Orientation.signs box27034_9_gram483_run0 0 0 0 6 (184461637789600) true = box27034_9_gram483_right := by decide +kernel

private def box27034_9_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram483_left.bind (run row27034Orientation.signs 20 0x926492b3b963b94264b042b032b0b460b260b430b3109364b064b463b32121b0b160634061406310))).map Grid.toRows)
private def box27034_9_gram484_run0 : Option (Grid 12) := box27034_9_gram484_run0Rows.map Grid.ofRows
private theorem box27034_9_gram484_run0_eq : (box27034_9_gram483_left.bind (run row27034Orientation.signs 20 0x926492b3b963b94264b042b032b0b460b260b430b3109364b064b463b32121b0b160634061406310)) = box27034_9_gram484_run0 := by decide +kernel

private theorem box27034_9_gram484_run : box27034_9_gram483_left.bind (run row27034Orientation.signs 20 0x926492b3b963b94264b042b032b0b460b260b430b3109364b064b463b32121b0b160634061406310) = box27034_9_gram484_run0 :=
  box27034_9_gram484_run0_eq

def box27034_9_gram484 : Tree 12 := .close 20 0x926492b3b963b94264b042b032b0b460b260b430b3109364b064b463b32121b0b160634061406310
private theorem box27034_9_gram484_checked : box27034_9_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram483_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram484_run (by decide +kernel)

private def box27034_9_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram483_right.bind (run row27034Orientation.signs 17 0x6240429692b34231b3103210b964936421b0b120b4106310b260b160634061406120))).map Grid.toRows)
private def box27034_9_gram485_run0 : Option (Grid 12) := box27034_9_gram485_run0Rows.map Grid.ofRows
private theorem box27034_9_gram485_run0_eq : (box27034_9_gram483_right.bind (run row27034Orientation.signs 17 0x6240429692b34231b3103210b964936421b0b120b4106310b260b160634061406120)) = box27034_9_gram485_run0 := by decide +kernel

private theorem box27034_9_gram485_run : box27034_9_gram483_right.bind (run row27034Orientation.signs 17 0x6240429692b34231b3103210b964936421b0b120b4106310b260b160634061406120) = box27034_9_gram485_run0 :=
  box27034_9_gram485_run0_eq

def box27034_9_gram485 : Tree 12 := .close 17 0x6240429692b34231b3103210b964936421b0b120b4106310b260b160634061406120
private theorem box27034_9_gram485_checked : box27034_9_gram485.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram483_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram485_run (by decide +kernel)

def box27034_9_gram483 : Tree 12 := .split 2 0x61b0b130 0 6 (184461637789600) box27034_9_gram484 box27034_9_gram485
private theorem box27034_9_gram483_checked : box27034_9_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram482_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram483_run box27034_9_gram483_left_eq box27034_9_gram483_right_eq box27034_9_gram484_checked box27034_9_gram485_checked

private def box27034_9_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram482_right.bind (run row27034Orientation.signs 18 0x3240321042b6324121406420b41042b64231b120b410b210321021b0b260b430b130b120))).map Grid.toRows)
private def box27034_9_gram486_run0 : Option (Grid 12) := box27034_9_gram486_run0Rows.map Grid.ofRows
private theorem box27034_9_gram486_run0_eq : (box27034_9_gram482_right.bind (run row27034Orientation.signs 18 0x3240321042b6324121406420b41042b64231b120b410b210321021b0b260b430b130b120)) = box27034_9_gram486_run0 := by decide +kernel

private theorem box27034_9_gram486_run : box27034_9_gram482_right.bind (run row27034Orientation.signs 18 0x3240321042b6324121406420b41042b64231b120b410b210321021b0b260b430b130b120) = box27034_9_gram486_run0 :=
  box27034_9_gram486_run0_eq

def box27034_9_gram486 : Tree 12 := .close 18 0x3240321042b6324121406420b41042b64231b120b410b210321021b0b260b430b130b120
private theorem box27034_9_gram486_checked : box27034_9_gram486.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram482_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram486_run (by decide +kernel)

def box27034_9_gram482 : Tree 12 := .split 0 0x0 0 11 (136990246229558) box27034_9_gram483 box27034_9_gram486
private theorem box27034_9_gram482_checked : box27034_9_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram481_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram482_run box27034_9_gram482_left_eq box27034_9_gram482_right_eq box27034_9_gram483_checked box27034_9_gram486_checked

private def box27034_9_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram481_right.bind (run row27034Orientation.signs 7 0x60424231421042b621b0b140b460))).map Grid.toRows)
private def box27034_9_gram487_run0 : Option (Grid 12) := box27034_9_gram487_run0Rows.map Grid.ofRows
private theorem box27034_9_gram487_run0_eq : (box27034_9_gram481_right.bind (run row27034Orientation.signs 7 0x60424231421042b621b0b140b460)) = box27034_9_gram487_run0 := by decide +kernel

private theorem box27034_9_gram487_run : box27034_9_gram481_right.bind (run row27034Orientation.signs 7 0x60424231421042b621b0b140b460) = box27034_9_gram487_run0 :=
  box27034_9_gram487_run0_eq

def box27034_9_gram487 : Tree 12 := .close 7 0x60424231421042b621b0b140b460
private theorem box27034_9_gram487_checked : box27034_9_gram487.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram481_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram487_run (by decide +kernel)

def box27034_9_gram481 : Tree 12 := .split 5 0x421021b0b120b2606120 4 6 (-69358615698396) box27034_9_gram482 box27034_9_gram487
private theorem box27034_9_gram481_checked : box27034_9_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram475_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram481_run box27034_9_gram481_left_eq box27034_9_gram481_right_eq box27034_9_gram482_checked box27034_9_gram487_checked

def box27034_9_gram475 : Tree 12 := .split 1 0xb430 0 6 (161441033371359) box27034_9_gram476 box27034_9_gram481
private theorem box27034_9_gram475_checked : box27034_9_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram474_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram475_run box27034_9_gram475_left_eq box27034_9_gram475_right_eq box27034_9_gram476_checked box27034_9_gram481_checked

private def box27034_9_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram474_right.bind (run row27034Orientation.signs 6 0xb210b143b31050b3b430b120))).map Grid.toRows)
private def box27034_9_gram488_run0 : Option (Grid 12) := box27034_9_gram488_run0Rows.map Grid.ofRows
private theorem box27034_9_gram488_run0_eq : (box27034_9_gram474_right.bind (run row27034Orientation.signs 6 0xb210b143b31050b3b430b120)) = box27034_9_gram488_run0 := by decide +kernel

private theorem box27034_9_gram488_run : box27034_9_gram474_right.bind (run row27034Orientation.signs 6 0xb210b143b31050b3b430b120) = box27034_9_gram488_run0 :=
  box27034_9_gram488_run0_eq

private def box27034_9_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram488_run0 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram488_left : Option (Grid 12) := box27034_9_gram488_leftRows.map Grid.ofRows
private theorem box27034_9_gram488_left_eq : splitChild? row27034Orientation.signs box27034_9_gram488_run0 0 0 0 6 (161441033371359) false = box27034_9_gram488_left := by decide +kernel

private def box27034_9_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram488_run0 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram488_right : Option (Grid 12) := box27034_9_gram488_rightRows.map Grid.ofRows
private theorem box27034_9_gram488_right_eq : splitChild? row27034Orientation.signs box27034_9_gram488_run0 0 0 0 6 (161441033371359) true = box27034_9_gram488_right := by decide +kernel

private def box27034_9_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram488_left.bind (run row27034Orientation.signs 13 0x63b861b0864084305410b21054b380b3b143b310b12065b0b260))).map Grid.toRows)
private def box27034_9_gram489_run0 : Option (Grid 12) := box27034_9_gram489_run0Rows.map Grid.ofRows
private theorem box27034_9_gram489_run0_eq : (box27034_9_gram488_left.bind (run row27034Orientation.signs 13 0x63b861b0864084305410b21054b380b3b143b310b12065b0b260)) = box27034_9_gram489_run0 := by decide +kernel

private theorem box27034_9_gram489_run : box27034_9_gram488_left.bind (run row27034Orientation.signs 13 0x63b861b0864084305410b21054b380b3b143b310b12065b0b260) = box27034_9_gram489_run0 :=
  box27034_9_gram489_run0_eq

private def box27034_9_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram489_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram489_left : Option (Grid 12) := box27034_9_gram489_leftRows.map Grid.ofRows
private theorem box27034_9_gram489_left_eq : splitChild? row27034Orientation.signs box27034_9_gram489_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram489_left := by decide +kernel

private def box27034_9_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram489_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram489_right : Option (Grid 12) := box27034_9_gram489_rightRows.map Grid.ofRows
private theorem box27034_9_gram489_right_eq : splitChild? row27034Orientation.signs box27034_9_gram489_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram489_right := by decide +kernel

private def box27034_9_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram489_left.bind (run row27034Orientation.signs 13 0x32414231426032402140421042b6b463218063b882b686406340))).map Grid.toRows)
private def box27034_9_gram490_run0 : Option (Grid 12) := box27034_9_gram490_run0Rows.map Grid.ofRows
private theorem box27034_9_gram490_run0_eq : (box27034_9_gram489_left.bind (run row27034Orientation.signs 13 0x32414231426032402140421042b6b463218063b882b686406340)) = box27034_9_gram490_run0 := by decide +kernel

private theorem box27034_9_gram490_run : box27034_9_gram489_left.bind (run row27034Orientation.signs 13 0x32414231426032402140421042b6b463218063b882b686406340) = box27034_9_gram490_run0 :=
  box27034_9_gram490_run0_eq

def box27034_9_gram490 : Tree 12 := .close 13 0x32414231426032402140421042b6b463218063b882b686406340
private theorem box27034_9_gram490_checked : box27034_9_gram490.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram489_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram490_run (by decide +kernel)

private def box27034_9_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram489_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540))).map Grid.toRows)
private def box27034_9_gram491_run0 : Option (Grid 12) := box27034_9_gram491_run0Rows.map Grid.ofRows
private theorem box27034_9_gram491_run0_eq : (box27034_9_gram489_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540)) = box27034_9_gram491_run0 := by decide +kernel

private theorem box27034_9_gram491_run : box27034_9_gram489_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540) = box27034_9_gram491_run0 :=
  box27034_9_gram491_run0_eq

def box27034_9_gram491 : Tree 12 := .close 7 0x321032b621b663b561b563b46540
private theorem box27034_9_gram491_checked : box27034_9_gram491.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram489_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram491_run (by decide +kernel)

def box27034_9_gram489 : Tree 12 := .split 13 0x63b861b0864084305410b21054b380b3b143b310b12065b0b260 4 6 (-69358615698396) box27034_9_gram490 box27034_9_gram491
private theorem box27034_9_gram489_checked : box27034_9_gram489.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram488_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram489_run box27034_9_gram489_left_eq box27034_9_gram489_right_eq box27034_9_gram490_checked box27034_9_gram491_checked

private def box27034_9_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram488_right.bind (run row27034Orientation.signs 3 0x10b8b062b260))).map Grid.toRows)
private def box27034_9_gram492_run0 : Option (Grid 12) := box27034_9_gram492_run0Rows.map Grid.ofRows
private theorem box27034_9_gram492_run0_eq : (box27034_9_gram488_right.bind (run row27034Orientation.signs 3 0x10b8b062b260)) = box27034_9_gram492_run0 := by decide +kernel

private theorem box27034_9_gram492_run : box27034_9_gram488_right.bind (run row27034Orientation.signs 3 0x10b8b062b260) = box27034_9_gram492_run0 :=
  box27034_9_gram492_run0_eq

def box27034_9_gram492 : Tree 12 := .close 3 0x10b8b062b260
private theorem box27034_9_gram492_checked : box27034_9_gram492.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram488_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram492_run (by decide +kernel)

def box27034_9_gram488 : Tree 12 := .split 6 0xb210b143b31050b3b430b120 0 6 (161441033371359) box27034_9_gram489 box27034_9_gram492
private theorem box27034_9_gram488_checked : box27034_9_gram488.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram474_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram488_run box27034_9_gram488_left_eq box27034_9_gram488_right_eq box27034_9_gram489_checked box27034_9_gram492_checked

def box27034_9_gram474 : Tree 12 := .split 0 0x0 0 11 (160487578222319) box27034_9_gram475 box27034_9_gram488
private theorem box27034_9_gram474_checked : box27034_9_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram434_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram474_run box27034_9_gram474_left_eq box27034_9_gram474_right_eq box27034_9_gram475_checked box27034_9_gram488_checked

def box27034_9_gram434 : Tree 12 := .split 1 0x6120 4 6 (-115399824534878) box27034_9_gram435 box27034_9_gram474
theorem box27034_9_gram434_checked : box27034_9_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram362_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram434_run box27034_9_gram434_left_eq box27034_9_gram434_right_eq box27034_9_gram435_checked box27034_9_gram474_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
