module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram433_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram434_run0 : Option (Grid 12) := box30328_31_gram434_run0Rows.map Grid.ofRows
private theorem box30328_31_gram434_run0_eq : (box30328_31_gram433_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_31_gram434_run0 := by decide +kernel

private theorem box30328_31_gram434_run : box30328_31_gram433_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_31_gram434_run0 :=
  box30328_31_gram434_run0_eq

private def box30328_31_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram434_run0 0 0 0 5 (153676122173985) false).map Grid.toRows)
private def box30328_31_gram434_left : Option (Grid 12) := box30328_31_gram434_leftRows.map Grid.ofRows
private theorem box30328_31_gram434_left_eq : splitChild? row30328Orientation.signs box30328_31_gram434_run0 0 0 0 5 (153676122173985) false = box30328_31_gram434_left := by decide +kernel

private def box30328_31_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram434_run0 0 0 0 5 (153676122173985) true).map Grid.toRows)
private def box30328_31_gram434_right : Option (Grid 12) := box30328_31_gram434_rightRows.map Grid.ofRows
private theorem box30328_31_gram434_right_eq : splitChild? row30328Orientation.signs box30328_31_gram434_run0 0 0 0 5 (153676122173985) true = box30328_31_gram434_right := by decide +kernel

private def box30328_31_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram434_left.bind (run row30328Orientation.signs 9 0x637272b532a0a3704210a0b5b052a0512150))).map Grid.toRows)
private def box30328_31_gram435_run0 : Option (Grid 12) := box30328_31_gram435_run0Rows.map Grid.ofRows
private theorem box30328_31_gram435_run0_eq : (box30328_31_gram434_left.bind (run row30328Orientation.signs 9 0x637272b532a0a3704210a0b5b052a0512150)) = box30328_31_gram435_run0 := by decide +kernel

private theorem box30328_31_gram435_run : box30328_31_gram434_left.bind (run row30328Orientation.signs 9 0x637272b532a0a3704210a0b5b052a0512150) = box30328_31_gram435_run0 :=
  box30328_31_gram435_run0_eq

private def box30328_31_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram435_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram435_left : Option (Grid 12) := box30328_31_gram435_leftRows.map Grid.ofRows
private theorem box30328_31_gram435_left_eq : splitChild? row30328Orientation.signs box30328_31_gram435_run0 0 0 0 7 (86448839603442) false = box30328_31_gram435_left := by decide +kernel

private def box30328_31_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram435_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram435_right : Option (Grid 12) := box30328_31_gram435_rightRows.map Grid.ofRows
private theorem box30328_31_gram435_right_eq : splitChild? row30328Orientation.signs box30328_31_gram435_run0 0 0 0 7 (86448839603442) true = box30328_31_gram435_right := by decide +kernel

private def box30328_31_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram435_left.bind (run row30328Orientation.signs 2 0xb3a0a370))).map Grid.toRows)
private def box30328_31_gram436_run0 : Option (Grid 12) := box30328_31_gram436_run0Rows.map Grid.ofRows
private theorem box30328_31_gram436_run0_eq : (box30328_31_gram435_left.bind (run row30328Orientation.signs 2 0xb3a0a370)) = box30328_31_gram436_run0 := by decide +kernel

private theorem box30328_31_gram436_run : box30328_31_gram435_left.bind (run row30328Orientation.signs 2 0xb3a0a370) = box30328_31_gram436_run0 :=
  box30328_31_gram436_run0_eq

private def box30328_31_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram436_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram436_left : Option (Grid 12) := box30328_31_gram436_leftRows.map Grid.ofRows
private theorem box30328_31_gram436_left_eq : splitChild? row30328Orientation.signs box30328_31_gram436_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram436_left := by decide +kernel

private def box30328_31_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram436_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram436_right : Option (Grid 12) := box30328_31_gram436_rightRows.map Grid.ofRows
private theorem box30328_31_gram436_right_eq : splitChild? row30328Orientation.signs box30328_31_gram436_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram436_right := by decide +kernel

private def box30328_31_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram436_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram437_run0 : Option (Grid 12) := box30328_31_gram437_run0Rows.map Grid.ofRows
private theorem box30328_31_gram437_run0_eq : (box30328_31_gram436_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram437_run0 := by decide +kernel

private theorem box30328_31_gram437_run : box30328_31_gram436_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram437_run0 :=
  box30328_31_gram437_run0_eq

def box30328_31_gram437 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram437_checked : box30328_31_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram436_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram437_run (by decide +kernel)

private def box30328_31_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram436_right.bind (run row30328Orientation.signs 32 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b6807387538653825365325310321063b882b6865363a2a6b065b086a06370317043b853b731b7a853a672607274b171b0b2a072a0b370a370a8b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_31_gram438_run0 : Option (Grid 12) := box30328_31_gram438_run0Rows.map Grid.ofRows
private theorem box30328_31_gram438_run0_eq : (box30328_31_gram436_right.bind (run row30328Orientation.signs 32 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b6807387538653825365325310321063b882b6865363a2a6b065b086a06370317043b853b731b7a853a672607274b171b0b2a072a0b370a370a8b772b5a0b571a5b0a5ba75807387535370)) = box30328_31_gram438_run0 := by decide +kernel

private def box30328_31_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram438_run0.bind (run row30328Orientation.signs 32 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b680738753865382536532))).map Grid.toRows)
private def box30328_31_gram438_run32 : Option (Grid 12) := box30328_31_gram438_run32Rows.map Grid.ofRows
private theorem box30328_31_gram438_run32_eq : (box30328_31_gram438_run0.bind (run row30328Orientation.signs 32 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b680738753865382536532)) = box30328_31_gram438_run32 := by decide +kernel

private def box30328_31_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram438_run32.bind (run row30328Orientation.signs 7 0x617474a2a472746164a942b6b471))).map Grid.toRows)
private def box30328_31_gram438_run64 : Option (Grid 12) := box30328_31_gram438_run64Rows.map Grid.ofRows
private theorem box30328_31_gram438_run64_eq : (box30328_31_gram438_run32.bind (run row30328Orientation.signs 7 0x617474a2a472746164a942b6b471)) = box30328_31_gram438_run64 := by decide +kernel

private theorem box30328_31_gram438_run : box30328_31_gram436_right.bind (run row30328Orientation.signs 71 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b6807387538653825365325310321063b882b6865363a2a6b065b086a06370317043b853b731b7a853a672607274b171b0b2a072a0b370a370a8b772b5a0b571a5b0a5ba75807387535370) = box30328_31_gram438_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b6807387538653825365325310321063b882b6865363a2a6b065b086a06370317043b853b731b7a853a672607274b171b0b2a072a0b370a370a8b772b5a0b571a5b0a5ba75807387535370 box30328_31_gram438_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b680738753865382536532 box30328_31_gram438_run32_eq (box30328_31_gram438_run64_eq))

def box30328_31_gram438 : Tree 12 := .close 71 0x617474a2a472746164a942b6b47164714271a4807480a870a850873064a974838073a253a3726172805287b072a0a480a870a850873082b68653a2538052653263b882b6807387538653825365325310321063b882b6865363a2a6b065b086a06370317043b853b731b7a853a672607274b171b0b2a072a0b370a370a8b772b5a0b571a5b0a5ba75807387535370
private theorem box30328_31_gram438_checked : box30328_31_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram436_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram438_run (by decide +kernel)

def box30328_31_gram436 : Tree 12 := .split 2 0xb3a0a370 5 7 (-199853574764677) box30328_31_gram437 box30328_31_gram438
private theorem box30328_31_gram436_checked : box30328_31_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram435_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram436_run box30328_31_gram436_left_eq box30328_31_gram436_right_eq box30328_31_gram437_checked box30328_31_gram438_checked

private def box30328_31_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram435_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram439_run0 : Option (Grid 12) := box30328_31_gram439_run0Rows.map Grid.ofRows
private theorem box30328_31_gram439_run0_eq : (box30328_31_gram435_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram439_run0 := by decide +kernel

private theorem box30328_31_gram439_run : box30328_31_gram435_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram439_run0 :=
  box30328_31_gram439_run0_eq

def box30328_31_gram439 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram439_checked : box30328_31_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram435_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram439_run (by decide +kernel)

def box30328_31_gram435 : Tree 12 := .split 9 0x637272b532a0a3704210a0b5b052a0512150 0 7 (86448839603442) box30328_31_gram436 box30328_31_gram439
private theorem box30328_31_gram435_checked : box30328_31_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram435_run box30328_31_gram435_left_eq box30328_31_gram435_right_eq box30328_31_gram436_checked box30328_31_gram439_checked

private def box30328_31_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram434_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram440_run0 : Option (Grid 12) := box30328_31_gram440_run0Rows.map Grid.ofRows
private theorem box30328_31_gram440_run0_eq : (box30328_31_gram434_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram440_run0 := by decide +kernel

private theorem box30328_31_gram440_run : box30328_31_gram434_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram440_run0 :=
  box30328_31_gram440_run0_eq

def box30328_31_gram440 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram440_checked : box30328_31_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram440_run (by decide +kernel)

def box30328_31_gram434 : Tree 12 := .split 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (153676122173985) box30328_31_gram435 box30328_31_gram440
theorem box30328_31_gram434_checked : box30328_31_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram433_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram434_run box30328_31_gram434_left_eq box30328_31_gram434_right_eq box30328_31_gram435_checked box30328_31_gram440_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
