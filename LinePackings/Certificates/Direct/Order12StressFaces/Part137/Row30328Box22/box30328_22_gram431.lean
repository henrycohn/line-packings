module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram153_right.bind (run row30328Orientation.signs 2 0x65b765a7))).map Grid.toRows)
private def box30328_22_gram431_run0 : Option (Grid 12) := box30328_22_gram431_run0Rows.map Grid.ofRows
private theorem box30328_22_gram431_run0_eq : (box30328_22_gram153_right.bind (run row30328Orientation.signs 2 0x65b765a7)) = box30328_22_gram431_run0 := by decide +kernel

private theorem box30328_22_gram431_run : box30328_22_gram153_right.bind (run row30328Orientation.signs 2 0x65b765a7) = box30328_22_gram431_run0 :=
  box30328_22_gram431_run0_eq

private def box30328_22_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram431_run0 0 0 0 5 (162401289652454) false).map Grid.toRows)
private def box30328_22_gram431_left : Option (Grid 12) := box30328_22_gram431_leftRows.map Grid.ofRows
private theorem box30328_22_gram431_left_eq : splitChild? row30328Orientation.signs box30328_22_gram431_run0 0 0 0 5 (162401289652454) false = box30328_22_gram431_left := by decide +kernel

private def box30328_22_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram431_run0 0 0 0 5 (162401289652454) true).map Grid.toRows)
private def box30328_22_gram431_right : Option (Grid 12) := box30328_22_gram431_rightRows.map Grid.ofRows
private theorem box30328_22_gram431_right_eq : splitChild? row30328Orientation.signs box30328_22_gram431_run0 0 0 0 5 (162401289652454) true = box30328_22_gram431_right := by decide +kernel

private def box30328_22_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram431_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_22_gram432_run0 : Option (Grid 12) := box30328_22_gram432_run0Rows.map Grid.ofRows
private theorem box30328_22_gram432_run0_eq : (box30328_22_gram431_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_22_gram432_run0 := by decide +kernel

private theorem box30328_22_gram432_run : box30328_22_gram431_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_22_gram432_run0 :=
  box30328_22_gram432_run0_eq

private def box30328_22_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram432_run0 0 0 0 7 (71131076820883) false).map Grid.toRows)
private def box30328_22_gram432_left : Option (Grid 12) := box30328_22_gram432_leftRows.map Grid.ofRows
private theorem box30328_22_gram432_left_eq : splitChild? row30328Orientation.signs box30328_22_gram432_run0 0 0 0 7 (71131076820883) false = box30328_22_gram432_left := by decide +kernel

private def box30328_22_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram432_run0 0 0 0 7 (71131076820883) true).map Grid.toRows)
private def box30328_22_gram432_right : Option (Grid 12) := box30328_22_gram432_rightRows.map Grid.ofRows
private theorem box30328_22_gram432_right_eq : splitChild? row30328Orientation.signs box30328_22_gram432_run0 0 0 0 7 (71131076820883) true = box30328_22_gram432_right := by decide +kernel

private def box30328_22_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram432_left.bind (run row30328Orientation.signs 4 0x7065657075607650))).map Grid.toRows)
private def box30328_22_gram433_run0 : Option (Grid 12) := box30328_22_gram433_run0Rows.map Grid.ofRows
private theorem box30328_22_gram433_run0_eq : (box30328_22_gram432_left.bind (run row30328Orientation.signs 4 0x7065657075607650)) = box30328_22_gram433_run0 := by decide +kernel

private theorem box30328_22_gram433_run : box30328_22_gram432_left.bind (run row30328Orientation.signs 4 0x7065657075607650) = box30328_22_gram433_run0 :=
  box30328_22_gram433_run0_eq

def box30328_22_gram433 : Tree 12 := .close 4 0x7065657075607650
private theorem box30328_22_gram433_checked : box30328_22_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram432_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram433_run (by decide +kernel)

private theorem box30328_22_gram434_run : box30328_22_gram432_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram432_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram432_right

private def box30328_22_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram432_right 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram434_left : Option (Grid 12) := box30328_22_gram434_leftRows.map Grid.ofRows
private theorem box30328_22_gram434_left_eq : splitChild? row30328Orientation.signs box30328_22_gram432_right 0 0 5 7 (-86072190764855) false = box30328_22_gram434_left := by decide +kernel

private def box30328_22_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram432_right 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram434_right : Option (Grid 12) := box30328_22_gram434_rightRows.map Grid.ofRows
private theorem box30328_22_gram434_right_eq : splitChild? row30328Orientation.signs box30328_22_gram432_right 0 0 5 7 (-86072190764855) true = box30328_22_gram434_right := by decide +kernel

private def box30328_22_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram434_left.bind (run row30328Orientation.signs 10 0xa07272b5b2a672a66052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram435_run0 : Option (Grid 12) := box30328_22_gram435_run0Rows.map Grid.ofRows
private theorem box30328_22_gram435_run0_eq : (box30328_22_gram434_left.bind (run row30328Orientation.signs 10 0xa07272b5b2a672a66052a6b765b7b3a787b5ba75)) = box30328_22_gram435_run0 := by decide +kernel

private theorem box30328_22_gram435_run : box30328_22_gram434_left.bind (run row30328Orientation.signs 10 0xa07272b5b2a672a66052a6b765b7b3a787b5ba75) = box30328_22_gram435_run0 :=
  box30328_22_gram435_run0_eq

private def box30328_22_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram435_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram435_left : Option (Grid 12) := box30328_22_gram435_leftRows.map Grid.ofRows
private theorem box30328_22_gram435_left_eq : splitChild? row30328Orientation.signs box30328_22_gram435_run0 0 0 0 7 (93948630028776) false = box30328_22_gram435_left := by decide +kernel

private def box30328_22_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram435_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram435_right : Option (Grid 12) := box30328_22_gram435_rightRows.map Grid.ofRows
private theorem box30328_22_gram435_right_eq : splitChild? row30328Orientation.signs box30328_22_gram435_run0 0 0 0 7 (93948630028776) true = box30328_22_gram435_right := by decide +kernel

private def box30328_22_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram435_left.bind (run row30328Orientation.signs 11 0x60516570617075607650507671a56075a16561526570))).map Grid.toRows)
private def box30328_22_gram436_run0 : Option (Grid 12) := box30328_22_gram436_run0Rows.map Grid.ofRows
private theorem box30328_22_gram436_run0_eq : (box30328_22_gram435_left.bind (run row30328Orientation.signs 11 0x60516570617075607650507671a56075a16561526570)) = box30328_22_gram436_run0 := by decide +kernel

private theorem box30328_22_gram436_run : box30328_22_gram435_left.bind (run row30328Orientation.signs 11 0x60516570617075607650507671a56075a16561526570) = box30328_22_gram436_run0 :=
  box30328_22_gram436_run0_eq

def box30328_22_gram436 : Tree 12 := .close 11 0x60516570617075607650507671a56075a16561526570
private theorem box30328_22_gram436_checked : box30328_22_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram435_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram436_run (by decide +kernel)

private def box30328_22_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram435_right.bind (run row30328Orientation.signs 14 0xa0b7b052b2a6a6b0b052b2a6a6b0a0b7b052a07272a0b0a7a0738073))).map Grid.toRows)
private def box30328_22_gram437_run0 : Option (Grid 12) := box30328_22_gram437_run0Rows.map Grid.ofRows
private theorem box30328_22_gram437_run0_eq : (box30328_22_gram435_right.bind (run row30328Orientation.signs 14 0xa0b7b052b2a6a6b0b052b2a6a6b0a0b7b052a07272a0b0a7a0738073)) = box30328_22_gram437_run0 := by decide +kernel

private theorem box30328_22_gram437_run : box30328_22_gram435_right.bind (run row30328Orientation.signs 14 0xa0b7b052b2a6a6b0b052b2a6a6b0a0b7b052a07272a0b0a7a0738073) = box30328_22_gram437_run0 :=
  box30328_22_gram437_run0_eq

private def box30328_22_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram437_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram437_left : Option (Grid 12) := box30328_22_gram437_leftRows.map Grid.ofRows
private theorem box30328_22_gram437_left_eq : splitChild? row30328Orientation.signs box30328_22_gram437_run0 0 0 0 5 (139583736444561) false = box30328_22_gram437_left := by decide +kernel

private def box30328_22_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram437_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram437_right : Option (Grid 12) := box30328_22_gram437_rightRows.map Grid.ofRows
private theorem box30328_22_gram437_right_eq : splitChild? row30328Orientation.signs box30328_22_gram437_run0 0 0 0 5 (139583736444561) true = box30328_22_gram437_right := by decide +kernel

private def box30328_22_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram437_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_22_gram438_run0 : Option (Grid 12) := box30328_22_gram438_run0Rows.map Grid.ofRows
private theorem box30328_22_gram438_run0_eq : (box30328_22_gram437_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_22_gram438_run0 := by decide +kernel

private theorem box30328_22_gram438_run : box30328_22_gram437_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_22_gram438_run0 :=
  box30328_22_gram438_run0_eq

def box30328_22_gram438 : Tree 12 := .close 2 0x60756570
private theorem box30328_22_gram438_checked : box30328_22_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram437_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram438_run (by decide +kernel)

private def box30328_22_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram437_right.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a03270ba608230a120a0b782b6b2a672b5867587656572b052a051a6b072a032a0a370ba60a120a0b7b2a672b5b052a051a6b0a120a0b7b2a6b0526052a6b02150))).map Grid.toRows)
private def box30328_22_gram439_run0 : Option (Grid 12) := box30328_22_gram439_run0Rows.map Grid.ofRows
private theorem box30328_22_gram439_run0_eq : (box30328_22_gram437_right.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a03270ba608230a120a0b782b6b2a672b5867587656572b052a051a6b072a032a0a370ba60a120a0b7b2a672b5b052a051a6b0a120a0b7b2a6b0526052a6b02150)) = box30328_22_gram439_run0 := by decide +kernel

private def box30328_22_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram439_run0.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a0))).map Grid.toRows)
private def box30328_22_gram439_run32 : Option (Grid 12) := box30328_22_gram439_run32Rows.map Grid.ofRows
private theorem box30328_22_gram439_run32_eq : (box30328_22_gram439_run0.bind (run row30328Orientation.signs 32 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a0)) = box30328_22_gram439_run32 := by decide +kernel

private def box30328_22_gram439_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram439_run32.bind (run row30328Orientation.signs 27 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b7))).map Grid.toRows)
private def box30328_22_gram439_run64 : Option (Grid 12) := box30328_22_gram439_run64Rows.map Grid.ofRows
private theorem box30328_22_gram439_run64_eq : (box30328_22_gram439_run32.bind (run row30328Orientation.signs 27 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b7)) = box30328_22_gram439_run64 := by decide +kernel

private theorem box30328_22_gram439_run : box30328_22_gram437_right.bind (run row30328Orientation.signs 91 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a03270ba608230a120a0b782b6b2a672b5867587656572b052a051a6b072a032a0a370ba60a120a0b7b2a672b5b052a051a6b0a120a0b7b2a6b0526052a6b02150) = box30328_22_gram439_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a03270ba608230a120a0b782b6b2a672b5867587656572b052a051a6b072a032a0a370ba60a120a0b7b2a672b5b052a051a6b0a120a0b7b2a6b0526052a6b02150 box30328_22_gram439_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a0 box30328_22_gram439_run32_eq (box30328_22_gram439_run64_eq))

def box30328_22_gram439 : Tree 12 := .close 91 0x763063b8b3878675876560736572605272a0873063b86587b376728586758765807365728052a05182a072a08730a12063b8a8b7a0b782b6b2a6b3768675876580736572b0528052a051a6b082a072a06370ba6087308230a120a8b7a0b782b6b2a686758765807365726372b0528052a051a6b072a03270ba608230a120a0b782b6b2a672b5867587656572b052a051a6b072a032a0a370ba60a120a0b7b2a672b5b052a051a6b0a120a0b7b2a6b0526052a6b02150
private theorem box30328_22_gram439_checked : box30328_22_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram437_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram439_run (by decide +kernel)

def box30328_22_gram437 : Tree 12 := .split 14 0xa0b7b052b2a6a6b0b052b2a6a6b0a0b7b052a07272a0b0a7a0738073 0 5 (139583736444561) box30328_22_gram438 box30328_22_gram439
private theorem box30328_22_gram437_checked : box30328_22_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram435_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram437_run box30328_22_gram437_left_eq box30328_22_gram437_right_eq box30328_22_gram438_checked box30328_22_gram439_checked

def box30328_22_gram435 : Tree 12 := .split 10 0xa07272b5b2a672a66052a6b765b7b3a787b5ba75 0 7 (93948630028776) box30328_22_gram436 box30328_22_gram437
private theorem box30328_22_gram435_checked : box30328_22_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram435_run box30328_22_gram435_left_eq box30328_22_gram435_right_eq box30328_22_gram436_checked box30328_22_gram437_checked

private def box30328_22_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram434_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_22_gram440_run0 : Option (Grid 12) := box30328_22_gram440_run0Rows.map Grid.ofRows
private theorem box30328_22_gram440_run0_eq : (box30328_22_gram434_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_22_gram440_run0 := by decide +kernel

private theorem box30328_22_gram440_run : box30328_22_gram434_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_22_gram440_run0 :=
  box30328_22_gram440_run0_eq

def box30328_22_gram440 : Tree 12 := .close 2 0x60756570
private theorem box30328_22_gram440_checked : box30328_22_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram440_run (by decide +kernel)

def box30328_22_gram434 : Tree 12 := .split 0 0x0 5 7 (-86072190764855) box30328_22_gram435 box30328_22_gram440
private theorem box30328_22_gram434_checked : box30328_22_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram432_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram434_run box30328_22_gram434_left_eq box30328_22_gram434_right_eq box30328_22_gram435_checked box30328_22_gram440_checked

def box30328_22_gram432 : Tree 12 := .split 2 0x60522150 0 7 (71131076820883) box30328_22_gram433 box30328_22_gram434
private theorem box30328_22_gram432_checked : box30328_22_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram431_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram432_run box30328_22_gram432_left_eq box30328_22_gram432_right_eq box30328_22_gram433_checked box30328_22_gram434_checked

private def box30328_22_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram431_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_22_gram441_run0 : Option (Grid 12) := box30328_22_gram441_run0Rows.map Grid.ofRows
private theorem box30328_22_gram441_run0_eq : (box30328_22_gram431_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_22_gram441_run0 := by decide +kernel

private theorem box30328_22_gram441_run : box30328_22_gram431_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_22_gram441_run0 :=
  box30328_22_gram441_run0_eq

private def box30328_22_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram441_run0 0 0 0 7 (71131076820883) false).map Grid.toRows)
private def box30328_22_gram441_left : Option (Grid 12) := box30328_22_gram441_leftRows.map Grid.ofRows
private theorem box30328_22_gram441_left_eq : splitChild? row30328Orientation.signs box30328_22_gram441_run0 0 0 0 7 (71131076820883) false = box30328_22_gram441_left := by decide +kernel

private def box30328_22_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram441_run0 0 0 0 7 (71131076820883) true).map Grid.toRows)
private def box30328_22_gram441_right : Option (Grid 12) := box30328_22_gram441_rightRows.map Grid.ofRows
private theorem box30328_22_gram441_right_eq : splitChild? row30328Orientation.signs box30328_22_gram441_run0 0 0 0 7 (71131076820883) true = box30328_22_gram441_right := by decide +kernel

private theorem box30328_22_gram442_run : box30328_22_gram441_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram441_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram441_left

private def box30328_22_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram441_left 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram442_left : Option (Grid 12) := box30328_22_gram442_leftRows.map Grid.ofRows
private theorem box30328_22_gram442_left_eq : splitChild? row30328Orientation.signs box30328_22_gram441_left 0 0 5 7 (-86072190764855) false = box30328_22_gram442_left := by decide +kernel

private def box30328_22_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram441_left 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram442_right : Option (Grid 12) := box30328_22_gram442_rightRows.map Grid.ofRows
private theorem box30328_22_gram442_right_eq : splitChild? row30328Orientation.signs box30328_22_gram441_left 0 0 5 7 (-86072190764855) true = box30328_22_gram442_right := by decide +kernel

private def box30328_22_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram442_left.bind (run row30328Orientation.signs 7 0x72b5b2a672a66052a6b765b7ba75))).map Grid.toRows)
private def box30328_22_gram443_run0 : Option (Grid 12) := box30328_22_gram443_run0Rows.map Grid.ofRows
private theorem box30328_22_gram443_run0_eq : (box30328_22_gram442_left.bind (run row30328Orientation.signs 7 0x72b5b2a672a66052a6b765b7ba75)) = box30328_22_gram443_run0 := by decide +kernel

private theorem box30328_22_gram443_run : box30328_22_gram442_left.bind (run row30328Orientation.signs 7 0x72b5b2a672a66052a6b765b7ba75) = box30328_22_gram443_run0 :=
  box30328_22_gram443_run0_eq

private def box30328_22_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram443_run0 0 0 0 5 (185218842860347) false).map Grid.toRows)
private def box30328_22_gram443_left : Option (Grid 12) := box30328_22_gram443_leftRows.map Grid.ofRows
private theorem box30328_22_gram443_left_eq : splitChild? row30328Orientation.signs box30328_22_gram443_run0 0 0 0 5 (185218842860347) false = box30328_22_gram443_left := by decide +kernel

private def box30328_22_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram443_run0 0 0 0 5 (185218842860347) true).map Grid.toRows)
private def box30328_22_gram443_right : Option (Grid 12) := box30328_22_gram443_rightRows.map Grid.ofRows
private theorem box30328_22_gram443_right_eq : splitChild? row30328Orientation.signs box30328_22_gram443_run0 0 0 0 5 (185218842860347) true = box30328_22_gram443_right := by decide +kernel

private def box30328_22_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram443_left.bind (run row30328Orientation.signs 13 0x51707560765071506520712071a57265a1656152605265702150))).map Grid.toRows)
private def box30328_22_gram444_run0 : Option (Grid 12) := box30328_22_gram444_run0Rows.map Grid.ofRows
private theorem box30328_22_gram444_run0_eq : (box30328_22_gram443_left.bind (run row30328Orientation.signs 13 0x51707560765071506520712071a57265a1656152605265702150)) = box30328_22_gram444_run0 := by decide +kernel

private theorem box30328_22_gram444_run : box30328_22_gram443_left.bind (run row30328Orientation.signs 13 0x51707560765071506520712071a57265a1656152605265702150) = box30328_22_gram444_run0 :=
  box30328_22_gram444_run0_eq

def box30328_22_gram444 : Tree 12 := .close 13 0x51707560765071506520712071a57265a1656152605265702150
private theorem box30328_22_gram444_checked : box30328_22_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram443_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram444_run (by decide +kernel)

private def box30328_22_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram443_right.bind (run row30328Orientation.signs 3 0x71a5a1522150))).map Grid.toRows)
private def box30328_22_gram445_run0 : Option (Grid 12) := box30328_22_gram445_run0Rows.map Grid.ofRows
private theorem box30328_22_gram445_run0_eq : (box30328_22_gram443_right.bind (run row30328Orientation.signs 3 0x71a5a1522150)) = box30328_22_gram445_run0 := by decide +kernel

private theorem box30328_22_gram445_run : box30328_22_gram443_right.bind (run row30328Orientation.signs 3 0x71a5a1522150) = box30328_22_gram445_run0 :=
  box30328_22_gram445_run0_eq

private def box30328_22_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram445_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
private def box30328_22_gram445_left : Option (Grid 12) := box30328_22_gram445_leftRows.map Grid.ofRows
private theorem box30328_22_gram445_left_eq : splitChild? row30328Orientation.signs box30328_22_gram445_run0 0 0 0 7 (48313523612990) false = box30328_22_gram445_left := by decide +kernel

private def box30328_22_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram445_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
private def box30328_22_gram445_right : Option (Grid 12) := box30328_22_gram445_rightRows.map Grid.ofRows
private theorem box30328_22_gram445_right_eq : splitChild? row30328Orientation.signs box30328_22_gram445_run0 0 0 0 7 (48313523612990) true = box30328_22_gram445_right := by decide +kernel

private def box30328_22_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram445_left.bind (run row30328Orientation.signs 6 0x521050626570217072507120))).map Grid.toRows)
private def box30328_22_gram446_run0 : Option (Grid 12) := box30328_22_gram446_run0Rows.map Grid.ofRows
private theorem box30328_22_gram446_run0_eq : (box30328_22_gram445_left.bind (run row30328Orientation.signs 6 0x521050626570217072507120)) = box30328_22_gram446_run0 := by decide +kernel

private theorem box30328_22_gram446_run : box30328_22_gram445_left.bind (run row30328Orientation.signs 6 0x521050626570217072507120) = box30328_22_gram446_run0 :=
  box30328_22_gram446_run0_eq

def box30328_22_gram446 : Tree 12 := .close 6 0x521050626570217072507120
private theorem box30328_22_gram446_checked : box30328_22_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram445_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram446_run (by decide +kernel)

private theorem box30328_22_gram447_run : box30328_22_gram445_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram445_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram445_right

private def box30328_22_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram445_right 0 0 5 7 (-105273613687186) false).map Grid.toRows)
private def box30328_22_gram447_left : Option (Grid 12) := box30328_22_gram447_leftRows.map Grid.ofRows
private theorem box30328_22_gram447_left_eq : splitChild? row30328Orientation.signs box30328_22_gram445_right 0 0 5 7 (-105273613687186) false = box30328_22_gram447_left := by decide +kernel

private def box30328_22_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram445_right 0 0 5 7 (-105273613687186) true).map Grid.toRows)
private def box30328_22_gram447_right : Option (Grid 12) := box30328_22_gram447_rightRows.map Grid.ofRows
private theorem box30328_22_gram447_right_eq : splitChild? row30328Orientation.signs box30328_22_gram445_right 0 0 5 7 (-105273613687186) true = box30328_22_gram447_right := by decide +kernel

private def box30328_22_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram447_left.bind (run row30328Orientation.signs 32 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0b275a175b052b271b071a05171b072a0217072b5a072a152b052b071b251a0512170b1a571a5a15221707120a2b572b571a5b0a5a072a152b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_22_gram448_run0 : Option (Grid 12) := box30328_22_gram448_run0Rows.map Grid.ofRows
private theorem box30328_22_gram448_run0_eq : (box30328_22_gram447_left.bind (run row30328Orientation.signs 32 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0b275a175b052b271b071a05171b072a0217072b5a072a152b052b071b251a0512170b1a571a5a15221707120a2b572b571a5b0a5a072a152b2a6a6b5a2b5ba75)) = box30328_22_gram448_run0 := by decide +kernel

private def box30328_22_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram448_run0.bind (run row30328Orientation.signs 32 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0))).map Grid.toRows)
private def box30328_22_gram448_run32 : Option (Grid 12) := box30328_22_gram448_run32Rows.map Grid.ofRows
private theorem box30328_22_gram448_run32_eq : (box30328_22_gram448_run0.bind (run row30328Orientation.signs 32 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0)) = box30328_22_gram448_run32 := by decide +kernel

private def box30328_22_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram448_run32.bind (run row30328Orientation.signs 32 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a0))).map Grid.toRows)
private def box30328_22_gram448_run64 : Option (Grid 12) := box30328_22_gram448_run64Rows.map Grid.ofRows
private theorem box30328_22_gram448_run64_eq : (box30328_22_gram448_run32.bind (run row30328Orientation.signs 32 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a0)) = box30328_22_gram448_run64 := by decide +kernel

private def box30328_22_gram448_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram448_run64.bind (run row30328Orientation.signs 22 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b6))).map Grid.toRows)
private def box30328_22_gram448_run96 : Option (Grid 12) := box30328_22_gram448_run96Rows.map Grid.ofRows
private theorem box30328_22_gram448_run96_eq : (box30328_22_gram448_run64.bind (run row30328Orientation.signs 22 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b6)) = box30328_22_gram448_run96 := by decide +kernel

private theorem box30328_22_gram448_run : box30328_22_gram447_left.bind (run row30328Orientation.signs 118 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0b275a175b052b271b071a05171b072a0217072b5a072a152b052b071b251a0512170b1a571a5a15221707120a2b572b571a5b0a5a072a152b2a6a6b5a2b5ba75) = box30328_22_gram448_run96 :=
  run_from_eq row30328Orientation.signs 32 86 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0b275a175b052b271b071a05171b072a0217072b5a072a152b052b071b251a0512170b1a571a5a15221707120a2b572b571a5b0a5a072a152b2a6a6b5a2b5ba75 box30328_22_gram448_run0_eq (run_from_eq row30328Orientation.signs 32 54 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0 box30328_22_gram448_run32_eq (run_from_eq row30328Orientation.signs 32 22 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a0 box30328_22_gram448_run64_eq (box30328_22_gram448_run96_eq)))

def box30328_22_gram448 : Tree 12 := .close 118 0x807387a280a2a87282a072a08730a82082b68673807380a28752a05182a072a06370873063b8a8b7a1b782b687658673807380a26572a07260728752a05171b082a072a063708730b31063b8a8b782b6b3768675a1758765807380a2657231726072b052b071a05171b082a072a063703270b310a8b782b68675b275a17587658073657263723172a0726072b052b071a05171b072a032708675b275a17587656572a072b052a05171b072a0b275a175b052b271b071a05171b072a0217072b5a072a152b052b071b251a0512170b1a571a5a15221707120a2b572b571a5b0a5a072a152b2a6a6b5a2b5ba75
private theorem box30328_22_gram448_checked : box30328_22_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram447_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram448_run (by decide +kernel)

private def box30328_22_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram447_right.bind (run row30328Orientation.signs 6 0x7150712071a5726550626570))).map Grid.toRows)
private def box30328_22_gram449_run0 : Option (Grid 12) := box30328_22_gram449_run0Rows.map Grid.ofRows
private theorem box30328_22_gram449_run0_eq : (box30328_22_gram447_right.bind (run row30328Orientation.signs 6 0x7150712071a5726550626570)) = box30328_22_gram449_run0 := by decide +kernel

private theorem box30328_22_gram449_run : box30328_22_gram447_right.bind (run row30328Orientation.signs 6 0x7150712071a5726550626570) = box30328_22_gram449_run0 :=
  box30328_22_gram449_run0_eq

def box30328_22_gram449 : Tree 12 := .close 6 0x7150712071a5726550626570
private theorem box30328_22_gram449_checked : box30328_22_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram447_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram449_run (by decide +kernel)

def box30328_22_gram447 : Tree 12 := .split 0 0x0 5 7 (-105273613687186) box30328_22_gram448 box30328_22_gram449
private theorem box30328_22_gram447_checked : box30328_22_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram445_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram447_run box30328_22_gram447_left_eq box30328_22_gram447_right_eq box30328_22_gram448_checked box30328_22_gram449_checked

def box30328_22_gram445 : Tree 12 := .split 3 0x71a5a1522150 0 7 (48313523612990) box30328_22_gram446 box30328_22_gram447
private theorem box30328_22_gram445_checked : box30328_22_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram443_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram445_run box30328_22_gram445_left_eq box30328_22_gram445_right_eq box30328_22_gram446_checked box30328_22_gram447_checked

def box30328_22_gram443 : Tree 12 := .split 7 0x72b5b2a672a66052a6b765b7ba75 0 5 (185218842860347) box30328_22_gram444 box30328_22_gram445
private theorem box30328_22_gram443_checked : box30328_22_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram442_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram443_run box30328_22_gram443_left_eq box30328_22_gram443_right_eq box30328_22_gram444_checked box30328_22_gram445_checked

private def box30328_22_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram442_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_22_gram450_run0 : Option (Grid 12) := box30328_22_gram450_run0Rows.map Grid.ofRows
private theorem box30328_22_gram450_run0_eq : (box30328_22_gram442_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_22_gram450_run0 := by decide +kernel

private theorem box30328_22_gram450_run : box30328_22_gram442_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_22_gram450_run0 :=
  box30328_22_gram450_run0_eq

def box30328_22_gram450 : Tree 12 := .close 3 0x607550626570
private theorem box30328_22_gram450_checked : box30328_22_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram442_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram450_run (by decide +kernel)

def box30328_22_gram442 : Tree 12 := .split 0 0x0 5 7 (-86072190764855) box30328_22_gram443 box30328_22_gram450
private theorem box30328_22_gram442_checked : box30328_22_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram441_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram442_run box30328_22_gram442_left_eq box30328_22_gram442_right_eq box30328_22_gram443_checked box30328_22_gram450_checked

private def box30328_22_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram441_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_22_gram451_run0 : Option (Grid 12) := box30328_22_gram451_run0Rows.map Grid.ofRows
private theorem box30328_22_gram451_run0_eq : (box30328_22_gram441_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_22_gram451_run0 := by decide +kernel

private theorem box30328_22_gram451_run : box30328_22_gram441_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_22_gram451_run0 :=
  box30328_22_gram451_run0_eq

private def box30328_22_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram451_run0 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram451_left : Option (Grid 12) := box30328_22_gram451_leftRows.map Grid.ofRows
private theorem box30328_22_gram451_left_eq : splitChild? row30328Orientation.signs box30328_22_gram451_run0 0 0 5 7 (-86072190764855) false = box30328_22_gram451_left := by decide +kernel

private def box30328_22_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram451_run0 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram451_right : Option (Grid 12) := box30328_22_gram451_rightRows.map Grid.ofRows
private theorem box30328_22_gram451_right_eq : splitChild? row30328Orientation.signs box30328_22_gram451_run0 0 0 5 7 (-86072190764855) true = box30328_22_gram451_right := by decide +kernel

private def box30328_22_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram451_left.bind (run row30328Orientation.signs 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_22_gram452_run0 : Option (Grid 12) := box30328_22_gram452_run0Rows.map Grid.ofRows
private theorem box30328_22_gram452_run0_eq : (box30328_22_gram451_left.bind (run row30328Orientation.signs 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75)) = box30328_22_gram452_run0 := by decide +kernel

private theorem box30328_22_gram452_run : box30328_22_gram451_left.bind (run row30328Orientation.signs 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75) = box30328_22_gram452_run0 :=
  box30328_22_gram452_run0_eq

private def box30328_22_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram452_run0 0 0 0 5 (185218842860347) false).map Grid.toRows)
private def box30328_22_gram452_left : Option (Grid 12) := box30328_22_gram452_leftRows.map Grid.ofRows
private theorem box30328_22_gram452_left_eq : splitChild? row30328Orientation.signs box30328_22_gram452_run0 0 0 0 5 (185218842860347) false = box30328_22_gram452_left := by decide +kernel

private def box30328_22_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram452_run0 0 0 0 5 (185218842860347) true).map Grid.toRows)
private def box30328_22_gram452_right : Option (Grid 12) := box30328_22_gram452_rightRows.map Grid.ofRows
private theorem box30328_22_gram452_right_eq : splitChild? row30328Orientation.signs box30328_22_gram452_run0 0 0 0 5 (185218842860347) true = box30328_22_gram452_right := by decide +kernel

private def box30328_22_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram452_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_22_gram453_run0 : Option (Grid 12) := box30328_22_gram453_run0Rows.map Grid.ofRows
private theorem box30328_22_gram453_run0_eq : (box30328_22_gram452_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_22_gram453_run0 := by decide +kernel

private theorem box30328_22_gram453_run : box30328_22_gram452_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_22_gram453_run0 :=
  box30328_22_gram453_run0_eq

private def box30328_22_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram453_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram453_left : Option (Grid 12) := box30328_22_gram453_leftRows.map Grid.ofRows
private theorem box30328_22_gram453_left_eq : splitChild? row30328Orientation.signs box30328_22_gram453_run0 0 0 0 7 (93948630028776) false = box30328_22_gram453_left := by decide +kernel

private def box30328_22_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram453_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram453_right : Option (Grid 12) := box30328_22_gram453_rightRows.map Grid.ofRows
private theorem box30328_22_gram453_right_eq : splitChild? row30328Orientation.signs box30328_22_gram453_run0 0 0 0 7 (93948630028776) true = box30328_22_gram453_right := by decide +kernel

private def box30328_22_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram453_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_22_gram454_run0 : Option (Grid 12) := box30328_22_gram454_run0Rows.map Grid.ofRows
private theorem box30328_22_gram454_run0_eq : (box30328_22_gram453_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_22_gram454_run0 := by decide +kernel

private theorem box30328_22_gram454_run : box30328_22_gram453_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_22_gram454_run0 :=
  box30328_22_gram454_run0_eq

private def box30328_22_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram454_run0 0 0 5 7 (-105273613687186) false).map Grid.toRows)
private def box30328_22_gram454_left : Option (Grid 12) := box30328_22_gram454_leftRows.map Grid.ofRows
private theorem box30328_22_gram454_left_eq : splitChild? row30328Orientation.signs box30328_22_gram454_run0 0 0 5 7 (-105273613687186) false = box30328_22_gram454_left := by decide +kernel

private def box30328_22_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram454_run0 0 0 5 7 (-105273613687186) true).map Grid.toRows)
private def box30328_22_gram454_right : Option (Grid 12) := box30328_22_gram454_rightRows.map Grid.ofRows
private theorem box30328_22_gram454_right_eq : splitChild? row30328Orientation.signs box30328_22_gram454_run0 0 0 5 7 (-105273613687186) true = box30328_22_gram454_right := by decide +kernel

private def box30328_22_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram454_left.bind (run row30328Orientation.signs 32 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a072a08230a2b572b5b1a571a5a175a05171b0a1b7a0b7b0a782b6b2a6b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75))).map Grid.toRows)
private def box30328_22_gram455_run0 : Option (Grid 12) := box30328_22_gram455_run0Rows.map Grid.ofRows
private theorem box30328_22_gram455_run0_eq : (box30328_22_gram454_left.bind (run row30328Orientation.signs 32 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a072a08230a2b572b5b1a571a5a175a05171b0a1b7a0b7b0a782b6b2a6b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75)) = box30328_22_gram455_run0 := by decide +kernel

private def box30328_22_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram455_run0.bind (run row30328Orientation.signs 23 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a0))).map Grid.toRows)
private def box30328_22_gram455_run32 : Option (Grid 12) := box30328_22_gram455_run32Rows.map Grid.ofRows
private theorem box30328_22_gram455_run32_eq : (box30328_22_gram455_run0.bind (run row30328Orientation.signs 23 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a0)) = box30328_22_gram455_run32 := by decide +kernel

private theorem box30328_22_gram455_run : box30328_22_gram454_left.bind (run row30328Orientation.signs 55 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a072a08230a2b572b5b1a571a5a175a05171b0a1b7a0b7b0a782b6b2a6b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75) = box30328_22_gram455_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a072a08230a2b572b5b1a571a5a175a05171b0a1b7a0b7b0a782b6b2a6b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75 box30328_22_gram455_run0_eq (box30328_22_gram455_run32_eq)

def box30328_22_gram455 : Tree 12 := .close 55 0x60757083657260728752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052b271a05182a072a08230a2b572b5b1a571a5a175a05171b0a1b7a0b7b0a782b6b2a6b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a2b572b5ba75
private theorem box30328_22_gram455_checked : box30328_22_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram454_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram455_run (by decide +kernel)

private def box30328_22_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram454_right.bind (run row30328Orientation.signs 10 0x715075207120721071a57265a165506261526570))).map Grid.toRows)
private def box30328_22_gram456_run0 : Option (Grid 12) := box30328_22_gram456_run0Rows.map Grid.ofRows
private theorem box30328_22_gram456_run0_eq : (box30328_22_gram454_right.bind (run row30328Orientation.signs 10 0x715075207120721071a57265a165506261526570)) = box30328_22_gram456_run0 := by decide +kernel

private theorem box30328_22_gram456_run : box30328_22_gram454_right.bind (run row30328Orientation.signs 10 0x715075207120721071a57265a165506261526570) = box30328_22_gram456_run0 :=
  box30328_22_gram456_run0_eq

def box30328_22_gram456 : Tree 12 := .close 10 0x715075207120721071a57265a165506261526570
private theorem box30328_22_gram456_checked : box30328_22_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram456_run (by decide +kernel)

def box30328_22_gram454 : Tree 12 := .split 1 0xa072 5 7 (-105273613687186) box30328_22_gram455 box30328_22_gram456
private theorem box30328_22_gram454_checked : box30328_22_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram453_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram454_run box30328_22_gram454_left_eq box30328_22_gram454_right_eq box30328_22_gram455_checked box30328_22_gram456_checked

private def box30328_22_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram453_right.bind (run row30328Orientation.signs 4 0x8230a07380733270))).map Grid.toRows)
private def box30328_22_gram457_run0 : Option (Grid 12) := box30328_22_gram457_run0Rows.map Grid.ofRows
private theorem box30328_22_gram457_run0_eq : (box30328_22_gram453_right.bind (run row30328Orientation.signs 4 0x8230a07380733270)) = box30328_22_gram457_run0 := by decide +kernel

private theorem box30328_22_gram457_run : box30328_22_gram453_right.bind (run row30328Orientation.signs 4 0x8230a07380733270) = box30328_22_gram457_run0 :=
  box30328_22_gram457_run0_eq

private def box30328_22_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram457_run0 0 0 5 7 (-105273613687186) false).map Grid.toRows)
private def box30328_22_gram457_left : Option (Grid 12) := box30328_22_gram457_leftRows.map Grid.ofRows
private theorem box30328_22_gram457_left_eq : splitChild? row30328Orientation.signs box30328_22_gram457_run0 0 0 5 7 (-105273613687186) false = box30328_22_gram457_left := by decide +kernel

private def box30328_22_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram457_run0 0 0 5 7 (-105273613687186) true).map Grid.toRows)
private def box30328_22_gram457_right : Option (Grid 12) := box30328_22_gram457_rightRows.map Grid.ofRows
private theorem box30328_22_gram457_right_eq : splitChild? row30328Orientation.signs box30328_22_gram457_run0 0 0 5 7 (-105273613687186) true = box30328_22_gram457_right := by decide +kernel

private def box30328_22_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram457_left.bind (run row30328Orientation.signs 32 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b37686756073805282a0873063b8b376a052805282a0637082b6b2a6a2b58675807363a26372a072605272a03270a8b7a6b765b7b3a7b2a6a8b587b5a2b572b5a0b5ba75))).map Grid.toRows)
private def box30328_22_gram458_run0 : Option (Grid 12) := box30328_22_gram458_run0Rows.map Grid.ofRows
private theorem box30328_22_gram458_run0_eq : (box30328_22_gram457_left.bind (run row30328Orientation.signs 32 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b37686756073805282a0873063b8b376a052805282a0637082b6b2a6a2b58675807363a26372a072605272a03270a8b7a6b765b7b3a7b2a6a8b587b5a2b572b5a0b5ba75)) = box30328_22_gram458_run0 := by decide +kernel

private def box30328_22_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram458_run0.bind (run row30328Orientation.signs 20 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b3768675))).map Grid.toRows)
private def box30328_22_gram458_run32 : Option (Grid 12) := box30328_22_gram458_run32Rows.map Grid.ofRows
private theorem box30328_22_gram458_run32_eq : (box30328_22_gram458_run0.bind (run row30328Orientation.signs 20 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b3768675)) = box30328_22_gram458_run32 := by decide +kernel

private theorem box30328_22_gram458_run : box30328_22_gram457_left.bind (run row30328Orientation.signs 52 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b37686756073805282a0873063b8b376a052805282a0637082b6b2a6a2b58675807363a26372a072605272a03270a8b7a6b765b7b3a7b2a6a8b587b5a2b572b5a0b5ba75) = box30328_22_gram458_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b37686756073805282a0873063b8b376a052805282a0637082b6b2a6a2b58675807363a26372a072605272a03270a8b7a6b765b7b3a7b2a6a8b587b5a2b572b5a0b5ba75 box30328_22_gram458_run0_eq (box30328_22_gram458_run32_eq)

def box30328_22_gram458 : Tree 12 := .close 52 0x7630632032a8a8b7a3b782b6b376a2b586758765b26560736052637087307630652063b8b37686756073805282a0873063b8b376a052805282a0637082b6b2a6a2b58675807363a26372a072605272a03270a8b7a6b765b7b3a7b2a6a8b587b5a2b572b5a0b5ba75
private theorem box30328_22_gram458_checked : box30328_22_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram457_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram458_run (by decide +kernel)

private def box30328_22_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram457_right.bind (run row30328Orientation.signs 13 0x8760873080b686758073b052605265b765a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_22_gram459_run0 : Option (Grid 12) := box30328_22_gram459_run0Rows.map Grid.ofRows
private theorem box30328_22_gram459_run0_eq : (box30328_22_gram457_right.bind (run row30328Orientation.signs 13 0x8760873080b686758073b052605265b765a7b2a687b5a6b5ba75)) = box30328_22_gram459_run0 := by decide +kernel

private theorem box30328_22_gram459_run : box30328_22_gram457_right.bind (run row30328Orientation.signs 13 0x8760873080b686758073b052605265b765a7b2a687b5a6b5ba75) = box30328_22_gram459_run0 :=
  box30328_22_gram459_run0_eq

def box30328_22_gram459 : Tree 12 := .close 13 0x8760873080b686758073b052605265b765a7b2a687b5a6b5ba75
private theorem box30328_22_gram459_checked : box30328_22_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram457_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram459_run (by decide +kernel)

def box30328_22_gram457 : Tree 12 := .split 4 0x8230a07380733270 5 7 (-105273613687186) box30328_22_gram458 box30328_22_gram459
private theorem box30328_22_gram457_checked : box30328_22_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram453_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram457_run box30328_22_gram457_left_eq box30328_22_gram457_right_eq box30328_22_gram458_checked box30328_22_gram459_checked

def box30328_22_gram453 : Tree 12 := .split 2 0xb0522150 0 7 (93948630028776) box30328_22_gram454 box30328_22_gram457
private theorem box30328_22_gram453_checked : box30328_22_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram452_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram453_run box30328_22_gram453_left_eq box30328_22_gram453_right_eq box30328_22_gram454_checked box30328_22_gram457_checked

private def box30328_22_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram452_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram460_run0 : Option (Grid 12) := box30328_22_gram460_run0Rows.map Grid.ofRows
private theorem box30328_22_gram460_run0_eq : (box30328_22_gram452_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram460_run0 := by decide +kernel

private theorem box30328_22_gram460_run : box30328_22_gram452_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram460_run0 :=
  box30328_22_gram460_run0_eq

private def box30328_22_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram460_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram460_left : Option (Grid 12) := box30328_22_gram460_leftRows.map Grid.ofRows
private theorem box30328_22_gram460_left_eq : splitChild? row30328Orientation.signs box30328_22_gram460_run0 0 0 0 7 (93948630028776) false = box30328_22_gram460_left := by decide +kernel

private def box30328_22_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram460_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram460_right : Option (Grid 12) := box30328_22_gram460_rightRows.map Grid.ofRows
private theorem box30328_22_gram460_right_eq : splitChild? row30328Orientation.signs box30328_22_gram460_run0 0 0 0 7 (93948630028776) true = box30328_22_gram460_right := by decide +kernel

private theorem box30328_22_gram461_run : box30328_22_gram460_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram460_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram460_left

private def box30328_22_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram460_left 0 0 5 7 (-105273613687186) false).map Grid.toRows)
private def box30328_22_gram461_left : Option (Grid 12) := box30328_22_gram461_leftRows.map Grid.ofRows
private theorem box30328_22_gram461_left_eq : splitChild? row30328Orientation.signs box30328_22_gram460_left 0 0 5 7 (-105273613687186) false = box30328_22_gram461_left := by decide +kernel

private def box30328_22_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram460_left 0 0 5 7 (-105273613687186) true).map Grid.toRows)
private def box30328_22_gram461_right : Option (Grid 12) := box30328_22_gram461_rightRows.map Grid.ofRows
private theorem box30328_22_gram461_right_eq : splitChild? row30328Orientation.signs box30328_22_gram460_left 0 0 5 7 (-105273613687186) true = box30328_22_gram461_right := by decide +kernel

private def box30328_22_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram461_left.bind (run row30328Orientation.signs 8 0xb1a5a152a2b565b7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_22_gram462_run0 : Option (Grid 12) := box30328_22_gram462_run0Rows.map Grid.ofRows
private theorem box30328_22_gram462_run0_eq : (box30328_22_gram461_left.bind (run row30328Orientation.signs 8 0xb1a5a152a2b565b7b3a7b2a687b5ba75)) = box30328_22_gram462_run0 := by decide +kernel

private theorem box30328_22_gram462_run : box30328_22_gram461_left.bind (run row30328Orientation.signs 8 0xb1a5a152a2b565b7b3a7b2a687b5ba75) = box30328_22_gram462_run0 :=
  box30328_22_gram462_run0_eq

private def box30328_22_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram462_run0 0 0 0 5 (196627619464293) false).map Grid.toRows)
private def box30328_22_gram462_left : Option (Grid 12) := box30328_22_gram462_leftRows.map Grid.ofRows
private theorem box30328_22_gram462_left_eq : splitChild? row30328Orientation.signs box30328_22_gram462_run0 0 0 0 5 (196627619464293) false = box30328_22_gram462_left := by decide +kernel

private def box30328_22_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram462_run0 0 0 0 5 (196627619464293) true).map Grid.toRows)
private def box30328_22_gram462_right : Option (Grid 12) := box30328_22_gram462_rightRows.map Grid.ofRows
private theorem box30328_22_gram462_right_eq : splitChild? row30328Orientation.signs box30328_22_gram462_run0 0 0 0 5 (196627619464293) true = box30328_22_gram462_right := by decide +kernel

private def box30328_22_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram462_left.bind (run row30328Orientation.signs 32 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2b052a05182a06370b310a8b782b68675b275a17587658073657263723172a0726072b052b071b251b051a051327071207210a2b572b5b1a571a5a152b2512150))).map Grid.toRows)
private def box30328_22_gram463_run0 : Option (Grid 12) := box30328_22_gram463_run0Rows.map Grid.ofRows
private theorem box30328_22_gram463_run0_eq : (box30328_22_gram462_left.bind (run row30328Orientation.signs 32 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2b052a05182a06370b310a8b782b68675b275a17587658073657263723172a0726072b052b071b251b051a051327071207210a2b572b5b1a571a5a152b2512150)) = box30328_22_gram463_run0 := by decide +kernel

private def box30328_22_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram463_run0.bind (run row30328Orientation.signs 20 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2))).map Grid.toRows)
private def box30328_22_gram463_run32 : Option (Grid 12) := box30328_22_gram463_run32Rows.map Grid.ofRows
private theorem box30328_22_gram463_run32_eq : (box30328_22_gram463_run0.bind (run row30328Orientation.signs 20 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2)) = box30328_22_gram463_run32 := by decide +kernel

private theorem box30328_22_gram463_run : box30328_22_gram462_left.bind (run row30328Orientation.signs 52 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2b052a05182a06370b310a8b782b68675b275a17587658073657263723172a0726072b052b071b251b051a051327071207210a2b572b5b1a571a5a152b2512150) = box30328_22_gram463_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2b052a05182a06370b310a8b782b68675b275a17587658073657263723172a0726072b052b071b251b051a051327071207210a2b572b5b1a571a5a152b2512150 box30328_22_gram463_run0_eq (box30328_22_gram463_run32_eq)

def box30328_22_gram463 : Tree 12 := .close 52 0x75b6768586758765873065206073805282a0637063b8a8b782b6867360738730b31063b8807380a2b052a05182a06370b310a8b782b68675b275a17587658073657263723172a0726072b052b071b251b051a051327071207210a2b572b5b1a571a5a152b2512150
private theorem box30328_22_gram463_checked : box30328_22_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram462_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram463_run (by decide +kernel)

private def box30328_22_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram462_right.bind (run row30328Orientation.signs 32 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b3768765867380736052652063b8b376876586736052637065206052652063b8b3766052a051637065206372a152a0526052327065207210a2b572b571a586758765a1526052b25121506520))).map Grid.toRows)
private def box30328_22_gram464_run0 : Option (Grid 12) := box30328_22_gram464_run0Rows.map Grid.ofRows
private theorem box30328_22_gram464_run0_eq : (box30328_22_gram462_right.bind (run row30328Orientation.signs 32 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b3768765867380736052652063b8b376876586736052637065206052652063b8b3766052a051637065206372a152a0526052327065207210a2b572b571a586758765a1526052b25121506520)) = box30328_22_gram464_run0 := by decide +kernel

private def box30328_22_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram464_run0.bind (run row30328Orientation.signs 32 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b37687658673807360526520))).map Grid.toRows)
private def box30328_22_gram464_run32 : Option (Grid 12) := box30328_22_gram464_run32Rows.map Grid.ofRows
private theorem box30328_22_gram464_run32_eq : (box30328_22_gram464_run0.bind (run row30328Orientation.signs 32 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b37687658673807360526520)) = box30328_22_gram464_run32 := by decide +kernel

private def box30328_22_gram464_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram464_run32.bind (run row30328Orientation.signs 6 0x63b8b3768765867380526052))).map Grid.toRows)
private def box30328_22_gram464_run64 : Option (Grid 12) := box30328_22_gram464_run64Rows.map Grid.ofRows
private theorem box30328_22_gram464_run64_eq : (box30328_22_gram464_run32.bind (run row30328Orientation.signs 6 0x63b8b3768765867380526052)) = box30328_22_gram464_run64 := by decide +kernel

private theorem box30328_22_gram464_run : box30328_22_gram462_right.bind (run row30328Orientation.signs 70 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b3768765867380736052652063b8b376876586736052637065206052652063b8b3766052a051637065206372a152a0526052327065207210a2b572b571a586758765a1526052b25121506520) = box30328_22_gram464_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b3768765867380736052652063b8b376876586736052637065206052652063b8b3766052a051637065206372a152a0526052327065207210a2b572b571a586758765a1526052b25121506520 box30328_22_gram464_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b37687658673807360526520 box30328_22_gram464_run32_eq (box30328_22_gram464_run64_eq))

private def box30328_22_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram464_run64 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram464_left : Option (Grid 12) := box30328_22_gram464_leftRows.map Grid.ofRows
private theorem box30328_22_gram464_left_eq : splitChild? row30328Orientation.signs box30328_22_gram464_run64 0 0 0 7 (82539853424829) false = box30328_22_gram464_left := by decide +kernel

private def box30328_22_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram464_run64 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram464_right : Option (Grid 12) := box30328_22_gram464_rightRows.map Grid.ofRows
private theorem box30328_22_gram464_right_eq : splitChild? row30328Orientation.signs box30328_22_gram464_run64 0 0 0 7 (82539853424829) true = box30328_22_gram464_right := by decide +kernel

private def box30328_22_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram464_left.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b376768586758765607363708730652063b8b3768673607380a2a832a05182a0637063b8a8b7a3b782b6b376a175876586738073a0726072637032708730652071207210))).map Grid.toRows)
private def box30328_22_gram465_run0 : Option (Grid 12) := box30328_22_gram465_run0Rows.map Grid.ofRows
private theorem box30328_22_gram465_run0_eq : (box30328_22_gram464_left.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b376768586758765607363708730652063b8b3768673607380a2a832a05182a0637063b8a8b7a3b782b6b376a175876586738073a0726072637032708730652071207210)) = box30328_22_gram465_run0 := by decide +kernel

private def box30328_22_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram465_run0.bind (run row30328Orientation.signs 7 0x632032a8a8b7a3b782b6b3767685))).map Grid.toRows)
private def box30328_22_gram465_run32 : Option (Grid 12) := box30328_22_gram465_run32Rows.map Grid.ofRows
private theorem box30328_22_gram465_run32_eq : (box30328_22_gram465_run0.bind (run row30328Orientation.signs 7 0x632032a8a8b7a3b782b6b3767685)) = box30328_22_gram465_run32 := by decide +kernel

private theorem box30328_22_gram465_run : box30328_22_gram464_left.bind (run row30328Orientation.signs 39 0x632032a8a8b7a3b782b6b376768586758765607363708730652063b8b3768673607380a2a832a05182a0637063b8a8b7a3b782b6b376a175876586738073a0726072637032708730652071207210) = box30328_22_gram465_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x632032a8a8b7a3b782b6b376768586758765607363708730652063b8b3768673607380a2a832a05182a0637063b8a8b7a3b782b6b376a175876586738073a0726072637032708730652071207210 box30328_22_gram465_run0_eq (box30328_22_gram465_run32_eq)

def box30328_22_gram465 : Tree 12 := .close 39 0x632032a8a8b7a3b782b6b376768586758765607363708730652063b8b3768673607380a2a832a05182a0637063b8a8b7a3b782b6b376a175876586738073a0726072637032708730652071207210
private theorem box30328_22_gram465_checked : box30328_22_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram464_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram465_run (by decide +kernel)

private def box30328_22_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram464_right.bind (run row30328Orientation.signs 17 0x632032a8a8b7a3b782b6b37676858675876560738730652063b88673807360736370))).map Grid.toRows)
private def box30328_22_gram466_run0 : Option (Grid 12) := box30328_22_gram466_run0Rows.map Grid.ofRows
private theorem box30328_22_gram466_run0_eq : (box30328_22_gram464_right.bind (run row30328Orientation.signs 17 0x632032a8a8b7a3b782b6b37676858675876560738730652063b88673807360736370)) = box30328_22_gram466_run0 := by decide +kernel

private theorem box30328_22_gram466_run : box30328_22_gram464_right.bind (run row30328Orientation.signs 17 0x632032a8a8b7a3b782b6b37676858675876560738730652063b88673807360736370) = box30328_22_gram466_run0 :=
  box30328_22_gram466_run0_eq

def box30328_22_gram466 : Tree 12 := .close 17 0x632032a8a8b7a3b782b6b37676858675876560738730652063b88673807360736370
private theorem box30328_22_gram466_checked : box30328_22_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram464_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram466_run (by decide +kernel)

def box30328_22_gram464 : Tree 12 := .split 70 0x63b8b376876586738052605282a06370652063b8a8b782b6b376876586738073605263708730652063b8b376876586738052605282a06370652063b8a8b782b6b3768765867380736052652063b8b376876586736052637065206052652063b8b3766052a051637065206372a152a0526052327065207210a2b572b571a586758765a1526052b25121506520 0 7 (82539853424829) box30328_22_gram465 box30328_22_gram466
private theorem box30328_22_gram464_checked : box30328_22_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram462_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram464_run box30328_22_gram464_left_eq box30328_22_gram464_right_eq box30328_22_gram465_checked box30328_22_gram466_checked

def box30328_22_gram462 : Tree 12 := .split 8 0xb1a5a152a2b565b7b3a7b2a687b5ba75 0 5 (196627619464293) box30328_22_gram463 box30328_22_gram464
private theorem box30328_22_gram462_checked : box30328_22_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram461_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram462_run box30328_22_gram462_left_eq box30328_22_gram462_right_eq box30328_22_gram463_checked box30328_22_gram464_checked

private def box30328_22_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram461_right.bind (run row30328Orientation.signs 32 0x807387637063805282a063708760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b58765a072605265b765a7b2a6ba75))).map Grid.toRows)
private def box30328_22_gram467_run0 : Option (Grid 12) := box30328_22_gram467_run0Rows.map Grid.ofRows
private theorem box30328_22_gram467_run0_eq : (box30328_22_gram461_right.bind (run row30328Orientation.signs 32 0x807387637063805282a063708760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b58765a072605265b765a7b2a6ba75)) = box30328_22_gram467_run0 := by decide +kernel

private def box30328_22_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram467_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_22_gram467_run32 : Option (Grid 12) := box30328_22_gram467_run32Rows.map Grid.ofRows
private theorem box30328_22_gram467_run32_eq : (box30328_22_gram467_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_22_gram467_run32 := by decide +kernel

private theorem box30328_22_gram467_run : box30328_22_gram461_right.bind (run row30328Orientation.signs 33 0x807387637063805282a063708760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b58765a072605265b765a7b2a6ba75) = box30328_22_gram467_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807387637063805282a063708760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b58765a072605265b765a7b2a6ba75 box30328_22_gram467_run0_eq (box30328_22_gram467_run32_eq)

def box30328_22_gram467 : Tree 12 := .close 33 0x807387637063805282a063708760763063b8a8b782b6b376807386706370876063b7b3a780736372a370327072a6a076a6b572b58765a072605265b765a7b2a6ba75
private theorem box30328_22_gram467_checked : box30328_22_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram461_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram467_run (by decide +kernel)

def box30328_22_gram461 : Tree 12 := .split 0 0x0 5 7 (-105273613687186) box30328_22_gram462 box30328_22_gram467
private theorem box30328_22_gram461_checked : box30328_22_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram460_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram461_run box30328_22_gram461_left_eq box30328_22_gram461_right_eq box30328_22_gram462_checked box30328_22_gram467_checked

private def box30328_22_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram460_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_22_gram468_run0 : Option (Grid 12) := box30328_22_gram468_run0Rows.map Grid.ofRows
private theorem box30328_22_gram468_run0_eq : (box30328_22_gram460_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_22_gram468_run0 := by decide +kernel

private theorem box30328_22_gram468_run : box30328_22_gram460_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_22_gram468_run0 :=
  box30328_22_gram468_run0_eq

private def box30328_22_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram468_run0 0 0 5 7 (-105273613687186) false).map Grid.toRows)
private def box30328_22_gram468_left : Option (Grid 12) := box30328_22_gram468_leftRows.map Grid.ofRows
private theorem box30328_22_gram468_left_eq : splitChild? row30328Orientation.signs box30328_22_gram468_run0 0 0 5 7 (-105273613687186) false = box30328_22_gram468_left := by decide +kernel

private def box30328_22_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram468_run0 0 0 5 7 (-105273613687186) true).map Grid.toRows)
private def box30328_22_gram468_right : Option (Grid 12) := box30328_22_gram468_rightRows.map Grid.ofRows
private theorem box30328_22_gram468_right_eq : splitChild? row30328Orientation.signs box30328_22_gram468_run0 0 0 5 7 (-105273613687186) true = box30328_22_gram468_right := by decide +kernel

private def box30328_22_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram468_left.bind (run row30328Orientation.signs 32 0x80b6b086b065867380736073b06260526370652063b8b376867587656073652063b8b376607363b8b3766370b2a663a26372605272a0327065b7b3a7a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_22_gram469_run0 : Option (Grid 12) := box30328_22_gram469_run0Rows.map Grid.ofRows
private theorem box30328_22_gram469_run0_eq : (box30328_22_gram468_left.bind (run row30328Orientation.signs 32 0x80b6b086b065867380736073b06260526370652063b8b376867587656073652063b8b376607363b8b3766370b2a663a26372605272a0327065b7b3a7a2b572b5a0b5ba758675)) = box30328_22_gram469_run0 := by decide +kernel

private def box30328_22_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram469_run0.bind (run row30328Orientation.signs 3 0x80b6b086b065))).map Grid.toRows)
private def box30328_22_gram469_run32 : Option (Grid 12) := box30328_22_gram469_run32Rows.map Grid.ofRows
private theorem box30328_22_gram469_run32_eq : (box30328_22_gram469_run0.bind (run row30328Orientation.signs 3 0x80b6b086b065)) = box30328_22_gram469_run32 := by decide +kernel

private theorem box30328_22_gram469_run : box30328_22_gram468_left.bind (run row30328Orientation.signs 35 0x80b6b086b065867380736073b06260526370652063b8b376867587656073652063b8b376607363b8b3766370b2a663a26372605272a0327065b7b3a7a2b572b5a0b5ba758675) = box30328_22_gram469_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x80b6b086b065867380736073b06260526370652063b8b376867587656073652063b8b376607363b8b3766370b2a663a26372605272a0327065b7b3a7a2b572b5a0b5ba758675 box30328_22_gram469_run0_eq (box30328_22_gram469_run32_eq)

def box30328_22_gram469 : Tree 12 := .close 35 0x80b6b086b065867380736073b06260526370652063b8b376867587656073652063b8b376607363b8b3766370b2a663a26372605272a0327065b7b3a7a2b572b5a0b5ba758675
private theorem box30328_22_gram469_checked : box30328_22_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram468_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram469_run (by decide +kernel)

private def box30328_22_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram468_right.bind (run row30328Orientation.signs 23 0x60b8b0a7a07670838073805282a0a8608760a8b782b6867587658073b052a0526052a6b765b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_22_gram470_run0 : Option (Grid 12) := box30328_22_gram470_run0Rows.map Grid.ofRows
private theorem box30328_22_gram470_run0_eq : (box30328_22_gram468_right.bind (run row30328Orientation.signs 23 0x60b8b0a7a07670838073805282a0a8608760a8b782b6867587658073b052a0526052a6b765b765a7b2a687b5ba75)) = box30328_22_gram470_run0 := by decide +kernel

private theorem box30328_22_gram470_run : box30328_22_gram468_right.bind (run row30328Orientation.signs 23 0x60b8b0a7a07670838073805282a0a8608760a8b782b6867587658073b052a0526052a6b765b765a7b2a687b5ba75) = box30328_22_gram470_run0 :=
  box30328_22_gram470_run0_eq

def box30328_22_gram470 : Tree 12 := .close 23 0x60b8b0a7a07670838073805282a0a8608760a8b782b6867587658073b052a0526052a6b765b765a7b2a687b5ba75
private theorem box30328_22_gram470_checked : box30328_22_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram468_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram470_run (by decide +kernel)

def box30328_22_gram468 : Tree 12 := .split 1 0xa073 5 7 (-105273613687186) box30328_22_gram469 box30328_22_gram470
private theorem box30328_22_gram468_checked : box30328_22_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram460_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram468_run box30328_22_gram468_left_eq box30328_22_gram468_right_eq box30328_22_gram469_checked box30328_22_gram470_checked

def box30328_22_gram460 : Tree 12 := .split 1 0x2150 0 7 (93948630028776) box30328_22_gram461 box30328_22_gram468
private theorem box30328_22_gram460_checked : box30328_22_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram452_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram460_run box30328_22_gram460_left_eq box30328_22_gram460_right_eq box30328_22_gram461_checked box30328_22_gram468_checked

def box30328_22_gram452 : Tree 12 := .split 8 0xb2a672a672b5a6b7b2a687b5a6b5ba75 0 5 (185218842860347) box30328_22_gram453 box30328_22_gram460
private theorem box30328_22_gram452_checked : box30328_22_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram451_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram452_run box30328_22_gram452_left_eq box30328_22_gram452_right_eq box30328_22_gram453_checked box30328_22_gram460_checked

private def box30328_22_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram451_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_22_gram471_run0 : Option (Grid 12) := box30328_22_gram471_run0Rows.map Grid.ofRows
private theorem box30328_22_gram471_run0_eq : (box30328_22_gram451_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_22_gram471_run0 := by decide +kernel

private theorem box30328_22_gram471_run : box30328_22_gram451_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_22_gram471_run0 :=
  box30328_22_gram471_run0_eq

def box30328_22_gram471 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_22_gram471_checked : box30328_22_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram451_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram471_run (by decide +kernel)

def box30328_22_gram451 : Tree 12 := .split 1 0xa073 5 7 (-86072190764855) box30328_22_gram452 box30328_22_gram471
private theorem box30328_22_gram451_checked : box30328_22_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram441_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram451_run box30328_22_gram451_left_eq box30328_22_gram451_right_eq box30328_22_gram452_checked box30328_22_gram471_checked

def box30328_22_gram441 : Tree 12 := .split 1 0x6052 0 7 (71131076820883) box30328_22_gram442 box30328_22_gram451
private theorem box30328_22_gram441_checked : box30328_22_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram431_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram441_run box30328_22_gram441_left_eq box30328_22_gram441_right_eq box30328_22_gram442_checked box30328_22_gram451_checked

def box30328_22_gram431 : Tree 12 := .split 2 0x65b765a7 0 5 (162401289652454) box30328_22_gram432 box30328_22_gram441
theorem box30328_22_gram431_checked : box30328_22_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram431_run box30328_22_gram431_left_eq box30328_22_gram431_right_eq box30328_22_gram432_checked box30328_22_gram441_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
