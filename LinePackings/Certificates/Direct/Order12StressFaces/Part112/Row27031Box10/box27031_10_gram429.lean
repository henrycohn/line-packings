module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_10_gram429_run : box27031_10_gram353_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram353_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram353_right

private def box27031_10_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram353_right 0 0 0 7 (90639174236219) false).map Grid.toRows)
private def box27031_10_gram429_left : Option (Grid 12) := box27031_10_gram429_leftRows.map Grid.ofRows
private theorem box27031_10_gram429_left_eq : splitChild? row27031Orientation.signs box27031_10_gram353_right 0 0 0 7 (90639174236219) false = box27031_10_gram429_left := by decide +kernel

private def box27031_10_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram353_right 0 0 0 7 (90639174236219) true).map Grid.toRows)
private def box27031_10_gram429_right : Option (Grid 12) := box27031_10_gram429_rightRows.map Grid.ofRows
private theorem box27031_10_gram429_right_eq : splitChild? row27031Orientation.signs box27031_10_gram353_right 0 0 0 7 (90639174236219) true = box27031_10_gram429_right := by decide +kernel

private theorem box27031_10_gram430_run : box27031_10_gram429_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram429_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram429_left

private def box27031_10_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram429_left 0 0 0 10 (26599171140223) false).map Grid.toRows)
private def box27031_10_gram430_left : Option (Grid 12) := box27031_10_gram430_leftRows.map Grid.ofRows
private theorem box27031_10_gram430_left_eq : splitChild? row27031Orientation.signs box27031_10_gram429_left 0 0 0 10 (26599171140223) false = box27031_10_gram430_left := by decide +kernel

private def box27031_10_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram429_left 0 0 0 10 (26599171140223) true).map Grid.toRows)
private def box27031_10_gram430_right : Option (Grid 12) := box27031_10_gram430_rightRows.map Grid.ofRows
private theorem box27031_10_gram430_right_eq : splitChild? row27031Orientation.signs box27031_10_gram429_left 0 0 0 10 (26599171140223) true = box27031_10_gram430_right := by decide +kernel

private def box27031_10_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram430_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310))).map Grid.toRows)
private def box27031_10_gram431_run0 : Option (Grid 12) := box27031_10_gram431_run0Rows.map Grid.ofRows
private theorem box27031_10_gram431_run0_eq : (box27031_10_gram430_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310)) = box27031_10_gram431_run0 := by decide +kernel

private theorem box27031_10_gram431_run : box27031_10_gram430_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310) = box27031_10_gram431_run0 :=
  box27031_10_gram431_run0_eq

private def box27031_10_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram431_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram431_left : Option (Grid 12) := box27031_10_gram431_leftRows.map Grid.ofRows
private theorem box27031_10_gram431_left_eq : splitChild? row27031Orientation.signs box27031_10_gram431_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram431_left := by decide +kernel

private def box27031_10_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram431_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram431_right : Option (Grid 12) := box27031_10_gram431_rightRows.map Grid.ofRows
private theorem box27031_10_gram431_right_eq : splitChild? row27031Orientation.signs box27031_10_gram431_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram431_right := by decide +kernel

private def box27031_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram431_left.bind (run row27031Orientation.signs 32 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a48071802180804387a084a0a4808273804387a084a082a0a480804384a0a4803210804384a084707340213042103210734187a071407130213080a373a032a0a340a497a4707340))).map Grid.toRows)
private def box27031_10_gram432_run0 : Option (Grid 12) := box27031_10_gram432_run0Rows.map Grid.ofRows
private theorem box27031_10_gram432_run0_eq : (box27031_10_gram431_left.bind (run row27031Orientation.signs 32 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a48071802180804387a084a0a4808273804387a084a082a0a480804384a0a4803210804384a084707340213042103210734187a071407130213080a373a032a0a340a497a4707340)) = box27031_10_gram432_run0 := by decide +kernel

private def box27031_10_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram432_run0.bind (run row27031Orientation.signs 32 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a480718021808043))).map Grid.toRows)
private def box27031_10_gram432_run32 : Option (Grid 12) := box27031_10_gram432_run32Rows.map Grid.ofRows
private theorem box27031_10_gram432_run32_eq : (box27031_10_gram432_run0.bind (run row27031Orientation.signs 32 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a480718021808043)) = box27031_10_gram432_run32 := by decide +kernel

private def box27031_10_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram432_run32.bind (run row27031Orientation.signs 7 0x7094907292a0a97092a7a2749074))).map Grid.toRows)
private def box27031_10_gram432_run64 : Option (Grid 12) := box27031_10_gram432_run64Rows.map Grid.ofRows
private theorem box27031_10_gram432_run64_eq : (box27031_10_gram432_run32.bind (run row27031Orientation.signs 7 0x7094907292a0a97092a7a2749074)) = box27031_10_gram432_run64 := by decide +kernel

private theorem box27031_10_gram432_run : box27031_10_gram431_left.bind (run row27031Orientation.signs 71 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a48071802180804387a084a0a4808273804387a084a082a0a480804384a0a4803210804384a084707340213042103210734187a071407130213080a373a032a0a340a497a4707340) = box27031_10_gram432_run64 :=
  run_from_eq row27031Orientation.signs 32 39 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a48071802180804387a084a0a4808273804387a084a082a0a480804384a0a4803210804384a084707340213042103210734187a071407130213080a373a032a0a340a497a4707340 box27031_10_gram432_run0_eq (run_from_eq row27031Orientation.signs 32 7 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a480718021808043 box27031_10_gram432_run32_eq (box27031_10_gram432_run64_eq))

def box27031_10_gram432 : Tree 12 := .close 71 0x7094907292a0a97092a7a274907490729281423198a074a042a0a480a28790a49174827387a02180a4708270874073407140321090a770a4a97482738143804387a084a074a0a48071802180804387a084a0a4808273804387a084a082a0a480804384a0a4803210804384a084707340213042103210734187a071407130213080a373a032a0a340a497a4707340
private theorem box27031_10_gram432_checked : box27031_10_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram431_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram432_run (by decide +kernel)

private def box27031_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram431_right.bind (run row27031Orientation.signs 8 0x40a8804384a080a3a4838470a340a470))).map Grid.toRows)
private def box27031_10_gram433_run0 : Option (Grid 12) := box27031_10_gram433_run0Rows.map Grid.ofRows
private theorem box27031_10_gram433_run0_eq : (box27031_10_gram431_right.bind (run row27031Orientation.signs 8 0x40a8804384a080a3a4838470a340a470)) = box27031_10_gram433_run0 := by decide +kernel

private theorem box27031_10_gram433_run : box27031_10_gram431_right.bind (run row27031Orientation.signs 8 0x40a8804384a080a3a4838470a340a470) = box27031_10_gram433_run0 :=
  box27031_10_gram433_run0_eq

def box27031_10_gram433 : Tree 12 := .close 8 0x40a8804384a080a3a4838470a340a470
private theorem box27031_10_gram433_checked : box27031_10_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram431_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram433_run (by decide +kernel)

def box27031_10_gram431 : Tree 12 := .split 5 0x87a080a3a430a410a310 4 7 (-70267208676881) box27031_10_gram432 box27031_10_gram433
private theorem box27031_10_gram431_checked : box27031_10_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram430_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram431_run box27031_10_gram431_left_eq box27031_10_gram431_right_eq box27031_10_gram432_checked box27031_10_gram433_checked

private def box27031_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram430_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430))).map Grid.toRows)
private def box27031_10_gram434_run0 : Option (Grid 12) := box27031_10_gram434_run0Rows.map Grid.ofRows
private theorem box27031_10_gram434_run0_eq : (box27031_10_gram430_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430)) = box27031_10_gram434_run0 := by decide +kernel

private theorem box27031_10_gram434_run : box27031_10_gram430_right.bind (run row27031Orientation.signs 4 0x7120213032a0a430) = box27031_10_gram434_run0 :=
  box27031_10_gram434_run0_eq

private def box27031_10_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram434_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram434_left : Option (Grid 12) := box27031_10_gram434_leftRows.map Grid.ofRows
private theorem box27031_10_gram434_left_eq : splitChild? row27031Orientation.signs box27031_10_gram434_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram434_left := by decide +kernel

private def box27031_10_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram434_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram434_right : Option (Grid 12) := box27031_10_gram434_rightRows.map Grid.ofRows
private theorem box27031_10_gram434_right_eq : splitChild? row27031Orientation.signs box27031_10_gram434_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram434_right := by decide +kernel

private def box27031_10_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram434_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_10_gram435_run0 : Option (Grid 12) := box27031_10_gram435_run0Rows.map Grid.ofRows
private theorem box27031_10_gram435_run0_eq : (box27031_10_gram434_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_10_gram435_run0 := by decide +kernel

private theorem box27031_10_gram435_run : box27031_10_gram434_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_10_gram435_run0 :=
  box27031_10_gram435_run0_eq

private def box27031_10_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram435_run0 0 0 0 7 (57522446550234) false).map Grid.toRows)
private def box27031_10_gram435_left : Option (Grid 12) := box27031_10_gram435_leftRows.map Grid.ofRows
private theorem box27031_10_gram435_left_eq : splitChild? row27031Orientation.signs box27031_10_gram435_run0 0 0 0 7 (57522446550234) false = box27031_10_gram435_left := by decide +kernel

private def box27031_10_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram435_run0 0 0 0 7 (57522446550234) true).map Grid.toRows)
private def box27031_10_gram435_right : Option (Grid 12) := box27031_10_gram435_rightRows.map Grid.ofRows
private theorem box27031_10_gram435_right_eq : splitChild? row27031Orientation.signs box27031_10_gram435_run0 0 0 0 7 (57522446550234) true = box27031_10_gram435_right := by decide +kernel

private def box27031_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram435_left.bind (run row27031Orientation.signs 24 0x42979274a451523142312130a12032105471502171302130732032109174213032102130a47032707340714071307320))).map Grid.toRows)
private def box27031_10_gram436_run0 : Option (Grid 12) := box27031_10_gram436_run0Rows.map Grid.ofRows
private theorem box27031_10_gram436_run0_eq : (box27031_10_gram435_left.bind (run row27031Orientation.signs 24 0x42979274a451523142312130a12032105471502171302130732032109174213032102130a47032707340714071307320)) = box27031_10_gram436_run0 := by decide +kernel

private theorem box27031_10_gram436_run : box27031_10_gram435_left.bind (run row27031Orientation.signs 24 0x42979274a451523142312130a12032105471502171302130732032109174213032102130a47032707340714071307320) = box27031_10_gram436_run0 :=
  box27031_10_gram436_run0_eq

private def box27031_10_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram436_run0 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram436_left : Option (Grid 12) := box27031_10_gram436_leftRows.map Grid.ofRows
private theorem box27031_10_gram436_left_eq : splitChild? row27031Orientation.signs box27031_10_gram436_run0 0 0 0 10 (50044256065723) false = box27031_10_gram436_left := by decide +kernel

private def box27031_10_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram436_run0 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram436_right : Option (Grid 12) := box27031_10_gram436_rightRows.map Grid.ofRows
private theorem box27031_10_gram436_right_eq : splitChild? row27031Orientation.signs box27031_10_gram436_run0 0 0 0 10 (50044256065723) true = box27031_10_gram436_right := by decide +kernel

private def box27031_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram436_left.bind (run row27031Orientation.signs 7 0x3240429792a1a240a140a974a470))).map Grid.toRows)
private def box27031_10_gram437_run0 : Option (Grid 12) := box27031_10_gram437_run0Rows.map Grid.ofRows
private theorem box27031_10_gram437_run0_eq : (box27031_10_gram436_left.bind (run row27031Orientation.signs 7 0x3240429792a1a240a140a974a470)) = box27031_10_gram437_run0 := by decide +kernel

private theorem box27031_10_gram437_run : box27031_10_gram436_left.bind (run row27031Orientation.signs 7 0x3240429792a1a240a140a974a470) = box27031_10_gram437_run0 :=
  box27031_10_gram437_run0_eq

def box27031_10_gram437 : Tree 12 := .close 7 0x3240429792a1a240a140a974a470
private theorem box27031_10_gram437_checked : box27031_10_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram436_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram437_run (by decide +kernel)

private def box27031_10_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram436_right.bind (run row27031Orientation.signs 8 0x504154a050a4a451a0515421a140a120))).map Grid.toRows)
private def box27031_10_gram438_run0 : Option (Grid 12) := box27031_10_gram438_run0Rows.map Grid.ofRows
private theorem box27031_10_gram438_run0_eq : (box27031_10_gram436_right.bind (run row27031Orientation.signs 8 0x504154a050a4a451a0515421a140a120)) = box27031_10_gram438_run0 := by decide +kernel

private theorem box27031_10_gram438_run : box27031_10_gram436_right.bind (run row27031Orientation.signs 8 0x504154a050a4a451a0515421a140a120) = box27031_10_gram438_run0 :=
  box27031_10_gram438_run0_eq

def box27031_10_gram438 : Tree 12 := .close 8 0x504154a050a4a451a0515421a140a120
private theorem box27031_10_gram438_checked : box27031_10_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram436_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram438_run (by decide +kernel)

def box27031_10_gram436 : Tree 12 := .split 24 0x42979274a451523142312130a12032105471502171302130732032109174213032102130a47032707340714071307320 0 10 (50044256065723) box27031_10_gram437 box27031_10_gram438
private theorem box27031_10_gram436_checked : box27031_10_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram435_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram436_run box27031_10_gram436_left_eq box27031_10_gram436_right_eq box27031_10_gram437_checked box27031_10_gram438_checked

private def box27031_10_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram435_right.bind (run row27031Orientation.signs 4 0x9341917442707140))).map Grid.toRows)
private def box27031_10_gram439_run0 : Option (Grid 12) := box27031_10_gram439_run0Rows.map Grid.ofRows
private theorem box27031_10_gram439_run0_eq : (box27031_10_gram435_right.bind (run row27031Orientation.signs 4 0x9341917442707140)) = box27031_10_gram439_run0 := by decide +kernel

private theorem box27031_10_gram439_run : box27031_10_gram435_right.bind (run row27031Orientation.signs 4 0x9341917442707140) = box27031_10_gram439_run0 :=
  box27031_10_gram439_run0_eq

private def box27031_10_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram439_run0 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram439_left : Option (Grid 12) := box27031_10_gram439_leftRows.map Grid.ofRows
private theorem box27031_10_gram439_left_eq : splitChild? row27031Orientation.signs box27031_10_gram439_run0 0 0 0 10 (50044256065723) false = box27031_10_gram439_left := by decide +kernel

private def box27031_10_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram439_run0 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram439_right : Option (Grid 12) := box27031_10_gram439_rightRows.map Grid.ofRows
private theorem box27031_10_gram439_right_eq : splitChild? row27031Orientation.signs box27031_10_gram439_run0 0 0 0 10 (50044256065723) true = box27031_10_gram439_right := by decide +kernel

private def box27031_10_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram439_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram440_run0 : Option (Grid 12) := box27031_10_gram440_run0Rows.map Grid.ofRows
private theorem box27031_10_gram440_run0_eq : (box27031_10_gram439_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram440_run0 := by decide +kernel

private theorem box27031_10_gram440_run : box27031_10_gram439_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram440_run0 :=
  box27031_10_gram440_run0_eq

private def box27031_10_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram440_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram440_left : Option (Grid 12) := box27031_10_gram440_leftRows.map Grid.ofRows
private theorem box27031_10_gram440_left_eq : splitChild? row27031Orientation.signs box27031_10_gram440_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram440_left := by decide +kernel

private def box27031_10_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram440_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram440_right : Option (Grid 12) := box27031_10_gram440_rightRows.map Grid.ofRows
private theorem box27031_10_gram440_right_eq : splitChild? row27031Orientation.signs box27031_10_gram440_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram440_right := by decide +kernel

private def box27031_10_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram440_left.bind (run row27031Orientation.signs 10 0x7094907490439072934192a7a9749174a4707140))).map Grid.toRows)
private def box27031_10_gram441_run0 : Option (Grid 12) := box27031_10_gram441_run0Rows.map Grid.ofRows
private theorem box27031_10_gram441_run0_eq : (box27031_10_gram440_left.bind (run row27031Orientation.signs 10 0x7094907490439072934192a7a9749174a4707140)) = box27031_10_gram441_run0 := by decide +kernel

private theorem box27031_10_gram441_run : box27031_10_gram440_left.bind (run row27031Orientation.signs 10 0x7094907490439072934192a7a9749174a4707140) = box27031_10_gram441_run0 :=
  box27031_10_gram441_run0_eq

def box27031_10_gram441 : Tree 12 := .close 10 0x7094907490439072934192a7a9749174a4707140
private theorem box27031_10_gram441_checked : box27031_10_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram440_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram441_run (by decide +kernel)

private def box27031_10_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram440_right.bind (run row27031Orientation.signs 13 0x9074907292a190a1a140213090a7a9749174a470327073407140))).map Grid.toRows)
private def box27031_10_gram442_run0 : Option (Grid 12) := box27031_10_gram442_run0Rows.map Grid.ofRows
private theorem box27031_10_gram442_run0_eq : (box27031_10_gram440_right.bind (run row27031Orientation.signs 13 0x9074907292a190a1a140213090a7a9749174a470327073407140)) = box27031_10_gram442_run0 := by decide +kernel

private theorem box27031_10_gram442_run : box27031_10_gram440_right.bind (run row27031Orientation.signs 13 0x9074907292a190a1a140213090a7a9749174a470327073407140) = box27031_10_gram442_run0 :=
  box27031_10_gram442_run0_eq

def box27031_10_gram442 : Tree 12 := .close 13 0x9074907292a190a1a140213090a7a9749174a470327073407140
private theorem box27031_10_gram442_checked : box27031_10_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram442_run (by decide +kernel)

def box27031_10_gram440 : Tree 12 := .split 1 0xa270 4 7 (-93197953583197) box27031_10_gram441 box27031_10_gram442
private theorem box27031_10_gram440_checked : box27031_10_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram439_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram440_run box27031_10_gram440_left_eq box27031_10_gram440_right_eq box27031_10_gram441_checked box27031_10_gram442_checked

private def box27031_10_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram439_right.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_10_gram443_run0 : Option (Grid 12) := box27031_10_gram443_run0Rows.map Grid.ofRows
private theorem box27031_10_gram443_run0_eq : (box27031_10_gram439_right.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_10_gram443_run0 := by decide +kernel

private theorem box27031_10_gram443_run : box27031_10_gram439_right.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_10_gram443_run0 :=
  box27031_10_gram443_run0_eq

private def box27031_10_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram443_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram443_left : Option (Grid 12) := box27031_10_gram443_leftRows.map Grid.ofRows
private theorem box27031_10_gram443_left_eq : splitChild? row27031Orientation.signs box27031_10_gram443_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram443_left := by decide +kernel

private def box27031_10_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram443_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram443_right : Option (Grid 12) := box27031_10_gram443_rightRows.map Grid.ofRows
private theorem box27031_10_gram443_right_eq : splitChild? row27031Orientation.signs box27031_10_gram443_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram443_right := by decide +kernel

private def box27031_10_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram443_left.bind (run row27031Orientation.signs 9 0x90749072903192a790a7a9749174a4707140))).map Grid.toRows)
private def box27031_10_gram444_run0 : Option (Grid 12) := box27031_10_gram444_run0Rows.map Grid.ofRows
private theorem box27031_10_gram444_run0_eq : (box27031_10_gram443_left.bind (run row27031Orientation.signs 9 0x90749072903192a790a7a9749174a4707140)) = box27031_10_gram444_run0 := by decide +kernel

private theorem box27031_10_gram444_run : box27031_10_gram443_left.bind (run row27031Orientation.signs 9 0x90749072903192a790a7a9749174a4707140) = box27031_10_gram444_run0 :=
  box27031_10_gram444_run0_eq

def box27031_10_gram444 : Tree 12 := .close 9 0x90749072903192a790a7a9749174a4707140
private theorem box27031_10_gram444_checked : box27031_10_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram443_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram444_run (by decide +kernel)

private def box27031_10_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram443_right.bind (run row27031Orientation.signs 18 0x90749072704292a190a1a1402140213090a74297a9749274917442a0a470427032707340))).map Grid.toRows)
private def box27031_10_gram445_run0 : Option (Grid 12) := box27031_10_gram445_run0Rows.map Grid.ofRows
private theorem box27031_10_gram445_run0_eq : (box27031_10_gram443_right.bind (run row27031Orientation.signs 18 0x90749072704292a190a1a1402140213090a74297a9749274917442a0a470427032707340)) = box27031_10_gram445_run0 := by decide +kernel

private theorem box27031_10_gram445_run : box27031_10_gram443_right.bind (run row27031Orientation.signs 18 0x90749072704292a190a1a1402140213090a74297a9749274917442a0a470427032707340) = box27031_10_gram445_run0 :=
  box27031_10_gram445_run0_eq

def box27031_10_gram445 : Tree 12 := .close 18 0x90749072704292a190a1a1402140213090a74297a9749274917442a0a470427032707340
private theorem box27031_10_gram445_checked : box27031_10_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram443_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram445_run (by decide +kernel)

def box27031_10_gram443 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-93197953583197) box27031_10_gram444 box27031_10_gram445
private theorem box27031_10_gram443_checked : box27031_10_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram439_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram443_run box27031_10_gram443_left_eq box27031_10_gram443_right_eq box27031_10_gram444_checked box27031_10_gram445_checked

def box27031_10_gram439 : Tree 12 := .split 4 0x9341917442707140 0 10 (50044256065723) box27031_10_gram440 box27031_10_gram443
private theorem box27031_10_gram439_checked : box27031_10_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram435_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram439_run box27031_10_gram439_left_eq box27031_10_gram439_right_eq box27031_10_gram440_checked box27031_10_gram443_checked

def box27031_10_gram435 : Tree 12 := .split 2 0x73417140 0 7 (57522446550234) box27031_10_gram436 box27031_10_gram439
private theorem box27031_10_gram435_checked : box27031_10_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram434_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram435_run box27031_10_gram435_left_eq box27031_10_gram435_right_eq box27031_10_gram436_checked box27031_10_gram439_checked

private def box27031_10_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram434_right.bind (run row27031Orientation.signs 24 0x914393419031213032109143934121309143934191439341914393419143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_10_gram446_run0 : Option (Grid 12) := box27031_10_gram446_run0Rows.map Grid.ofRows
private theorem box27031_10_gram446_run0_eq : (box27031_10_gram434_right.bind (run row27031Orientation.signs 24 0x914393419031213032109143934121309143934191439341914393419143904393419143934132707340917473417140)) = box27031_10_gram446_run0 := by decide +kernel

private theorem box27031_10_gram446_run : box27031_10_gram434_right.bind (run row27031Orientation.signs 24 0x914393419031213032109143934121309143934191439341914393419143904393419143934132707340917473417140) = box27031_10_gram446_run0 :=
  box27031_10_gram446_run0_eq

private def box27031_10_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram446_run0 0 0 0 7 (57522446550234) false).map Grid.toRows)
private def box27031_10_gram446_left : Option (Grid 12) := box27031_10_gram446_leftRows.map Grid.ofRows
private theorem box27031_10_gram446_left_eq : splitChild? row27031Orientation.signs box27031_10_gram446_run0 0 0 0 7 (57522446550234) false = box27031_10_gram446_left := by decide +kernel

private def box27031_10_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram446_run0 0 0 0 7 (57522446550234) true).map Grid.toRows)
private def box27031_10_gram446_right : Option (Grid 12) := box27031_10_gram446_rightRows.map Grid.ofRows
private theorem box27031_10_gram446_right_eq : splitChild? row27031Orientation.signs box27031_10_gram446_run0 0 0 0 7 (57522446550234) true = box27031_10_gram446_right := by decide +kernel

private def box27031_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram446_left.bind (run row27031Orientation.signs 10 0x3194917493729231327073407140743073203210))).map Grid.toRows)
private def box27031_10_gram447_run0 : Option (Grid 12) := box27031_10_gram447_run0Rows.map Grid.ofRows
private theorem box27031_10_gram447_run0_eq : (box27031_10_gram446_left.bind (run row27031Orientation.signs 10 0x3194917493729231327073407140743073203210)) = box27031_10_gram447_run0 := by decide +kernel

private theorem box27031_10_gram447_run : box27031_10_gram446_left.bind (run row27031Orientation.signs 10 0x3194917493729231327073407140743073203210) = box27031_10_gram447_run0 :=
  box27031_10_gram447_run0_eq

def box27031_10_gram447 : Tree 12 := .close 10 0x3194917493729231327073407140743073203210
private theorem box27031_10_gram447_checked : box27031_10_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram446_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram447_run (by decide +kernel)

private def box27031_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram446_right.bind (run row27031Orientation.signs 7 0x9143934191409130907290419231))).map Grid.toRows)
private def box27031_10_gram448_run0 : Option (Grid 12) := box27031_10_gram448_run0Rows.map Grid.ofRows
private theorem box27031_10_gram448_run0_eq : (box27031_10_gram446_right.bind (run row27031Orientation.signs 7 0x9143934191409130907290419231)) = box27031_10_gram448_run0 := by decide +kernel

private theorem box27031_10_gram448_run : box27031_10_gram446_right.bind (run row27031Orientation.signs 7 0x9143934191409130907290419231) = box27031_10_gram448_run0 :=
  box27031_10_gram448_run0_eq

def box27031_10_gram448 : Tree 12 := .close 7 0x9143934191409130907290419231
private theorem box27031_10_gram448_checked : box27031_10_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram446_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram448_run (by decide +kernel)

def box27031_10_gram446 : Tree 12 := .split 24 0x914393419031213032109143934121309143934191439341914393419143904393419143934132707340917473417140 0 7 (57522446550234) box27031_10_gram447 box27031_10_gram448
private theorem box27031_10_gram446_checked : box27031_10_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram434_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram446_run box27031_10_gram446_left_eq box27031_10_gram446_right_eq box27031_10_gram447_checked box27031_10_gram448_checked

def box27031_10_gram434 : Tree 12 := .split 4 0x7120213032a0a430 4 7 (-70267208676881) box27031_10_gram435 box27031_10_gram446
private theorem box27031_10_gram434_checked : box27031_10_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram430_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram434_run box27031_10_gram434_left_eq box27031_10_gram434_right_eq box27031_10_gram435_checked box27031_10_gram446_checked

def box27031_10_gram430 : Tree 12 := .split 0 0x0 0 10 (26599171140223) box27031_10_gram431 box27031_10_gram434
private theorem box27031_10_gram430_checked : box27031_10_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram429_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram430_run box27031_10_gram430_left_eq box27031_10_gram430_right_eq box27031_10_gram431_checked box27031_10_gram434_checked

private theorem box27031_10_gram449_run : box27031_10_gram429_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram429_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram429_right

private def box27031_10_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram429_right 0 0 0 10 (26599171140223) false).map Grid.toRows)
private def box27031_10_gram449_left : Option (Grid 12) := box27031_10_gram449_leftRows.map Grid.ofRows
private theorem box27031_10_gram449_left_eq : splitChild? row27031Orientation.signs box27031_10_gram429_right 0 0 0 10 (26599171140223) false = box27031_10_gram449_left := by decide +kernel

private def box27031_10_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram429_right 0 0 0 10 (26599171140223) true).map Grid.toRows)
private def box27031_10_gram449_right : Option (Grid 12) := box27031_10_gram449_rightRows.map Grid.ofRows
private theorem box27031_10_gram449_right_eq : splitChild? row27031Orientation.signs box27031_10_gram429_right 0 0 0 10 (26599171140223) true = box27031_10_gram449_right := by decide +kernel

private def box27031_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram449_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410))).map Grid.toRows)
private def box27031_10_gram450_run0 : Option (Grid 12) := box27031_10_gram450_run0Rows.map Grid.ofRows
private theorem box27031_10_gram450_run0_eq : (box27031_10_gram449_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410)) = box27031_10_gram450_run0 := by decide +kernel

private theorem box27031_10_gram450_run : box27031_10_gram449_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410) = box27031_10_gram450_run0 :=
  box27031_10_gram450_run0_eq

private def box27031_10_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram450_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram450_left : Option (Grid 12) := box27031_10_gram450_leftRows.map Grid.ofRows
private theorem box27031_10_gram450_left_eq : splitChild? row27031Orientation.signs box27031_10_gram450_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram450_left := by decide +kernel

private def box27031_10_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram450_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram450_right : Option (Grid 12) := box27031_10_gram450_rightRows.map Grid.ofRows
private theorem box27031_10_gram450_right_eq : splitChild? row27031Orientation.signs box27031_10_gram450_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram450_right := by decide +kernel

private def box27031_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram450_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_10_gram451_run0 : Option (Grid 12) := box27031_10_gram451_run0Rows.map Grid.ofRows
private theorem box27031_10_gram451_run0_eq : (box27031_10_gram450_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_10_gram451_run0 := by decide +kernel

private theorem box27031_10_gram451_run : box27031_10_gram450_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_10_gram451_run0 :=
  box27031_10_gram451_run0_eq

private def box27031_10_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram451_run0 0 0 0 7 (123144980117974) false).map Grid.toRows)
private def box27031_10_gram451_left : Option (Grid 12) := box27031_10_gram451_leftRows.map Grid.ofRows
private theorem box27031_10_gram451_left_eq : splitChild? row27031Orientation.signs box27031_10_gram451_run0 0 0 0 7 (123144980117974) false = box27031_10_gram451_left := by decide +kernel

private def box27031_10_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram451_run0 0 0 0 7 (123144980117974) true).map Grid.toRows)
private def box27031_10_gram451_right : Option (Grid 12) := box27031_10_gram451_rightRows.map Grid.ofRows
private theorem box27031_10_gram451_right_eq : splitChild? row27031Orientation.signs box27031_10_gram451_run0 0 0 0 7 (123144980117974) true = box27031_10_gram451_right := by decide +kernel

private def box27031_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram451_left.bind (run row27031Orientation.signs 6 0x80a3a3409174a47071407130))).map Grid.toRows)
private def box27031_10_gram452_run0 : Option (Grid 12) := box27031_10_gram452_run0Rows.map Grid.ofRows
private theorem box27031_10_gram452_run0_eq : (box27031_10_gram451_left.bind (run row27031Orientation.signs 6 0x80a3a3409174a47071407130)) = box27031_10_gram452_run0 := by decide +kernel

private theorem box27031_10_gram452_run : box27031_10_gram451_left.bind (run row27031Orientation.signs 6 0x80a3a3409174a47071407130) = box27031_10_gram452_run0 :=
  box27031_10_gram452_run0_eq

private def box27031_10_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram452_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram452_left : Option (Grid 12) := box27031_10_gram452_leftRows.map Grid.ofRows
private theorem box27031_10_gram452_left_eq : splitChild? row27031Orientation.signs box27031_10_gram452_run0 0 0 0 10 (3154086214723) false = box27031_10_gram452_left := by decide +kernel

private def box27031_10_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram452_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram452_right : Option (Grid 12) := box27031_10_gram452_rightRows.map Grid.ofRows
private theorem box27031_10_gram452_right_eq : splitChild? row27031Orientation.signs box27031_10_gram452_run0 0 0 0 10 (3154086214723) true = box27031_10_gram452_right := by decide +kernel

private def box27031_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram452_left.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a480a470214074204297804392a1a97184a042a021a0a470a270a140))).map Grid.toRows)
private def box27031_10_gram453_run0 : Option (Grid 12) := box27031_10_gram453_run0Rows.map Grid.ofRows
private theorem box27031_10_gram453_run0_eq : (box27031_10_gram452_left.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a480a470214074204297804392a1a97184a042a021a0a470a270a140)) = box27031_10_gram453_run0 := by decide +kernel

private theorem box27031_10_gram453_run : box27031_10_gram452_left.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a480a470214074204297804392a1a97184a042a021a0a470a270a140) = box27031_10_gram453_run0 :=
  box27031_10_gram453_run0_eq

def box27031_10_gram453 : Tree 12 := .close 19 0xa094a9749074907292a1a480a470214074204297804392a1a97184a042a021a0a470a270a140
private theorem box27031_10_gram453_checked : box27031_10_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram453_run (by decide +kernel)

private def box27031_10_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram452_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram454_run0 : Option (Grid 12) := box27031_10_gram454_run0Rows.map Grid.ofRows
private theorem box27031_10_gram454_run0_eq : (box27031_10_gram452_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram454_run0 := by decide +kernel

private theorem box27031_10_gram454_run : box27031_10_gram452_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram454_run0 :=
  box27031_10_gram454_run0_eq

private def box27031_10_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram454_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram454_left : Option (Grid 12) := box27031_10_gram454_leftRows.map Grid.ofRows
private theorem box27031_10_gram454_left_eq : splitChild? row27031Orientation.signs box27031_10_gram454_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram454_left := by decide +kernel

private def box27031_10_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram454_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram454_right : Option (Grid 12) := box27031_10_gram454_rightRows.map Grid.ofRows
private theorem box27031_10_gram454_right_eq : splitChild? row27031Orientation.signs box27031_10_gram454_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram454_right := by decide +kernel

private def box27031_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram454_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340))).map Grid.toRows)
private def box27031_10_gram455_run0 : Option (Grid 12) := box27031_10_gram455_run0Rows.map Grid.ofRows
private theorem box27031_10_gram455_run0_eq : (box27031_10_gram454_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340)) = box27031_10_gram455_run0 := by decide +kernel

private theorem box27031_10_gram455_run : box27031_10_gram454_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340) = box27031_10_gram455_run0 :=
  box27031_10_gram455_run0_eq

def box27031_10_gram455 : Tree 12 := .close 10 0x90749072903192a790a7a97493749174a4707340
private theorem box27031_10_gram455_checked : box27031_10_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram454_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram455_run (by decide +kernel)

private def box27031_10_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram454_right.bind (run row27031Orientation.signs 4 0x74204297927442a0))).map Grid.toRows)
private def box27031_10_gram456_run0 : Option (Grid 12) := box27031_10_gram456_run0Rows.map Grid.ofRows
private theorem box27031_10_gram456_run0_eq : (box27031_10_gram454_right.bind (run row27031Orientation.signs 4 0x74204297927442a0)) = box27031_10_gram456_run0 := by decide +kernel

private theorem box27031_10_gram456_run : box27031_10_gram454_right.bind (run row27031Orientation.signs 4 0x74204297927442a0) = box27031_10_gram456_run0 :=
  box27031_10_gram456_run0_eq

def box27031_10_gram456 : Tree 12 := .close 4 0x74204297927442a0
private theorem box27031_10_gram456_checked : box27031_10_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram454_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram456_run (by decide +kernel)

def box27031_10_gram454 : Tree 12 := .split 1 0xa270 4 7 (-93197953583197) box27031_10_gram455 box27031_10_gram456
private theorem box27031_10_gram454_checked : box27031_10_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram452_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram454_run box27031_10_gram454_left_eq box27031_10_gram454_right_eq box27031_10_gram455_checked box27031_10_gram456_checked

def box27031_10_gram452 : Tree 12 := .split 6 0x80a3a3409174a47071407130 0 10 (3154086214723) box27031_10_gram453 box27031_10_gram454
private theorem box27031_10_gram452_checked : box27031_10_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram451_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram452_run box27031_10_gram452_left_eq box27031_10_gram452_right_eq box27031_10_gram453_checked box27031_10_gram454_checked

private def box27031_10_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram451_right.bind (run row27031Orientation.signs 13 0x42a0a470a27042303270734070a273417140713073a0a2707340))).map Grid.toRows)
private def box27031_10_gram457_run0 : Option (Grid 12) := box27031_10_gram457_run0Rows.map Grid.ofRows
private theorem box27031_10_gram457_run0_eq : (box27031_10_gram451_right.bind (run row27031Orientation.signs 13 0x42a0a470a27042303270734070a273417140713073a0a2707340)) = box27031_10_gram457_run0 := by decide +kernel

private theorem box27031_10_gram457_run : box27031_10_gram451_right.bind (run row27031Orientation.signs 13 0x42a0a470a27042303270734070a273417140713073a0a2707340) = box27031_10_gram457_run0 :=
  box27031_10_gram457_run0_eq

private def box27031_10_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram457_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram457_left : Option (Grid 12) := box27031_10_gram457_leftRows.map Grid.ofRows
private theorem box27031_10_gram457_left_eq : splitChild? row27031Orientation.signs box27031_10_gram457_run0 0 0 0 10 (3154086214723) false = box27031_10_gram457_left := by decide +kernel

private def box27031_10_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram457_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram457_right : Option (Grid 12) := box27031_10_gram457_rightRows.map Grid.ofRows
private theorem box27031_10_gram457_right_eq : splitChild? row27031Orientation.signs box27031_10_gram457_run0 0 0 0 10 (3154086214723) true = box27031_10_gram457_right := by decide +kernel

private def box27031_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram457_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram458_run0 : Option (Grid 12) := box27031_10_gram458_run0Rows.map Grid.ofRows
private theorem box27031_10_gram458_run0_eq : (box27031_10_gram457_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram458_run0 := by decide +kernel

private theorem box27031_10_gram458_run : box27031_10_gram457_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram458_run0 :=
  box27031_10_gram458_run0_eq

private def box27031_10_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram458_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram458_left : Option (Grid 12) := box27031_10_gram458_leftRows.map Grid.ofRows
private theorem box27031_10_gram458_left_eq : splitChild? row27031Orientation.signs box27031_10_gram458_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram458_left := by decide +kernel

private def box27031_10_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram458_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram458_right : Option (Grid 12) := box27031_10_gram458_rightRows.map Grid.ofRows
private theorem box27031_10_gram458_right_eq : splitChild? row27031Orientation.signs box27031_10_gram458_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram458_right := by decide +kernel

private def box27031_10_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram458_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_10_gram459_run0 : Option (Grid 12) := box27031_10_gram459_run0Rows.map Grid.ofRows
private theorem box27031_10_gram459_run0_eq : (box27031_10_gram458_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_10_gram459_run0 := by decide +kernel

private theorem box27031_10_gram459_run : box27031_10_gram458_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_10_gram459_run0 :=
  box27031_10_gram459_run0_eq

def box27031_10_gram459 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_10_gram459_checked : box27031_10_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram458_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram459_run (by decide +kernel)

private def box27031_10_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram458_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_10_gram460_run0 : Option (Grid 12) := box27031_10_gram460_run0Rows.map Grid.ofRows
private theorem box27031_10_gram460_run0_eq : (box27031_10_gram458_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_10_gram460_run0 := by decide +kernel

private theorem box27031_10_gram460_run : box27031_10_gram458_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_10_gram460_run0 :=
  box27031_10_gram460_run0_eq

def box27031_10_gram460 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_10_gram460_checked : box27031_10_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram458_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram460_run (by decide +kernel)

def box27031_10_gram458 : Tree 12 := .split 1 0xa270 4 7 (-93197953583197) box27031_10_gram459 box27031_10_gram460
private theorem box27031_10_gram458_checked : box27031_10_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram457_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram458_run box27031_10_gram458_left_eq box27031_10_gram458_right_eq box27031_10_gram459_checked box27031_10_gram460_checked

private def box27031_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram457_right.bind (run row27031Orientation.signs 13 0x74204297927442704297927470a242979274a270427070a2a270))).map Grid.toRows)
private def box27031_10_gram461_run0 : Option (Grid 12) := box27031_10_gram461_run0Rows.map Grid.ofRows
private theorem box27031_10_gram461_run0_eq : (box27031_10_gram457_right.bind (run row27031Orientation.signs 13 0x74204297927442704297927470a242979274a270427070a2a270)) = box27031_10_gram461_run0 := by decide +kernel

private theorem box27031_10_gram461_run : box27031_10_gram457_right.bind (run row27031Orientation.signs 13 0x74204297927442704297927470a242979274a270427070a2a270) = box27031_10_gram461_run0 :=
  box27031_10_gram461_run0_eq

def box27031_10_gram461 : Tree 12 := .close 13 0x74204297927442704297927470a242979274a270427070a2a270
private theorem box27031_10_gram461_checked : box27031_10_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram457_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram461_run (by decide +kernel)

def box27031_10_gram457 : Tree 12 := .split 13 0x42a0a470a27042303270734070a273417140713073a0a2707340 0 10 (3154086214723) box27031_10_gram458 box27031_10_gram461
private theorem box27031_10_gram457_checked : box27031_10_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram451_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram457_run box27031_10_gram457_left_eq box27031_10_gram457_right_eq box27031_10_gram458_checked box27031_10_gram461_checked

def box27031_10_gram451 : Tree 12 := .split 1 0x4297 0 7 (123144980117974) box27031_10_gram452 box27031_10_gram457
private theorem box27031_10_gram451_checked : box27031_10_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram450_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram451_run box27031_10_gram451_left_eq box27031_10_gram451_right_eq box27031_10_gram452_checked box27031_10_gram457_checked

private def box27031_10_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram450_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_10_gram462_run0 : Option (Grid 12) := box27031_10_gram462_run0Rows.map Grid.ofRows
private theorem box27031_10_gram462_run0_eq : (box27031_10_gram450_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_10_gram462_run0 := by decide +kernel

private theorem box27031_10_gram462_run : box27031_10_gram450_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_10_gram462_run0 :=
  box27031_10_gram462_run0_eq

private def box27031_10_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram462_run0 0 0 0 7 (123144980117974) false).map Grid.toRows)
private def box27031_10_gram462_left : Option (Grid 12) := box27031_10_gram462_leftRows.map Grid.ofRows
private theorem box27031_10_gram462_left_eq : splitChild? row27031Orientation.signs box27031_10_gram462_run0 0 0 0 7 (123144980117974) false = box27031_10_gram462_left := by decide +kernel

private def box27031_10_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram462_run0 0 0 0 7 (123144980117974) true).map Grid.toRows)
private def box27031_10_gram462_right : Option (Grid 12) := box27031_10_gram462_rightRows.map Grid.ofRows
private theorem box27031_10_gram462_right_eq : splitChild? row27031Orientation.signs box27031_10_gram462_run0 0 0 0 7 (123144980117974) true = box27031_10_gram462_right := by decide +kernel

private def box27031_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram462_left.bind (run row27031Orientation.signs 32 0x74a0a480742042979274a074804384a074a042a0a480804384a0a480a483804384a084708740a340807387a0807387a0a470a4308073a37073407341a27071407130))).map Grid.toRows)
private def box27031_10_gram463_run0 : Option (Grid 12) := box27031_10_gram463_run0Rows.map Grid.ofRows
private theorem box27031_10_gram463_run0_eq : (box27031_10_gram462_left.bind (run row27031Orientation.signs 32 0x74a0a480742042979274a074804384a074a042a0a480804384a0a480a483804384a084708740a340807387a0807387a0a470a4308073a37073407341a27071407130)) = box27031_10_gram463_run0 := by decide +kernel

private def box27031_10_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram463_run0.bind (run row27031Orientation.signs 1 0x74a0))).map Grid.toRows)
private def box27031_10_gram463_run32 : Option (Grid 12) := box27031_10_gram463_run32Rows.map Grid.ofRows
private theorem box27031_10_gram463_run32_eq : (box27031_10_gram463_run0.bind (run row27031Orientation.signs 1 0x74a0)) = box27031_10_gram463_run32 := by decide +kernel

private theorem box27031_10_gram463_run : box27031_10_gram462_left.bind (run row27031Orientation.signs 33 0x74a0a480742042979274a074804384a074a042a0a480804384a0a480a483804384a084708740a340807387a0807387a0a470a4308073a37073407341a27071407130) = box27031_10_gram463_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0x74a0a480742042979274a074804384a074a042a0a480804384a0a480a483804384a084708740a340807387a0807387a0a470a4308073a37073407341a27071407130 box27031_10_gram463_run0_eq (box27031_10_gram463_run32_eq)

def box27031_10_gram463 : Tree 12 := .close 33 0x74a0a480742042979274a074804384a074a042a0a480804384a0a480a483804384a084708740a340807387a0807387a0a470a4308073a37073407341a27071407130
private theorem box27031_10_gram463_checked : box27031_10_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram462_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram463_run (by decide +kernel)

private def box27031_10_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram462_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320))).map Grid.toRows)
private def box27031_10_gram464_run0 : Option (Grid 12) := box27031_10_gram464_run0Rows.map Grid.ofRows
private theorem box27031_10_gram464_run0_eq : (box27031_10_gram462_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320)) = box27031_10_gram464_run0 := by decide +kernel

private theorem box27031_10_gram464_run : box27031_10_gram462_right.bind (run row27031Orientation.signs 8 0x42303270734090747341714071307320) = box27031_10_gram464_run0 :=
  box27031_10_gram464_run0_eq

private def box27031_10_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram464_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram464_left : Option (Grid 12) := box27031_10_gram464_leftRows.map Grid.ofRows
private theorem box27031_10_gram464_left_eq : splitChild? row27031Orientation.signs box27031_10_gram464_run0 0 0 0 10 (3154086214723) false = box27031_10_gram464_left := by decide +kernel

private def box27031_10_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram464_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram464_right : Option (Grid 12) := box27031_10_gram464_rightRows.map Grid.ofRows
private theorem box27031_10_gram464_right_eq : splitChild? row27031Orientation.signs box27031_10_gram464_run0 0 0 0 10 (3154086214723) true = box27031_10_gram464_right := by decide +kernel

private def box27031_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram464_left.bind (run row27031Orientation.signs 32 0x109491439072928193419041918098409143814380439072934198a084a0a94092748043917284a082a042a021a0a480a180a140927491748043907284a0a4704270a430927480a370a2847142a0a370a270a410))).map Grid.toRows)
private def box27031_10_gram465_run0 : Option (Grid 12) := box27031_10_gram465_run0Rows.map Grid.ofRows
private theorem box27031_10_gram465_run0_eq : (box27031_10_gram464_left.bind (run row27031Orientation.signs 32 0x109491439072928193419041918098409143814380439072934198a084a0a94092748043917284a082a042a021a0a480a180a140927491748043907284a0a4704270a430927480a370a2847142a0a370a270a410)) = box27031_10_gram465_run0 := by decide +kernel

private def box27031_10_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram465_run0.bind (run row27031Orientation.signs 10 0x1094914390729281934190419180984091438143))).map Grid.toRows)
private def box27031_10_gram465_run32 : Option (Grid 12) := box27031_10_gram465_run32Rows.map Grid.ofRows
private theorem box27031_10_gram465_run32_eq : (box27031_10_gram465_run0.bind (run row27031Orientation.signs 10 0x1094914390729281934190419180984091438143)) = box27031_10_gram465_run32 := by decide +kernel

private theorem box27031_10_gram465_run : box27031_10_gram464_left.bind (run row27031Orientation.signs 42 0x109491439072928193419041918098409143814380439072934198a084a0a94092748043917284a082a042a021a0a480a180a140927491748043907284a0a4704270a430927480a370a2847142a0a370a270a410) = box27031_10_gram465_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0x109491439072928193419041918098409143814380439072934198a084a0a94092748043917284a082a042a021a0a480a180a140927491748043907284a0a4704270a430927480a370a2847142a0a370a270a410 box27031_10_gram465_run0_eq (box27031_10_gram465_run32_eq)

def box27031_10_gram465 : Tree 12 := .close 42 0x109491439072928193419041918098409143814380439072934198a084a0a94092748043917284a082a042a021a0a480a180a140927491748043907284a0a4704270a430927480a370a2847142a0a370a270a410
private theorem box27031_10_gram465_checked : box27031_10_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram464_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram465_run (by decide +kernel)

private def box27031_10_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram464_right.bind (run row27031Orientation.signs 32 0x931091439172907293419041923190319130914390729341903191439172934121a0a180a140927491438043917284a021a0a470a270427032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430))).map Grid.toRows)
private def box27031_10_gram466_run0 : Option (Grid 12) := box27031_10_gram466_run0Rows.map Grid.ofRows
private theorem box27031_10_gram466_run0_eq : (box27031_10_gram464_right.bind (run row27031Orientation.signs 32 0x931091439172907293419041923190319130914390729341903191439172934121a0a180a140927491438043917284a021a0a470a270427032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430)) = box27031_10_gram466_run0 := by decide +kernel

private def box27031_10_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram466_run0.bind (run row27031Orientation.signs 14 0x93109143917290729341904192319031913091439072934190319143))).map Grid.toRows)
private def box27031_10_gram466_run32 : Option (Grid 12) := box27031_10_gram466_run32Rows.map Grid.ofRows
private theorem box27031_10_gram466_run32_eq : (box27031_10_gram466_run0.bind (run row27031Orientation.signs 14 0x93109143917290729341904192319031913091439072934190319143)) = box27031_10_gram466_run32 := by decide +kernel

private theorem box27031_10_gram466_run : box27031_10_gram464_right.bind (run row27031Orientation.signs 46 0x931091439172907293419041923190319130914390729341903191439172934121a0a180a140927491438043917284a021a0a470a270427032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430) = box27031_10_gram466_run32 :=
  run_from_eq row27031Orientation.signs 32 14 0x931091439172907293419041923190319130914390729341903191439172934121a0a180a140927491438043917284a021a0a470a270427032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430 box27031_10_gram466_run0_eq (box27031_10_gram466_run32_eq)

def box27031_10_gram466 : Tree 12 := .close 46 0x931091439172907293419041923190319130914390729341903191439172934121a0a180a140927491438043917284a021a0a470a270427032707340a140714093749274807370a28471a470a2704270734070a242a0a470a270a430
private theorem box27031_10_gram466_checked : box27031_10_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram464_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram466_run (by decide +kernel)

def box27031_10_gram464 : Tree 12 := .split 8 0x42303270734090747341714071307320 0 10 (3154086214723) box27031_10_gram465 box27031_10_gram466
private theorem box27031_10_gram464_checked : box27031_10_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram462_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram464_run box27031_10_gram464_left_eq box27031_10_gram464_right_eq box27031_10_gram465_checked box27031_10_gram466_checked

def box27031_10_gram462 : Tree 12 := .split 1 0x4297 0 7 (123144980117974) box27031_10_gram463 box27031_10_gram464
private theorem box27031_10_gram462_checked : box27031_10_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram450_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram462_run box27031_10_gram462_left_eq box27031_10_gram462_right_eq box27031_10_gram463_checked box27031_10_gram464_checked

def box27031_10_gram450 : Tree 12 := .split 5 0x734070a273a0a430a410 4 7 (-70267208676881) box27031_10_gram451 box27031_10_gram462
private theorem box27031_10_gram450_checked : box27031_10_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram449_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram450_run box27031_10_gram450_left_eq box27031_10_gram450_right_eq box27031_10_gram451_checked box27031_10_gram462_checked

private def box27031_10_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram449_right.bind (run row27031Orientation.signs 8 0x4231421032107130213070a273a032a0))).map Grid.toRows)
private def box27031_10_gram467_run0 : Option (Grid 12) := box27031_10_gram467_run0Rows.map Grid.ofRows
private theorem box27031_10_gram467_run0_eq : (box27031_10_gram449_right.bind (run row27031Orientation.signs 8 0x4231421032107130213070a273a032a0)) = box27031_10_gram467_run0 := by decide +kernel

private theorem box27031_10_gram467_run : box27031_10_gram449_right.bind (run row27031Orientation.signs 8 0x4231421032107130213070a273a032a0) = box27031_10_gram467_run0 :=
  box27031_10_gram467_run0_eq

private def box27031_10_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram467_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram467_left : Option (Grid 12) := box27031_10_gram467_leftRows.map Grid.ofRows
private theorem box27031_10_gram467_left_eq : splitChild? row27031Orientation.signs box27031_10_gram467_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram467_left := by decide +kernel

private def box27031_10_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram467_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram467_right : Option (Grid 12) := box27031_10_gram467_rightRows.map Grid.ofRows
private theorem box27031_10_gram467_right_eq : splitChild? row27031Orientation.signs box27031_10_gram467_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram467_right := by decide +kernel

private theorem box27031_10_gram468_run : box27031_10_gram467_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram467_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram467_left

private def box27031_10_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram467_left 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram468_left : Option (Grid 12) := box27031_10_gram468_leftRows.map Grid.ofRows
private theorem box27031_10_gram468_left_eq : splitChild? row27031Orientation.signs box27031_10_gram467_left 0 0 0 10 (50044256065723) false = box27031_10_gram468_left := by decide +kernel

private def box27031_10_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram467_left 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram468_right : Option (Grid 12) := box27031_10_gram468_rightRows.map Grid.ofRows
private theorem box27031_10_gram468_right_eq : splitChild? row27031Orientation.signs box27031_10_gram467_left 0 0 0 10 (50044256065723) true = box27031_10_gram468_right := by decide +kernel

private def box27031_10_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram468_left.bind (run row27031Orientation.signs 6 0xa27070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_10_gram469_run0 : Option (Grid 12) := box27031_10_gram469_run0Rows.map Grid.ofRows
private theorem box27031_10_gram469_run0_eq : (box27031_10_gram468_left.bind (run row27031Orientation.signs 6 0xa27070a2a27070a2a270a430)) = box27031_10_gram469_run0 := by decide +kernel

private theorem box27031_10_gram469_run : box27031_10_gram468_left.bind (run row27031Orientation.signs 6 0xa27070a2a27070a2a270a430) = box27031_10_gram469_run0 :=
  box27031_10_gram469_run0_eq

private def box27031_10_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram469_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram469_left : Option (Grid 12) := box27031_10_gram469_leftRows.map Grid.ofRows
private theorem box27031_10_gram469_left_eq : splitChild? row27031Orientation.signs box27031_10_gram469_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram469_left := by decide +kernel

private def box27031_10_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram469_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram469_right : Option (Grid 12) := box27031_10_gram469_rightRows.map Grid.ofRows
private theorem box27031_10_gram469_right_eq : splitChild? row27031Orientation.signs box27031_10_gram469_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram469_right := by decide +kernel

private def box27031_10_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram469_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_10_gram470_run0 : Option (Grid 12) := box27031_10_gram470_run0Rows.map Grid.ofRows
private theorem box27031_10_gram470_run0_eq : (box27031_10_gram469_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_10_gram470_run0 := by decide +kernel

private theorem box27031_10_gram470_run : box27031_10_gram469_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_10_gram470_run0 :=
  box27031_10_gram470_run0_eq

def box27031_10_gram470 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_10_gram470_checked : box27031_10_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram469_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram470_run (by decide +kernel)

private def box27031_10_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram469_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_10_gram471_run0 : Option (Grid 12) := box27031_10_gram471_run0Rows.map Grid.ofRows
private theorem box27031_10_gram471_run0_eq : (box27031_10_gram469_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_10_gram471_run0 := by decide +kernel

private theorem box27031_10_gram471_run : box27031_10_gram469_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_10_gram471_run0 :=
  box27031_10_gram471_run0_eq

def box27031_10_gram471 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_10_gram471_checked : box27031_10_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram469_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram471_run (by decide +kernel)

def box27031_10_gram469 : Tree 12 := .split 6 0xa27070a2a27070a2a270a430 4 7 (-93197953583197) box27031_10_gram470 box27031_10_gram471
private theorem box27031_10_gram469_checked : box27031_10_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram468_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram469_run box27031_10_gram469_left_eq box27031_10_gram469_right_eq box27031_10_gram470_checked box27031_10_gram471_checked

private def box27031_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram468_right.bind (run row27031Orientation.signs 30 0x429792a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a140a47070a2a430a230))).map Grid.toRows)
private def box27031_10_gram472_run0 : Option (Grid 12) := box27031_10_gram472_run0Rows.map Grid.ofRows
private theorem box27031_10_gram472_run0_eq : (box27031_10_gram468_right.bind (run row27031Orientation.signs 30 0x429792a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a140a47070a2a430a230)) = box27031_10_gram472_run0 := by decide +kernel

private theorem box27031_10_gram472_run : box27031_10_gram468_right.bind (run row27031Orientation.signs 30 0x429792a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a140a47070a2a430a230) = box27031_10_gram472_run0 :=
  box27031_10_gram472_run0_eq

private def box27031_10_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram472_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram472_left : Option (Grid 12) := box27031_10_gram472_leftRows.map Grid.ofRows
private theorem box27031_10_gram472_left_eq : splitChild? row27031Orientation.signs box27031_10_gram472_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram472_left := by decide +kernel

private def box27031_10_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram472_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram472_right : Option (Grid 12) := box27031_10_gram472_rightRows.map Grid.ofRows
private theorem box27031_10_gram472_right_eq : splitChild? row27031Orientation.signs box27031_10_gram472_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram472_right := by decide +kernel

private def box27031_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram472_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270))).map Grid.toRows)
private def box27031_10_gram473_run0 : Option (Grid 12) := box27031_10_gram473_run0Rows.map Grid.ofRows
private theorem box27031_10_gram473_run0_eq : (box27031_10_gram472_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270)) = box27031_10_gram473_run0 := by decide +kernel

private theorem box27031_10_gram473_run : box27031_10_gram472_left.bind (run row27031Orientation.signs 6 0x429792a4a9749274a4704270) = box27031_10_gram473_run0 :=
  box27031_10_gram473_run0_eq

def box27031_10_gram473 : Tree 12 := .close 6 0x429792a4a9749274a4704270
private theorem box27031_10_gram473_checked : box27031_10_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram472_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram473_run (by decide +kernel)

private def box27031_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram472_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_10_gram474_run0 : Option (Grid 12) := box27031_10_gram474_run0Rows.map Grid.ofRows
private theorem box27031_10_gram474_run0_eq : (box27031_10_gram472_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_10_gram474_run0 := by decide +kernel

private theorem box27031_10_gram474_run : box27031_10_gram472_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_10_gram474_run0 :=
  box27031_10_gram474_run0_eq

def box27031_10_gram474 : Tree 12 := .close 3 0x429792744270
private theorem box27031_10_gram474_checked : box27031_10_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram472_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram474_run (by decide +kernel)

def box27031_10_gram472 : Tree 12 := .split 30 0x429792a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a140a47070a2a430a230 4 7 (-93197953583197) box27031_10_gram473 box27031_10_gram474
private theorem box27031_10_gram472_checked : box27031_10_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram468_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram472_run box27031_10_gram472_left_eq box27031_10_gram472_right_eq box27031_10_gram473_checked box27031_10_gram474_checked

def box27031_10_gram468 : Tree 12 := .split 0 0x0 0 10 (50044256065723) box27031_10_gram469 box27031_10_gram472
private theorem box27031_10_gram468_checked : box27031_10_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram467_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram468_run box27031_10_gram468_left_eq box27031_10_gram468_right_eq box27031_10_gram469_checked box27031_10_gram472_checked

private theorem box27031_10_gram475_run : box27031_10_gram467_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram467_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram467_right

private def box27031_10_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram467_right 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram475_left : Option (Grid 12) := box27031_10_gram475_leftRows.map Grid.ofRows
private theorem box27031_10_gram475_left_eq : splitChild? row27031Orientation.signs box27031_10_gram467_right 0 0 0 10 (50044256065723) false = box27031_10_gram475_left := by decide +kernel

private def box27031_10_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram467_right 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram475_right : Option (Grid 12) := box27031_10_gram475_rightRows.map Grid.ofRows
private theorem box27031_10_gram475_right_eq : splitChild? row27031Orientation.signs box27031_10_gram467_right 0 0 0 10 (50044256065723) true = box27031_10_gram475_right := by decide +kernel

private def box27031_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram475_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270))).map Grid.toRows)
private def box27031_10_gram476_run0 : Option (Grid 12) := box27031_10_gram476_run0Rows.map Grid.ofRows
private theorem box27031_10_gram476_run0_eq : (box27031_10_gram475_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270)) = box27031_10_gram476_run0 := by decide +kernel

private theorem box27031_10_gram476_run : box27031_10_gram475_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270) = box27031_10_gram476_run0 :=
  box27031_10_gram476_run0_eq

private def box27031_10_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram476_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box27031_10_gram476_left : Option (Grid 12) := box27031_10_gram476_leftRows.map Grid.ofRows
private theorem box27031_10_gram476_left_eq : splitChild? row27031Orientation.signs box27031_10_gram476_run0 0 0 4 7 (-47336463770566) false = box27031_10_gram476_left := by decide +kernel

private def box27031_10_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram476_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box27031_10_gram476_right : Option (Grid 12) := box27031_10_gram476_rightRows.map Grid.ofRows
private theorem box27031_10_gram476_right_eq : splitChild? row27031Orientation.signs box27031_10_gram476_run0 0 0 4 7 (-47336463770566) true = box27031_10_gram476_right := by decide +kernel

private def box27031_10_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram476_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_10_gram477_run0 : Option (Grid 12) := box27031_10_gram477_run0Rows.map Grid.ofRows
private theorem box27031_10_gram477_run0_eq : (box27031_10_gram476_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_10_gram477_run0 := by decide +kernel

private theorem box27031_10_gram477_run : box27031_10_gram476_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_10_gram477_run0 :=
  box27031_10_gram477_run0_eq

def box27031_10_gram477 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_10_gram477_checked : box27031_10_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram476_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram477_run (by decide +kernel)

private def box27031_10_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram476_right.bind (run row27031Orientation.signs 12 0x914091439341904190319143907293419274917442707140))).map Grid.toRows)
private def box27031_10_gram478_run0 : Option (Grid 12) := box27031_10_gram478_run0Rows.map Grid.ofRows
private theorem box27031_10_gram478_run0_eq : (box27031_10_gram476_right.bind (run row27031Orientation.signs 12 0x914091439341904190319143907293419274917442707140)) = box27031_10_gram478_run0 := by decide +kernel

private theorem box27031_10_gram478_run : box27031_10_gram476_right.bind (run row27031Orientation.signs 12 0x914091439341904190319143907293419274917442707140) = box27031_10_gram478_run0 :=
  box27031_10_gram478_run0_eq

def box27031_10_gram478 : Tree 12 := .close 12 0x914091439341904190319143907293419274917442707140
private theorem box27031_10_gram478_checked : box27031_10_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram476_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram478_run (by decide +kernel)

def box27031_10_gram476 : Tree 12 := .split 4 0x70a2a27070a2a270 4 7 (-47336463770566) box27031_10_gram477 box27031_10_gram478
private theorem box27031_10_gram476_checked : box27031_10_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram475_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram476_run box27031_10_gram476_left_eq box27031_10_gram476_right_eq box27031_10_gram477_checked box27031_10_gram478_checked

private def box27031_10_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram475_right.bind (run row27031Orientation.signs 13 0x70a2a27032707340213070a2a27070a2a2703270734070a2a270))).map Grid.toRows)
private def box27031_10_gram479_run0 : Option (Grid 12) := box27031_10_gram479_run0Rows.map Grid.ofRows
private theorem box27031_10_gram479_run0_eq : (box27031_10_gram475_right.bind (run row27031Orientation.signs 13 0x70a2a27032707340213070a2a27070a2a2703270734070a2a270)) = box27031_10_gram479_run0 := by decide +kernel

private theorem box27031_10_gram479_run : box27031_10_gram475_right.bind (run row27031Orientation.signs 13 0x70a2a27032707340213070a2a27070a2a2703270734070a2a270) = box27031_10_gram479_run0 :=
  box27031_10_gram479_run0_eq

private def box27031_10_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram479_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box27031_10_gram479_left : Option (Grid 12) := box27031_10_gram479_leftRows.map Grid.ofRows
private theorem box27031_10_gram479_left_eq : splitChild? row27031Orientation.signs box27031_10_gram479_run0 0 0 4 7 (-47336463770566) false = box27031_10_gram479_left := by decide +kernel

private def box27031_10_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram479_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box27031_10_gram479_right : Option (Grid 12) := box27031_10_gram479_rightRows.map Grid.ofRows
private theorem box27031_10_gram479_right_eq : splitChild? row27031Orientation.signs box27031_10_gram479_run0 0 0 4 7 (-47336463770566) true = box27031_10_gram479_right := by decide +kernel

private def box27031_10_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram479_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_10_gram480_run0 : Option (Grid 12) := box27031_10_gram480_run0Rows.map Grid.ofRows
private theorem box27031_10_gram480_run0_eq : (box27031_10_gram479_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_10_gram480_run0 := by decide +kernel

private theorem box27031_10_gram480_run : box27031_10_gram479_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_10_gram480_run0 :=
  box27031_10_gram480_run0_eq

def box27031_10_gram480 : Tree 12 := .close 3 0x429792744270
private theorem box27031_10_gram480_checked : box27031_10_gram480.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram479_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram480_run (by decide +kernel)

private def box27031_10_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram479_right.bind (run row27031Orientation.signs 11 0x31949172213032109274427032707340714021303210))).map Grid.toRows)
private def box27031_10_gram481_run0 : Option (Grid 12) := box27031_10_gram481_run0Rows.map Grid.ofRows
private theorem box27031_10_gram481_run0_eq : (box27031_10_gram479_right.bind (run row27031Orientation.signs 11 0x31949172213032109274427032707340714021303210)) = box27031_10_gram481_run0 := by decide +kernel

private theorem box27031_10_gram481_run : box27031_10_gram479_right.bind (run row27031Orientation.signs 11 0x31949172213032109274427032707340714021303210) = box27031_10_gram481_run0 :=
  box27031_10_gram481_run0_eq

def box27031_10_gram481 : Tree 12 := .close 11 0x31949172213032109274427032707340714021303210
private theorem box27031_10_gram481_checked : box27031_10_gram481.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram479_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram481_run (by decide +kernel)

def box27031_10_gram479 : Tree 12 := .split 13 0x70a2a27032707340213070a2a27070a2a2703270734070a2a270 4 7 (-47336463770566) box27031_10_gram480 box27031_10_gram481
private theorem box27031_10_gram479_checked : box27031_10_gram479.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram475_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram479_run box27031_10_gram479_left_eq box27031_10_gram479_right_eq box27031_10_gram480_checked box27031_10_gram481_checked

def box27031_10_gram475 : Tree 12 := .split 0 0x0 0 10 (50044256065723) box27031_10_gram476 box27031_10_gram479
private theorem box27031_10_gram475_checked : box27031_10_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram467_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram475_run box27031_10_gram475_left_eq box27031_10_gram475_right_eq box27031_10_gram476_checked box27031_10_gram479_checked

def box27031_10_gram467 : Tree 12 := .split 8 0x4231421032107130213070a273a032a0 4 7 (-70267208676881) box27031_10_gram468 box27031_10_gram475
private theorem box27031_10_gram467_checked : box27031_10_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram449_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram467_run box27031_10_gram467_left_eq box27031_10_gram467_right_eq box27031_10_gram468_checked box27031_10_gram475_checked

def box27031_10_gram449 : Tree 12 := .split 0 0x0 0 10 (26599171140223) box27031_10_gram450 box27031_10_gram467
private theorem box27031_10_gram449_checked : box27031_10_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram429_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram449_run box27031_10_gram449_left_eq box27031_10_gram449_right_eq box27031_10_gram450_checked box27031_10_gram467_checked

def box27031_10_gram429 : Tree 12 := .split 0 0x0 0 7 (90639174236219) box27031_10_gram430 box27031_10_gram449
theorem box27031_10_gram429_checked : box27031_10_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram353_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram429_run box27031_10_gram429_left_eq box27031_10_gram429_right_eq box27031_10_gram430_checked box27031_10_gram449_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
