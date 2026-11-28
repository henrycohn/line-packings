module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram431_run : box30328_28_gram425_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram425_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram425_right

private def box30328_28_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram425_right 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram431_left : Option (Grid 12) := box30328_28_gram431_leftRows.map Grid.ofRows
private theorem box30328_28_gram431_left_eq : splitChild? row30328Orientation.signs box30328_28_gram425_right 0 0 5 7 (-189036698875532) false = box30328_28_gram431_left := by decide +kernel

private def box30328_28_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram425_right 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram431_right : Option (Grid 12) := box30328_28_gram431_rightRows.map Grid.ofRows
private theorem box30328_28_gram431_right_eq : splitChild? row30328Orientation.signs box30328_28_gram425_right 0 0 5 7 (-189036698875532) true = box30328_28_gram431_right := by decide +kernel

private def box30328_28_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram431_left.bind (run row30328Orientation.signs 7 0xa051a1b0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram432_run0 : Option (Grid 12) := box30328_28_gram432_run0Rows.map Grid.ofRows
private theorem box30328_28_gram432_run0_eq : (box30328_28_gram431_left.bind (run row30328Orientation.signs 7 0xa051a1b0a0b5b052b2a5b0a5ba75)) = box30328_28_gram432_run0 := by decide +kernel

private theorem box30328_28_gram432_run : box30328_28_gram431_left.bind (run row30328Orientation.signs 7 0xa051a1b0a0b5b052b2a5b0a5ba75) = box30328_28_gram432_run0 :=
  box30328_28_gram432_run0_eq

private def box30328_28_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram432_run0 0 0 0 5 (175326014752101) false).map Grid.toRows)
private def box30328_28_gram432_left : Option (Grid 12) := box30328_28_gram432_leftRows.map Grid.ofRows
private theorem box30328_28_gram432_left_eq : splitChild? row30328Orientation.signs box30328_28_gram432_run0 0 0 0 5 (175326014752101) false = box30328_28_gram432_left := by decide +kernel

private def box30328_28_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram432_run0 0 0 0 5 (175326014752101) true).map Grid.toRows)
private def box30328_28_gram432_right : Option (Grid 12) := box30328_28_gram432_rightRows.map Grid.ofRows
private theorem box30328_28_gram432_right_eq : splitChild? row30328Orientation.signs box30328_28_gram432_run0 0 0 0 5 (175326014752101) true = box30328_28_gram432_right := by decide +kernel

private def box30328_28_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram432_left.bind (run row30328Orientation.signs 13 0xa051b052a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_28_gram433_run0 : Option (Grid 12) := box30328_28_gram433_run0Rows.map Grid.ofRows
private theorem box30328_28_gram433_run0_eq : (box30328_28_gram432_left.bind (run row30328Orientation.signs 13 0xa051b052a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_28_gram433_run0 := by decide +kernel

private theorem box30328_28_gram433_run : box30328_28_gram432_left.bind (run row30328Orientation.signs 13 0xa051b052a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_28_gram433_run0 :=
  box30328_28_gram433_run0_eq

private def box30328_28_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram433_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram433_left : Option (Grid 12) := box30328_28_gram433_leftRows.map Grid.ofRows
private theorem box30328_28_gram433_left_eq : splitChild? row30328Orientation.signs box30328_28_gram433_run0 0 0 0 7 (62597051295646) false = box30328_28_gram433_left := by decide +kernel

private def box30328_28_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram433_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram433_right : Option (Grid 12) := box30328_28_gram433_rightRows.map Grid.ofRows
private theorem box30328_28_gram433_right_eq : splitChild? row30328Orientation.signs box30328_28_gram433_run0 0 0 0 7 (62597051295646) true = box30328_28_gram433_right := by decide +kernel

private def box30328_28_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram433_left.bind (run row30328Orientation.signs 32 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051ba2176b0a1b0b2a0ba70327031703120a0b5b0a56072b052a051a1b0b2a072a0ba706372b05286b1a051ba21327065b2a1726172a072b271b07171b072a05370))).map Grid.toRows)
private def box30328_28_gram434_run0 : Option (Grid 12) := box30328_28_gram434_run0Rows.map Grid.ofRows
private theorem box30328_28_gram434_run0_eq : (box30328_28_gram433_left.bind (run row30328Orientation.signs 32 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051ba2176b0a1b0b2a0ba70327031703120a0b5b0a56072b052a051a1b0b2a072a0ba706372b05286b1a051ba21327065b2a1726172a072b271b07171b072a05370)) = box30328_28_gram434_run0 := by decide +kernel

private def box30328_28_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram434_run0.bind (run row30328Orientation.signs 32 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051))).map Grid.toRows)
private def box30328_28_gram434_run32 : Option (Grid 12) := box30328_28_gram434_run32Rows.map Grid.ofRows
private theorem box30328_28_gram434_run32_eq : (box30328_28_gram434_run0.bind (run row30328Orientation.signs 32 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051)) = box30328_28_gram434_run32 := by decide +kernel

private def box30328_28_gram434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram434_run32.bind (run row30328Orientation.signs 18 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0))).map Grid.toRows)
private def box30328_28_gram434_run64 : Option (Grid 12) := box30328_28_gram434_run64Rows.map Grid.ofRows
private theorem box30328_28_gram434_run64_eq : (box30328_28_gram434_run32.bind (run row30328Orientation.signs 18 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0)) = box30328_28_gram434_run64 := by decide +kernel

private theorem box30328_28_gram434_run : box30328_28_gram433_left.bind (run row30328Orientation.signs 82 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051ba2176b0a1b0b2a0ba70327031703120a0b5b0a56072b052a051a1b0b2a072a0ba706372b05286b1a051ba21327065b2a1726172a072b271b07171b072a05370) = box30328_28_gram434_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051ba2176b0a1b0b2a0ba70327031703120a0b5b0a56072b052a051a1b0b2a072a0ba706372b05286b1a051ba21327065b2a1726172a072b271b07171b072a05370 box30328_28_gram434_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051 box30328_28_gram434_run32_eq (box30328_28_gram434_run64_eq))

private def box30328_28_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram434_run64 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram434_left : Option (Grid 12) := box30328_28_gram434_leftRows.map Grid.ofRows
private theorem box30328_28_gram434_left_eq : splitChild? row30328Orientation.signs box30328_28_gram434_run64 0 0 5 7 (-199090701332286) false = box30328_28_gram434_left := by decide +kernel

private def box30328_28_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram434_run64 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram434_right : Option (Grid 12) := box30328_28_gram434_rightRows.map Grid.ofRows
private theorem box30328_28_gram434_right_eq : splitChild? row30328Orientation.signs box30328_28_gram434_run64 0 0 5 7 (-199090701332286) true = box30328_28_gram434_right := by decide +kernel

private def box30328_28_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram434_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram435_run0 : Option (Grid 12) := box30328_28_gram435_run0Rows.map Grid.ofRows
private theorem box30328_28_gram435_run0_eq : (box30328_28_gram434_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram435_run0 := by decide +kernel

private theorem box30328_28_gram435_run : box30328_28_gram434_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram435_run0 :=
  box30328_28_gram435_run0_eq

def box30328_28_gram435 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram435_checked : box30328_28_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram434_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram435_run (by decide +kernel)

private def box30328_28_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram434_right.bind (run row30328Orientation.signs 32 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052a2b1b071a451a051a6b076b0a1b071b061b0b2a072a0b3703270b1703170b31063b831b792a6a2b572b5a0b5b1a571a5b0a5ba758253a672a6b053703270b310))).map Grid.toRows)
private def box30328_28_gram436_run0 : Option (Grid 12) := box30328_28_gram436_run0Rows.map Grid.ofRows
private theorem box30328_28_gram436_run0_eq : (box30328_28_gram434_right.bind (run row30328Orientation.signs 32 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052a2b1b071a451a051a6b076b0a1b071b061b0b2a072a0b3703270b1703170b31063b831b792a6a2b572b5a0b5b1a571a5b0a5ba758253a672a6b053703270b310)) = box30328_28_gram436_run0 := by decide +kernel

private def box30328_28_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram436_run0.bind (run row30328Orientation.signs 29 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052))).map Grid.toRows)
private def box30328_28_gram436_run32 : Option (Grid 12) := box30328_28_gram436_run32Rows.map Grid.ofRows
private theorem box30328_28_gram436_run32_eq : (box30328_28_gram436_run0.bind (run row30328Orientation.signs 29 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052)) = box30328_28_gram436_run32 := by decide +kernel

private theorem box30328_28_gram436_run : box30328_28_gram434_right.bind (run row30328Orientation.signs 61 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052a2b1b071a451a051a6b076b0a1b071b061b0b2a072a0b3703270b1703170b31063b831b792a6a2b572b5a0b5b1a571a5b0a5ba758253a672a6b053703270b310) = box30328_28_gram436_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052a2b1b071a451a051a6b076b0a1b071b061b0b2a072a0b3703270b1703170b31063b831b792a6a2b572b5a0b5b1a571a5b0a5ba758253a672a6b053703270b310 box30328_28_gram436_run0_eq (box30328_28_gram436_run32_eq)

def box30328_28_gram436 : Tree 12 := .close 61 0x619491849872917261728732643187b076b071b097a08130321064a963b843b831b782b692a68653825390a2a67265726172a0726072b0528052a2b1b071a451a051a6b076b0a1b071b061b0b2a072a0b3703270b1703170b31063b831b792a6a2b572b5a0b5b1a571a5b0a5ba758253a672a6b053703270b310
private theorem box30328_28_gram436_checked : box30328_28_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram436_run (by decide +kernel)

def box30328_28_gram434 : Tree 12 := .split 82 0x82b6865365b0b2a072a0ba70637063b8a2b5a0b5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b31063b8a2b5a0b5b1a5b0a586536072b052a051ba2176b065b0a1b0b2a072a0ba70b37063703120b310a2b5a0b5b1a5b0a56072b052a051ba2176b0a1b0b2a0ba70327031703120a0b5b0a56072b052a051a1b0b2a072a0ba706372b05286b1a051ba21327065b2a1726172a072b271b07171b072a05370 5 7 (-199090701332286) box30328_28_gram435 box30328_28_gram436
private theorem box30328_28_gram434_checked : box30328_28_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram433_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram434_run box30328_28_gram434_left_eq box30328_28_gram434_right_eq box30328_28_gram435_checked box30328_28_gram436_checked

private def box30328_28_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram433_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram437_run0 : Option (Grid 12) := box30328_28_gram437_run0Rows.map Grid.ofRows
private theorem box30328_28_gram437_run0_eq : (box30328_28_gram433_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram437_run0 := by decide +kernel

private theorem box30328_28_gram437_run : box30328_28_gram433_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram437_run0 :=
  box30328_28_gram437_run0_eq

def box30328_28_gram437 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram437_checked : box30328_28_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram433_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram437_run (by decide +kernel)

def box30328_28_gram433 : Tree 12 := .split 13 0xa051b052a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a02150 0 7 (62597051295646) box30328_28_gram434 box30328_28_gram437
private theorem box30328_28_gram433_checked : box30328_28_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram432_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram433_run box30328_28_gram433_left_eq box30328_28_gram433_right_eq box30328_28_gram434_checked box30328_28_gram437_checked

private def box30328_28_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram432_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram438_run0 : Option (Grid 12) := box30328_28_gram438_run0Rows.map Grid.ofRows
private theorem box30328_28_gram438_run0_eq : (box30328_28_gram432_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram438_run0 := by decide +kernel

private theorem box30328_28_gram438_run : box30328_28_gram432_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram438_run0 :=
  box30328_28_gram438_run0_eq

def box30328_28_gram438 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram438_checked : box30328_28_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram432_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram438_run (by decide +kernel)

def box30328_28_gram432 : Tree 12 := .split 7 0xa051a1b0a0b5b052b2a5b0a5ba75 0 5 (175326014752101) box30328_28_gram433 box30328_28_gram438
private theorem box30328_28_gram432_checked : box30328_28_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram431_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram432_run box30328_28_gram432_left_eq box30328_28_gram432_right_eq box30328_28_gram433_checked box30328_28_gram438_checked

private def box30328_28_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram431_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram439_run0 : Option (Grid 12) := box30328_28_gram439_run0Rows.map Grid.ofRows
private theorem box30328_28_gram439_run0_eq : (box30328_28_gram431_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_28_gram439_run0 := by decide +kernel

private def box30328_28_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram439_run0.bind (run row30328Orientation.signs 5 0x72b571a5a1b0b2a0b0a5))).map Grid.toRows)
private def box30328_28_gram439_run32 : Option (Grid 12) := box30328_28_gram439_run32Rows.map Grid.ofRows
private theorem box30328_28_gram439_run32_eq : (box30328_28_gram439_run0.bind (run row30328Orientation.signs 5 0x72b571a5a1b0b2a0b0a5)) = box30328_28_gram439_run32 := by decide +kernel

private theorem box30328_28_gram439_run : box30328_28_gram431_right.bind (run row30328Orientation.signs 37 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_28_gram439_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_28_gram439_run0_eq (box30328_28_gram439_run32_eq)

private def box30328_28_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram439_run32 0 0 0 5 (175326014752101) false).map Grid.toRows)
private def box30328_28_gram439_left : Option (Grid 12) := box30328_28_gram439_leftRows.map Grid.ofRows
private theorem box30328_28_gram439_left_eq : splitChild? row30328Orientation.signs box30328_28_gram439_run32 0 0 0 5 (175326014752101) false = box30328_28_gram439_left := by decide +kernel

private def box30328_28_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram439_run32 0 0 0 5 (175326014752101) true).map Grid.toRows)
private def box30328_28_gram439_right : Option (Grid 12) := box30328_28_gram439_rightRows.map Grid.ofRows
private theorem box30328_28_gram439_right_eq : splitChild? row30328Orientation.signs box30328_28_gram439_run32 0 0 0 5 (175326014752101) true = box30328_28_gram439_right := by decide +kernel

private def box30328_28_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram439_left.bind (run row30328Orientation.signs 28 0x63726172a0726072b052b271b071a051a1b071b072a032706520a072b052b271b071a051a1b071b072a092a6a672a0726072b052a0512150))).map Grid.toRows)
private def box30328_28_gram440_run0 : Option (Grid 12) := box30328_28_gram440_run0Rows.map Grid.ofRows
private theorem box30328_28_gram440_run0_eq : (box30328_28_gram439_left.bind (run row30328Orientation.signs 28 0x63726172a0726072b052b271b071a051a1b071b072a032706520a072b052b271b071a051a1b071b072a092a6a672a0726072b052a0512150)) = box30328_28_gram440_run0 := by decide +kernel

private theorem box30328_28_gram440_run : box30328_28_gram439_left.bind (run row30328Orientation.signs 28 0x63726172a0726072b052b271b071a051a1b071b072a032706520a072b052b271b071a051a1b071b072a092a6a672a0726072b052a0512150) = box30328_28_gram440_run0 :=
  box30328_28_gram440_run0_eq

private def box30328_28_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram440_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram440_left : Option (Grid 12) := box30328_28_gram440_leftRows.map Grid.ofRows
private theorem box30328_28_gram440_left_eq : splitChild? row30328Orientation.signs box30328_28_gram440_run0 0 0 0 7 (62597051295646) false = box30328_28_gram440_left := by decide +kernel

private def box30328_28_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram440_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram440_right : Option (Grid 12) := box30328_28_gram440_rightRows.map Grid.ofRows
private theorem box30328_28_gram440_right_eq : splitChild? row30328Orientation.signs box30328_28_gram440_run0 0 0 0 7 (62597051295646) true = box30328_28_gram440_right := by decide +kernel

private def box30328_28_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram440_left.bind (run row30328Orientation.signs 32 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b072a0ba70b3706370a270b170b31063b831b7865397a2b3a26572a372a0726072b05286b1b271b071a05176b0a1b071b072a0ba70b37063705370a2703270b170))).map Grid.toRows)
private def box30328_28_gram441_run0 : Option (Grid 12) := box30328_28_gram441_run0Rows.map Grid.ofRows
private theorem box30328_28_gram441_run0_eq : (box30328_28_gram440_left.bind (run row30328Orientation.signs 32 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b072a0ba70b3706370a270b170b31063b831b7865397a2b3a26572a372a0726072b05286b1b271b071a05176b0a1b071b072a0ba70b37063705370a2703270b170)) = box30328_28_gram441_run0 := by decide +kernel

private def box30328_28_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram441_run0.bind (run row30328Orientation.signs 18 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b0))).map Grid.toRows)
private def box30328_28_gram441_run32 : Option (Grid 12) := box30328_28_gram441_run32Rows.map Grid.ofRows
private theorem box30328_28_gram441_run32_eq : (box30328_28_gram441_run0.bind (run row30328Orientation.signs 18 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b0)) = box30328_28_gram441_run32 := by decide +kernel

private theorem box30328_28_gram441_run : box30328_28_gram440_left.bind (run row30328Orientation.signs 50 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b072a0ba70b3706370a270b170b31063b831b7865397a2b3a26572a372a0726072b05286b1b271b071a05176b0a1b071b072a0ba70b37063705370a2703270b170) = box30328_28_gram441_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b072a0ba70b3706370a270b170b31063b831b7865397a2b3a26572a372a0726072b05286b1b271b071a05176b0a1b071b072a0ba70b37063705370a2703270b170 box30328_28_gram441_run0_eq (box30328_28_gram441_run32_eq)

def box30328_28_gram441 : Tree 12 := .close 50 0x6431316064a961a963b843b831b78653a6726572917261726072a451a6b076b0a1b071b072a0ba70b3706370a270b170b31063b831b7865397a2b3a26572a372a0726072b05286b1b271b071a05176b0a1b071b072a0ba70b37063705370a2703270b170
private theorem box30328_28_gram441_checked : box30328_28_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram440_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram441_run (by decide +kernel)

private def box30328_28_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram440_right.bind (run row30328Orientation.signs 32 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b31063b882b68653a25382536532b071a051b17063b853b7867382738753a372a172b3706370b31053103210a0726072b052b271b07165b071b072a0317031203270))).map Grid.toRows)
private def box30328_28_gram442_run0 : Option (Grid 12) := box30328_28_gram442_run0Rows.map Grid.ofRows
private theorem box30328_28_gram442_run0_eq : (box30328_28_gram440_right.bind (run row30328Orientation.signs 32 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b31063b882b68653a25382536532b071a051b17063b853b7867382738753a372a172b3706370b31053103210a0726072b052b271b07165b071b072a0317031203270)) = box30328_28_gram442_run0 := by decide +kernel

private def box30328_28_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram442_run0.bind (run row30328Orientation.signs 32 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b310))).map Grid.toRows)
private def box30328_28_gram442_run32 : Option (Grid 12) := box30328_28_gram442_run32Rows.map Grid.ofRows
private theorem box30328_28_gram442_run32_eq : (box30328_28_gram442_run0.bind (run row30328Orientation.signs 32 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b310)) = box30328_28_gram442_run32 := by decide +kernel

private def box30328_28_gram442_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram442_run32.bind (run row30328Orientation.signs 15 0x6321316061a9638532859184a65386535382a672a372a172917261726072))).map Grid.toRows)
private def box30328_28_gram442_run64 : Option (Grid 12) := box30328_28_gram442_run64Rows.map Grid.ofRows
private theorem box30328_28_gram442_run64_eq : (box30328_28_gram442_run32.bind (run row30328Orientation.signs 15 0x6321316061a9638532859184a65386535382a672a372a172917261726072)) = box30328_28_gram442_run64 := by decide +kernel

private theorem box30328_28_gram442_run : box30328_28_gram440_right.bind (run row30328Orientation.signs 79 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b31063b882b68653a25382536532b071a051b17063b853b7867382738753a372a172b3706370b31053103210a0726072b052b271b07165b071b072a0317031203270) = box30328_28_gram442_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b31063b882b68653a25382536532b071a051b17063b853b7867382738753a372a172b3706370b31053103210a0726072b052b271b07165b071b072a0317031203270 box30328_28_gram442_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b310 box30328_28_gram442_run32_eq (box30328_28_gram442_run64_eq))

def box30328_28_gram442 : Tree 12 := .close 79 0x6321316061a9638532859184a65386535382a672a372a17291726172607281528532653265b071b072a06370b170813063b898b682b697a692a6328560738653a25382535382a6726572a372a072b052805285326532a6b0b2a072a0b31063b882b68653a25382536532b071a051b17063b853b7867382738753a372a172b3706370b31053103210a0726072b052b271b07165b071b072a0317031203270
private theorem box30328_28_gram442_checked : box30328_28_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram440_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram442_run (by decide +kernel)

def box30328_28_gram440 : Tree 12 := .split 28 0x63726172a0726072b052b271b071a051a1b071b072a032706520a072b052b271b071a051a1b071b072a092a6a672a0726072b052a0512150 0 7 (62597051295646) box30328_28_gram441 box30328_28_gram442
private theorem box30328_28_gram440_checked : box30328_28_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram439_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram440_run box30328_28_gram440_left_eq box30328_28_gram440_right_eq box30328_28_gram441_checked box30328_28_gram442_checked

private def box30328_28_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram439_right.bind (run row30328Orientation.signs 27 0x63726072b052a051a1b0b2a072a03270a0b5b052a051a1b0b2a072a06520a0b5b0a56072b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_28_gram443_run0 : Option (Grid 12) := box30328_28_gram443_run0Rows.map Grid.ofRows
private theorem box30328_28_gram443_run0_eq : (box30328_28_gram439_right.bind (run row30328Orientation.signs 27 0x63726072b052a051a1b0b2a072a03270a0b5b052a051a1b0b2a072a06520a0b5b0a56072b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_28_gram443_run0 := by decide +kernel

private theorem box30328_28_gram443_run : box30328_28_gram439_right.bind (run row30328Orientation.signs 27 0x63726072b052a051a1b0b2a072a03270a0b5b052a051a1b0b2a072a06520a0b5b0a56072b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_28_gram443_run0 :=
  box30328_28_gram443_run0_eq

private def box30328_28_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram443_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram443_left : Option (Grid 12) := box30328_28_gram443_leftRows.map Grid.ofRows
private theorem box30328_28_gram443_left_eq : splitChild? row30328Orientation.signs box30328_28_gram443_run0 0 0 0 7 (62597051295646) false = box30328_28_gram443_left := by decide +kernel

private def box30328_28_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram443_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram443_right : Option (Grid 12) := box30328_28_gram443_rightRows.map Grid.ofRows
private theorem box30328_28_gram443_right_eq : splitChild? row30328Orientation.signs box30328_28_gram443_run0 0 0 0 7 (62597051295646) true = box30328_28_gram443_right := by decide +kernel

private def box30328_28_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram443_left.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a0b370a37063703270a2b5b1a58753a6726372a172a0726072b052b271b071a051ba21a1b071b072a05370a2703270b170))).map Grid.toRows)
private def box30328_28_gram444_run0 : Option (Grid 12) := box30328_28_gram444_run0Rows.map Grid.ofRows
private theorem box30328_28_gram444_run0_eq : (box30328_28_gram443_left.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a0b370a37063703270a2b5b1a58753a6726372a172a0726072b052b271b071a051ba21a1b071b072a05370a2703270b170)) = box30328_28_gram444_run0 := by decide +kernel

private def box30328_28_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram444_run0.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052))).map Grid.toRows)
private def box30328_28_gram444_run32 : Option (Grid 12) := box30328_28_gram444_run32Rows.map Grid.ofRows
private theorem box30328_28_gram444_run32_eq : (box30328_28_gram444_run0.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052)) = box30328_28_gram444_run32 := by decide +kernel

private def box30328_28_gram444_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram444_run32.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a0))).map Grid.toRows)
private def box30328_28_gram444_run64 : Option (Grid 12) := box30328_28_gram444_run64Rows.map Grid.ofRows
private theorem box30328_28_gram444_run64_eq : (box30328_28_gram444_run32.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a0)) = box30328_28_gram444_run64 := by decide +kernel

private def box30328_28_gram444_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram444_run64.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a853))).map Grid.toRows)
private def box30328_28_gram444_run96 : Option (Grid 12) := box30328_28_gram444_run96Rows.map Grid.ofRows
private theorem box30328_28_gram444_run96_eq : (box30328_28_gram444_run64.bind (run row30328Orientation.signs 32 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a853)) = box30328_28_gram444_run96 := by decide +kernel

private def box30328_28_gram444_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram444_run96.bind (run row30328Orientation.signs 29 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a072))).map Grid.toRows)
private def box30328_28_gram444_run128 : Option (Grid 12) := box30328_28_gram444_run128Rows.map Grid.ofRows
private theorem box30328_28_gram444_run128_eq : (box30328_28_gram444_run96.bind (run row30328Orientation.signs 29 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a072)) = box30328_28_gram444_run128 := by decide +kernel

private theorem box30328_28_gram444_run : box30328_28_gram443_left.bind (run row30328Orientation.signs 157 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a0b370a37063703270a2b5b1a58753a6726372a172a0726072b052b271b071a051ba21a1b071b072a05370a2703270b170) = box30328_28_gram444_run128 :=
  run_from_eq row30328Orientation.signs 32 125 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a0b370a37063703270a2b5b1a58753a6726372a172a0726072b052b271b071a051ba21a1b071b072a05370a2703270b170 box30328_28_gram444_run0_eq (run_from_eq row30328Orientation.signs 32 93 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052 box30328_28_gram444_run32_eq (run_from_eq row30328Orientation.signs 32 61 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a0 box30328_28_gram444_run64_eq (run_from_eq row30328Orientation.signs 32 29 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a853 box30328_28_gram444_run96_eq (box30328_28_gram444_run128_eq))))

def box30328_28_gram444 : Tree 12 := .close 157 0x6194918491726172643176b071b097a072a063703170813064a963b843b881b798b692a6a2b56194607387538653a482a672657291726172a07290726072b0528052a8326532b071a05164314231a6b076b0a1b071b097a0b2a072a0a370637032703170b31061a963b843b853b782b692a64296a2b5b1a5a8538653825390a2a672657291726172a0726072b0526532b071a051ba2172a063703270b310531063b882b692a6a2b5b1a5865397a2a6b076b065b0a1b071b0b2a072a0b370637031703120b3105310a0726072b052b271b071a051ba2176b0a1b071b072a0327031703120421063b8a8b792a6a2b5b1a58673b3a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a0b370a37063703270a2b5b1a58753a6726372a172a0726072b052b271b071a051ba21a1b071b072a05370a2703270b170
private theorem box30328_28_gram444_checked : box30328_28_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram443_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram444_run (by decide +kernel)

private def box30328_28_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram443_right.bind (run row30328Orientation.signs 4 0x8673875363705370))).map Grid.toRows)
private def box30328_28_gram445_run0 : Option (Grid 12) := box30328_28_gram445_run0Rows.map Grid.ofRows
private theorem box30328_28_gram445_run0_eq : (box30328_28_gram443_right.bind (run row30328Orientation.signs 4 0x8673875363705370)) = box30328_28_gram445_run0 := by decide +kernel

private theorem box30328_28_gram445_run : box30328_28_gram443_right.bind (run row30328Orientation.signs 4 0x8673875363705370) = box30328_28_gram445_run0 :=
  box30328_28_gram445_run0_eq

private def box30328_28_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram445_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram445_left : Option (Grid 12) := box30328_28_gram445_leftRows.map Grid.ofRows
private theorem box30328_28_gram445_left_eq : splitChild? row30328Orientation.signs box30328_28_gram445_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram445_left := by decide +kernel

private def box30328_28_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram445_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram445_right : Option (Grid 12) := box30328_28_gram445_rightRows.map Grid.ofRows
private theorem box30328_28_gram445_right_eq : splitChild? row30328Orientation.signs box30328_28_gram445_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram445_right := by decide +kernel

private def box30328_28_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram445_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram446_run0 : Option (Grid 12) := box30328_28_gram446_run0Rows.map Grid.ofRows
private theorem box30328_28_gram446_run0_eq : (box30328_28_gram445_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram446_run0 := by decide +kernel

private theorem box30328_28_gram446_run : box30328_28_gram445_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram446_run0 :=
  box30328_28_gram446_run0_eq

def box30328_28_gram446 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram446_checked : box30328_28_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram445_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram446_run (by decide +kernel)

private def box30328_28_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram445_right.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071a051a1b071b0b2a072a0b3706370317063b8b3a7a2b5b1a5a3723172a0726072b052b071a051a1b071b0b2a072a0b3703270a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram447_run0 : Option (Grid 12) := box30328_28_gram447_run0Rows.map Grid.ofRows
private theorem box30328_28_gram447_run0_eq : (box30328_28_gram445_right.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071a051a1b071b0b2a072a0b3706370317063b8b3a7a2b5b1a5a3723172a0726072b052b071a051a1b071b0b2a072a0b3703270a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_28_gram447_run0 := by decide +kernel

private def box30328_28_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram447_run0.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071))).map Grid.toRows)
private def box30328_28_gram447_run32 : Option (Grid 12) := box30328_28_gram447_run32Rows.map Grid.ofRows
private theorem box30328_28_gram447_run32_eq : (box30328_28_gram447_run0.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071)) = box30328_28_gram447_run32 := by decide +kernel

private def box30328_28_gram447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram447_run32.bind (run row30328Orientation.signs 2 0x65838563))).map Grid.toRows)
private def box30328_28_gram447_run64 : Option (Grid 12) := box30328_28_gram447_run64Rows.map Grid.ofRows
private theorem box30328_28_gram447_run64_eq : (box30328_28_gram447_run32.bind (run row30328Orientation.signs 2 0x65838563)) = box30328_28_gram447_run64 := by decide +kernel

private theorem box30328_28_gram447_run : box30328_28_gram445_right.bind (run row30328Orientation.signs 66 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071a051a1b071b0b2a072a0b3706370317063b8b3a7a2b5b1a5a3723172a0726072b052b071a051a1b071b0b2a072a0b3703270a2b572b5a0b5b1a571a5b0a5ba75) = box30328_28_gram447_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071a051a1b071b0b2a072a0b3706370317063b8b3a7a2b5b1a5a3723172a0726072b052b071a051a1b071b0b2a072a0b3703270a2b572b5a0b5b1a571a5b0a5ba75 box30328_28_gram447_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071 box30328_28_gram447_run32_eq (box30328_28_gram447_run64_eq))

def box30328_28_gram447 : Tree 12 := .close 66 0x65838563865353828532653263707630321063b882b6867387538253607272a0b37063703170b3105310321063b8b3a782b6a2b5b1a586536572a372a0726072b052b071a051a1b071b0b2a072a0b3706370317063b8b3a7a2b5b1a5a3723172a0726072b052b071a051a1b071b0b2a072a0b3703270a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_28_gram447_checked : box30328_28_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram445_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram447_run (by decide +kernel)

def box30328_28_gram445 : Tree 12 := .split 4 0x8673875363705370 5 7 (-178982696418779) box30328_28_gram446 box30328_28_gram447
private theorem box30328_28_gram445_checked : box30328_28_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram443_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram445_run box30328_28_gram445_left_eq box30328_28_gram445_right_eq box30328_28_gram446_checked box30328_28_gram447_checked

def box30328_28_gram443 : Tree 12 := .split 27 0x63726072b052a051a1b0b2a072a03270a0b5b052a051a1b0b2a072a06520a0b5b0a56072b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (62597051295646) box30328_28_gram444 box30328_28_gram445
private theorem box30328_28_gram443_checked : box30328_28_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram439_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram443_run box30328_28_gram443_left_eq box30328_28_gram443_right_eq box30328_28_gram444_checked box30328_28_gram445_checked

def box30328_28_gram439 : Tree 12 := .split 37 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (175326014752101) box30328_28_gram440 box30328_28_gram443
private theorem box30328_28_gram439_checked : box30328_28_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram431_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram439_run box30328_28_gram439_left_eq box30328_28_gram439_right_eq box30328_28_gram440_checked box30328_28_gram443_checked

def box30328_28_gram431 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram432 box30328_28_gram439
theorem box30328_28_gram431_checked : box30328_28_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram425_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram431_run box30328_28_gram431_left_eq box30328_28_gram431_right_eq box30328_28_gram432_checked box30328_28_gram439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
