module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram355_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_11_gram431_run0 : Option (Grid 12) := box12112_11_gram431_run0Rows.map Grid.ofRows
private theorem box12112_11_gram431_run0_eq : (box12112_11_gram355_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_11_gram431_run0 := by decide +kernel

private theorem box12112_11_gram431_run : box12112_11_gram355_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_11_gram431_run0 :=
  box12112_11_gram431_run0_eq

private def box12112_11_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram431_run0 0 0 2 8 (-159384271114962) false).map Grid.toRows)
private def box12112_11_gram431_left : Option (Grid 12) := box12112_11_gram431_leftRows.map Grid.ofRows
private theorem box12112_11_gram431_left_eq : splitChild? row12112Orientation.signs box12112_11_gram431_run0 0 0 2 8 (-159384271114962) false = box12112_11_gram431_left := by decide +kernel

private def box12112_11_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram431_run0 0 0 2 8 (-159384271114962) true).map Grid.toRows)
private def box12112_11_gram431_right : Option (Grid 12) := box12112_11_gram431_rightRows.map Grid.ofRows
private theorem box12112_11_gram431_right_eq : splitChild? row12112Orientation.signs box12112_11_gram431_run0 0 0 2 8 (-159384271114962) true = box12112_11_gram431_right := by decide +kernel

private theorem box12112_11_gram432_run : box12112_11_gram431_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram431_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram431_left

private def box12112_11_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram431_left 0 0 2 3 (47795320204573) false).map Grid.toRows)
private def box12112_11_gram432_left : Option (Grid 12) := box12112_11_gram432_leftRows.map Grid.ofRows
private theorem box12112_11_gram432_left_eq : splitChild? row12112Orientation.signs box12112_11_gram431_left 0 0 2 3 (47795320204573) false = box12112_11_gram432_left := by decide +kernel

private def box12112_11_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram431_left 0 0 2 3 (47795320204573) true).map Grid.toRows)
private def box12112_11_gram432_right : Option (Grid 12) := box12112_11_gram432_rightRows.map Grid.ofRows
private theorem box12112_11_gram432_right_eq : splitChild? row12112Orientation.signs box12112_11_gram431_left 0 0 2 3 (47795320204573) true = box12112_11_gram432_right := by decide +kernel

private def box12112_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram432_left.bind (run row12112Orientation.signs 3 0xb26372832130))).map Grid.toRows)
private def box12112_11_gram433_run0 : Option (Grid 12) := box12112_11_gram433_run0Rows.map Grid.ofRows
private theorem box12112_11_gram433_run0_eq : (box12112_11_gram432_left.bind (run row12112Orientation.signs 3 0xb26372832130)) = box12112_11_gram433_run0 := by decide +kernel

private theorem box12112_11_gram433_run : box12112_11_gram432_left.bind (run row12112Orientation.signs 3 0xb26372832130) = box12112_11_gram433_run0 :=
  box12112_11_gram433_run0_eq

private def box12112_11_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram433_run0 0 0 3 6 (85926422635378) false).map Grid.toRows)
private def box12112_11_gram433_left : Option (Grid 12) := box12112_11_gram433_leftRows.map Grid.ofRows
private theorem box12112_11_gram433_left_eq : splitChild? row12112Orientation.signs box12112_11_gram433_run0 0 0 3 6 (85926422635378) false = box12112_11_gram433_left := by decide +kernel

private def box12112_11_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram433_run0 0 0 3 6 (85926422635378) true).map Grid.toRows)
private def box12112_11_gram433_right : Option (Grid 12) := box12112_11_gram433_rightRows.map Grid.ofRows
private theorem box12112_11_gram433_right_eq : splitChild? row12112Orientation.signs box12112_11_gram433_run0 0 0 3 6 (85926422635378) true = box12112_11_gram433_right := by decide +kernel

private def box12112_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram433_left.bind (run row12112Orientation.signs 7 0xb1737563b3877683b873b3626532))).map Grid.toRows)
private def box12112_11_gram434_run0 : Option (Grid 12) := box12112_11_gram434_run0Rows.map Grid.ofRows
private theorem box12112_11_gram434_run0_eq : (box12112_11_gram433_left.bind (run row12112Orientation.signs 7 0xb1737563b3877683b873b3626532)) = box12112_11_gram434_run0 := by decide +kernel

private theorem box12112_11_gram434_run : box12112_11_gram433_left.bind (run row12112Orientation.signs 7 0xb1737563b3877683b873b3626532) = box12112_11_gram434_run0 :=
  box12112_11_gram434_run0_eq

private def box12112_11_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram434_run0 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram434_left : Option (Grid 12) := box12112_11_gram434_leftRows.map Grid.ofRows
private theorem box12112_11_gram434_left_eq : splitChild? row12112Orientation.signs box12112_11_gram434_run0 0 0 2 8 (-182694384847536) false = box12112_11_gram434_left := by decide +kernel

private def box12112_11_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram434_run0 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram434_right : Option (Grid 12) := box12112_11_gram434_rightRows.map Grid.ofRows
private theorem box12112_11_gram434_right_eq : splitChild? row12112Orientation.signs box12112_11_gram434_run0 0 0 2 8 (-182694384847536) true = box12112_11_gram434_right := by decide +kernel

private def box12112_11_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram434_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram435_run0 : Option (Grid 12) := box12112_11_gram435_run0Rows.map Grid.ofRows
private theorem box12112_11_gram435_run0_eq : (box12112_11_gram434_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram435_run0 := by decide +kernel

private theorem box12112_11_gram435_run : box12112_11_gram434_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram435_run0 :=
  box12112_11_gram435_run0_eq

def box12112_11_gram435 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram435_checked : box12112_11_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram434_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram435_run (by decide +kernel)

private def box12112_11_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram434_right.bind (run row12112Orientation.signs 32 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b372b36275327285b263b3627532b3877285b873b263))).map Grid.toRows)
private def box12112_11_gram436_run0 : Option (Grid 12) := box12112_11_gram436_run0Rows.map Grid.ofRows
private theorem box12112_11_gram436_run0_eq : (box12112_11_gram434_right.bind (run row12112Orientation.signs 32 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b372b36275327285b263b3627532b3877285b873b263)) = box12112_11_gram436_run0 := by decide +kernel

private def box12112_11_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram436_run0.bind (run row12112Orientation.signs 20 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b3627285))).map Grid.toRows)
private def box12112_11_gram436_run32 : Option (Grid 12) := box12112_11_gram436_run32Rows.map Grid.ofRows
private theorem box12112_11_gram436_run32_eq : (box12112_11_gram436_run0.bind (run row12112Orientation.signs 20 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b3627285)) = box12112_11_gram436_run32 := by decide +kernel

private theorem box12112_11_gram436_run : box12112_11_gram434_right.bind (run row12112Orientation.signs 52 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b372b36275327285b263b3627532b3877285b873b263) = box12112_11_gram436_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b372b36275327285b263b3627532b3877285b873b263 box12112_11_gram436_run0_eq (box12112_11_gram436_run32_eq)

private def box12112_11_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram436_run32 0 0 2 3 (33659454462044) false).map Grid.toRows)
private def box12112_11_gram436_left : Option (Grid 12) := box12112_11_gram436_leftRows.map Grid.ofRows
private theorem box12112_11_gram436_left_eq : splitChild? row12112Orientation.signs box12112_11_gram436_run32 0 0 2 3 (33659454462044) false = box12112_11_gram436_left := by decide +kernel

private def box12112_11_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram436_run32 0 0 2 3 (33659454462044) true).map Grid.toRows)
private def box12112_11_gram436_right : Option (Grid 12) := box12112_11_gram436_rightRows.map Grid.ofRows
private theorem box12112_11_gram436_right_eq : splitChild? row12112Orientation.signs box12112_11_gram436_run32 0 0 2 3 (33659454462044) true = box12112_11_gram436_right := by decide +kernel

private def box12112_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram436_left.bind (run row12112Orientation.signs 26 0x51bab1a5b532b132a1325132a3b853b8a2b8a8b5a285b583b873b372b362a3b67285b5637563b2635163b372b362653261322130))).map Grid.toRows)
private def box12112_11_gram437_run0 : Option (Grid 12) := box12112_11_gram437_run0Rows.map Grid.ofRows
private theorem box12112_11_gram437_run0_eq : (box12112_11_gram436_left.bind (run row12112Orientation.signs 26 0x51bab1a5b532b132a1325132a3b853b8a2b8a8b5a285b583b873b372b362a3b67285b5637563b2635163b372b362653261322130)) = box12112_11_gram437_run0 := by decide +kernel

private theorem box12112_11_gram437_run : box12112_11_gram436_left.bind (run row12112Orientation.signs 26 0x51bab1a5b532b132a1325132a3b853b8a2b8a8b5a285b583b873b372b362a3b67285b5637563b2635163b372b362653261322130) = box12112_11_gram437_run0 :=
  box12112_11_gram437_run0_eq

def box12112_11_gram437 : Tree 12 := .close 26 0x51bab1a5b532b132a1325132a3b853b8a2b8a8b5a285b583b873b372b362a3b67285b5637563b2635163b372b362653261322130
private theorem box12112_11_gram437_checked : box12112_11_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram436_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram437_run (by decide +kernel)

private def box12112_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram436_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172a285728572837183815275326532b132813251322130))).map Grid.toRows)
private def box12112_11_gram438_run0 : Option (Grid 12) := box12112_11_gram438_run0Rows.map Grid.ofRows
private theorem box12112_11_gram438_run0_eq : (box12112_11_gram436_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172a285728572837183815275326532b132813251322130)) = box12112_11_gram438_run0 := by decide +kernel

private theorem box12112_11_gram438_run : box12112_11_gram436_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172a285728572837183815275326532b132813251322130) = box12112_11_gram438_run0 :=
  box12112_11_gram438_run0_eq

def box12112_11_gram438 : Tree 12 := .close 30 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194b5637563b26376b2b372a1729172a285728572837183815275326532b132813251322130
private theorem box12112_11_gram438_checked : box12112_11_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram438_run (by decide +kernel)

def box12112_11_gram436 : Tree 12 := .split 52 0x51b2b132a8b5b873b563b263b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b372b36275327285b263b3627532b3877285b873b263 2 3 (33659454462044) box12112_11_gram437 box12112_11_gram438
private theorem box12112_11_gram436_checked : box12112_11_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram436_run box12112_11_gram436_left_eq box12112_11_gram436_right_eq box12112_11_gram437_checked box12112_11_gram438_checked

def box12112_11_gram434 : Tree 12 := .split 7 0xb1737563b3877683b873b3626532 2 8 (-182694384847536) box12112_11_gram435 box12112_11_gram436
private theorem box12112_11_gram434_checked : box12112_11_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram434_run box12112_11_gram434_left_eq box12112_11_gram434_right_eq box12112_11_gram435_checked box12112_11_gram436_checked

private def box12112_11_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram433_right.bind (run row12112Orientation.signs 32 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_11_gram439_run0 : Option (Grid 12) := box12112_11_gram439_run0Rows.map Grid.ofRows
private theorem box12112_11_gram439_run0_eq : (box12112_11_gram433_right.bind (run row12112Orientation.signs 32 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362)) = box12112_11_gram439_run0 := by decide +kernel

private def box12112_11_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram439_run0.bind (run row12112Orientation.signs 26 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b3626532))).map Grid.toRows)
private def box12112_11_gram439_run32 : Option (Grid 12) := box12112_11_gram439_run32Rows.map Grid.ofRows
private theorem box12112_11_gram439_run32_eq : (box12112_11_gram439_run0.bind (run row12112Orientation.signs 26 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b3626532)) = box12112_11_gram439_run32 := by decide +kernel

private theorem box12112_11_gram439_run : box12112_11_gram433_right.bind (run row12112Orientation.signs 58 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362) = box12112_11_gram439_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362 box12112_11_gram439_run0_eq (box12112_11_gram439_run32_eq)

private def box12112_11_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram439_run32 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram439_left : Option (Grid 12) := box12112_11_gram439_leftRows.map Grid.ofRows
private theorem box12112_11_gram439_left_eq : splitChild? row12112Orientation.signs box12112_11_gram439_run32 0 0 2 8 (-182694384847536) false = box12112_11_gram439_left := by decide +kernel

private def box12112_11_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram439_run32 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram439_right : Option (Grid 12) := box12112_11_gram439_rightRows.map Grid.ofRows
private theorem box12112_11_gram439_right_eq : splitChild? row12112Orientation.signs box12112_11_gram439_run32 0 0 2 8 (-182694384847536) true = box12112_11_gram439_right := by decide +kernel

private def box12112_11_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram439_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram440_run0 : Option (Grid 12) := box12112_11_gram440_run0Rows.map Grid.ofRows
private theorem box12112_11_gram440_run0_eq : (box12112_11_gram439_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram440_run0 := by decide +kernel

private theorem box12112_11_gram440_run : box12112_11_gram439_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram440_run0 :=
  box12112_11_gram440_run0_eq

def box12112_11_gram440 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram440_checked : box12112_11_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram440_run (by decide +kernel)

private def box12112_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram439_right.bind (run row12112Orientation.signs 32 0x21a5a194a2b3b263b3729172b362a352713251329271a321213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532))).map Grid.toRows)
private def box12112_11_gram441_run0 : Option (Grid 12) := box12112_11_gram441_run0Rows.map Grid.ofRows
private theorem box12112_11_gram441_run0_eq : (box12112_11_gram439_right.bind (run row12112Orientation.signs 32 0x21a5a194a2b3b263b3729172b362a352713251329271a321213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532)) = box12112_11_gram441_run0 := by decide +kernel

private def box12112_11_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram441_run0.bind (run row12112Orientation.signs 2 0x21a5a194))).map Grid.toRows)
private def box12112_11_gram441_run32 : Option (Grid 12) := box12112_11_gram441_run32Rows.map Grid.ofRows
private theorem box12112_11_gram441_run32_eq : (box12112_11_gram441_run0.bind (run row12112Orientation.signs 2 0x21a5a194)) = box12112_11_gram441_run32 := by decide +kernel

private theorem box12112_11_gram441_run : box12112_11_gram439_right.bind (run row12112Orientation.signs 34 0x21a5a194a2b3b263b3729172b362a352713251329271a321213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532) = box12112_11_gram441_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x21a5a194a2b3b263b3729172b362a352713251329271a321213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532 box12112_11_gram441_run0_eq (box12112_11_gram441_run32_eq)

def box12112_11_gram441 : Tree 12 := .close 34 0x21a5a194a2b3b263b3729172b362a352713251329271a321213053b8a2b832b6a8b551a472b3b583b873b563b263b372a132a3b57285b583b873b5637563a253b3626532
private theorem box12112_11_gram441_checked : box12112_11_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram441_run (by decide +kernel)

def box12112_11_gram439 : Tree 12 := .split 58 0x53b8b263a3b7b38776b3b873b563b362a7b8a3b853b8b387a8b5b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b263b362b387b873b263b362b387a285b873b263b362b387b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b263b362 2 8 (-182694384847536) box12112_11_gram440 box12112_11_gram441
private theorem box12112_11_gram439_checked : box12112_11_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram439_run box12112_11_gram439_left_eq box12112_11_gram439_right_eq box12112_11_gram440_checked box12112_11_gram441_checked

def box12112_11_gram433 : Tree 12 := .split 3 0xb26372832130 3 6 (85926422635378) box12112_11_gram434 box12112_11_gram439
private theorem box12112_11_gram433_checked : box12112_11_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram432_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram433_run box12112_11_gram433_left_eq box12112_11_gram433_right_eq box12112_11_gram434_checked box12112_11_gram439_checked

private def box12112_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram432_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram442_run0 : Option (Grid 12) := box12112_11_gram442_run0Rows.map Grid.ofRows
private theorem box12112_11_gram442_run0_eq : (box12112_11_gram432_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram442_run0 := by decide +kernel

private theorem box12112_11_gram442_run : box12112_11_gram432_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram442_run0 :=
  box12112_11_gram442_run0_eq

def box12112_11_gram442 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram442_checked : box12112_11_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram442_run (by decide +kernel)

def box12112_11_gram432 : Tree 12 := .split 0 0x0 2 3 (47795320204573) box12112_11_gram433 box12112_11_gram442
private theorem box12112_11_gram432_checked : box12112_11_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram431_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram432_run box12112_11_gram432_left_eq box12112_11_gram432_right_eq box12112_11_gram433_checked box12112_11_gram442_checked

private def box12112_11_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram431_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_11_gram443_run0 : Option (Grid 12) := box12112_11_gram443_run0Rows.map Grid.ofRows
private theorem box12112_11_gram443_run0_eq : (box12112_11_gram431_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_11_gram443_run0 := by decide +kernel

private theorem box12112_11_gram443_run : box12112_11_gram431_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_11_gram443_run0 :=
  box12112_11_gram443_run0_eq

private def box12112_11_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram443_run0 0 0 2 3 (48581940485434) false).map Grid.toRows)
private def box12112_11_gram443_left : Option (Grid 12) := box12112_11_gram443_leftRows.map Grid.ofRows
private theorem box12112_11_gram443_left_eq : splitChild? row12112Orientation.signs box12112_11_gram443_run0 0 0 2 3 (48581940485434) false = box12112_11_gram443_left := by decide +kernel

private def box12112_11_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram443_run0 0 0 2 3 (48581940485434) true).map Grid.toRows)
private def box12112_11_gram443_right : Option (Grid 12) := box12112_11_gram443_rightRows.map Grid.ofRows
private theorem box12112_11_gram443_right_eq : splitChild? row12112Orientation.signs box12112_11_gram443_run0 0 0 2 3 (48581940485434) true = box12112_11_gram443_right := by decide +kernel

private def box12112_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram443_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_11_gram444_run0 : Option (Grid 12) := box12112_11_gram444_run0Rows.map Grid.ofRows
private theorem box12112_11_gram444_run0_eq : (box12112_11_gram443_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130)) = box12112_11_gram444_run0 := by decide +kernel

private theorem box12112_11_gram444_run : box12112_11_gram443_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130) = box12112_11_gram444_run0 :=
  box12112_11_gram444_run0_eq

private def box12112_11_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram444_run0 0 0 3 6 (85926422635378) false).map Grid.toRows)
private def box12112_11_gram444_left : Option (Grid 12) := box12112_11_gram444_leftRows.map Grid.ofRows
private theorem box12112_11_gram444_left_eq : splitChild? row12112Orientation.signs box12112_11_gram444_run0 0 0 3 6 (85926422635378) false = box12112_11_gram444_left := by decide +kernel

private def box12112_11_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram444_run0 0 0 3 6 (85926422635378) true).map Grid.toRows)
private def box12112_11_gram444_right : Option (Grid 12) := box12112_11_gram444_rightRows.map Grid.ofRows
private theorem box12112_11_gram444_right_eq : splitChild? row12112Orientation.signs box12112_11_gram444_run0 0 0 3 6 (85926422635378) true = box12112_11_gram444_right := by decide +kernel

private def box12112_11_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram444_left.bind (run row12112Orientation.signs 32 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b173b263b372b36272857563b2637263b362b3877683b873b263b36265326132))).map Grid.toRows)
private def box12112_11_gram445_run0 : Option (Grid 12) := box12112_11_gram445_run0Rows.map Grid.ofRows
private theorem box12112_11_gram445_run0_eq : (box12112_11_gram444_left.bind (run row12112Orientation.signs 32 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b173b263b372b36272857563b2637263b362b3877683b873b263b36265326132)) = box12112_11_gram445_run0 := by decide +kernel

private def box12112_11_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram445_run0.bind (run row12112Orientation.signs 32 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b362))).map Grid.toRows)
private def box12112_11_gram445_run32 : Option (Grid 12) := box12112_11_gram445_run32Rows.map Grid.ofRows
private theorem box12112_11_gram445_run32_eq : (box12112_11_gram445_run0.bind (run row12112Orientation.signs 32 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b362)) = box12112_11_gram445_run32 := by decide +kernel

private def box12112_11_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram445_run32.bind (run row12112Orientation.signs 29 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b263))).map Grid.toRows)
private def box12112_11_gram445_run64 : Option (Grid 12) := box12112_11_gram445_run64Rows.map Grid.ofRows
private theorem box12112_11_gram445_run64_eq : (box12112_11_gram445_run32.bind (run row12112Orientation.signs 29 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b263)) = box12112_11_gram445_run64 := by decide +kernel

private theorem box12112_11_gram445_run : box12112_11_gram444_left.bind (run row12112Orientation.signs 93 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b173b263b372b36272857563b2637263b362b3877683b873b263b36265326132) = box12112_11_gram445_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b173b263b372b36272857563b2637263b362b3877683b873b263b36265326132 box12112_11_gram445_run0_eq (run_from_eq row12112Orientation.signs 32 29 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b362 box12112_11_gram445_run32_eq (box12112_11_gram445_run64_eq))

private def box12112_11_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram445_run64 0 0 3 6 (73918615040905) false).map Grid.toRows)
private def box12112_11_gram445_left : Option (Grid 12) := box12112_11_gram445_leftRows.map Grid.ofRows
private theorem box12112_11_gram445_left_eq : splitChild? row12112Orientation.signs box12112_11_gram445_run64 0 0 3 6 (73918615040905) false = box12112_11_gram445_left := by decide +kernel

private def box12112_11_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram445_run64 0 0 3 6 (73918615040905) true).map Grid.toRows)
private def box12112_11_gram445_right : Option (Grid 12) := box12112_11_gram445_rightRows.map Grid.ofRows
private theorem box12112_11_gram445_right_eq : splitChild? row12112Orientation.signs box12112_11_gram445_run64 0 0 3 6 (73918615040905) true = box12112_11_gram445_right := by decide +kernel

private def box12112_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram445_left.bind (run row12112Orientation.signs 18 0x21b7b1a57285a19482b3b873b5637563b26376b2b3729172b362a1526532713251322130))).map Grid.toRows)
private def box12112_11_gram446_run0 : Option (Grid 12) := box12112_11_gram446_run0Rows.map Grid.ofRows
private theorem box12112_11_gram446_run0_eq : (box12112_11_gram445_left.bind (run row12112Orientation.signs 18 0x21b7b1a57285a19482b3b873b5637563b26376b2b3729172b362a1526532713251322130)) = box12112_11_gram446_run0 := by decide +kernel

private theorem box12112_11_gram446_run : box12112_11_gram445_left.bind (run row12112Orientation.signs 18 0x21b7b1a57285a19482b3b873b5637563b26376b2b3729172b362a1526532713251322130) = box12112_11_gram446_run0 :=
  box12112_11_gram446_run0_eq

def box12112_11_gram446 : Tree 12 := .close 18 0x21b7b1a57285a19482b3b873b5637563b26376b2b3729172b362a1526532713251322130
private theorem box12112_11_gram446_checked : box12112_11_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram445_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram446_run (by decide +kernel)

private def box12112_11_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram445_right.bind (run row12112Orientation.signs 11 0xb1a5a194b583b8739172b362a152b132713251322130))).map Grid.toRows)
private def box12112_11_gram447_run0 : Option (Grid 12) := box12112_11_gram447_run0Rows.map Grid.ofRows
private theorem box12112_11_gram447_run0_eq : (box12112_11_gram445_right.bind (run row12112Orientation.signs 11 0xb1a5a194b583b8739172b362a152b132713251322130)) = box12112_11_gram447_run0 := by decide +kernel

private theorem box12112_11_gram447_run : box12112_11_gram445_right.bind (run row12112Orientation.signs 11 0xb1a5a194b583b8739172b362a152b132713251322130) = box12112_11_gram447_run0 :=
  box12112_11_gram447_run0_eq

def box12112_11_gram447 : Tree 12 := .close 11 0xb1a5a194b583b8739172b362a152b132713251322130
private theorem box12112_11_gram447_checked : box12112_11_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram447_run (by decide +kernel)

def box12112_11_gram445 : Tree 12 := .split 93 0xa2b832b6728582b372b3b8737563b26376b2b372b362653232b6a8b5728582b372b3b8737563b26376b2b372b362728582b372b3b8737563b2637263b372b362728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b2637263516351b2b372b362b13275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b173b263b372b36272857563b2637263b362b3877683b873b263b36265326132 3 6 (73918615040905) box12112_11_gram446 box12112_11_gram447
private theorem box12112_11_gram445_checked : box12112_11_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram445_run box12112_11_gram445_left_eq box12112_11_gram445_right_eq box12112_11_gram446_checked box12112_11_gram447_checked

private def box12112_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram444_right.bind (run row12112Orientation.signs 24 0xb372b36232b7728582b3b263b372b3627532728572b3b8737563b2637263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_11_gram448_run0 : Option (Grid 12) := box12112_11_gram448_run0Rows.map Grid.ofRows
private theorem box12112_11_gram448_run0_eq : (box12112_11_gram444_right.bind (run row12112Orientation.signs 24 0xb372b36232b7728582b3b263b372b3627532728572b3b8737563b2637263b372b362728576837563b2637263b3626532)) = box12112_11_gram448_run0 := by decide +kernel

private theorem box12112_11_gram448_run : box12112_11_gram444_right.bind (run row12112Orientation.signs 24 0xb372b36232b7728582b3b263b372b3627532728572b3b8737563b2637263b372b362728576837563b2637263b3626532) = box12112_11_gram448_run0 :=
  box12112_11_gram448_run0_eq

def box12112_11_gram448 : Tree 12 := .close 24 0xb372b36232b7728582b3b263b372b3627532728572b3b8737563b2637263b372b362728576837563b2637263b3626532
private theorem box12112_11_gram448_checked : box12112_11_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram444_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram448_run (by decide +kernel)

def box12112_11_gram444 : Tree 12 := .split 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b2632130 3 6 (85926422635378) box12112_11_gram445 box12112_11_gram448
private theorem box12112_11_gram444_checked : box12112_11_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram444_run box12112_11_gram444_left_eq box12112_11_gram444_right_eq box12112_11_gram445_checked box12112_11_gram448_checked

private def box12112_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram443_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_11_gram449_run0 : Option (Grid 12) := box12112_11_gram449_run0Rows.map Grid.ofRows
private theorem box12112_11_gram449_run0_eq : (box12112_11_gram443_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_11_gram449_run0 := by decide +kernel

private theorem box12112_11_gram449_run : box12112_11_gram443_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_11_gram449_run0 :=
  box12112_11_gram449_run0_eq

private def box12112_11_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram449_run0 0 0 3 6 (85926422635378) false).map Grid.toRows)
private def box12112_11_gram449_left : Option (Grid 12) := box12112_11_gram449_leftRows.map Grid.ofRows
private theorem box12112_11_gram449_left_eq : splitChild? row12112Orientation.signs box12112_11_gram449_run0 0 0 3 6 (85926422635378) false = box12112_11_gram449_left := by decide +kernel

private def box12112_11_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram449_run0 0 0 3 6 (85926422635378) true).map Grid.toRows)
private def box12112_11_gram449_right : Option (Grid 12) := box12112_11_gram449_rightRows.map Grid.ofRows
private theorem box12112_11_gram449_right_eq : splitChild? row12112Orientation.signs box12112_11_gram449_run0 0 0 3 6 (85926422635378) true = box12112_11_gram449_right := by decide +kernel

private def box12112_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram449_left.bind (run row12112Orientation.signs 8 0x7563726351327683b263516265326132))).map Grid.toRows)
private def box12112_11_gram450_run0 : Option (Grid 12) := box12112_11_gram450_run0Rows.map Grid.ofRows
private theorem box12112_11_gram450_run0_eq : (box12112_11_gram449_left.bind (run row12112Orientation.signs 8 0x7563726351327683b263516265326132)) = box12112_11_gram450_run0 := by decide +kernel

private theorem box12112_11_gram450_run : box12112_11_gram449_left.bind (run row12112Orientation.signs 8 0x7563726351327683b263516265326132) = box12112_11_gram450_run0 :=
  box12112_11_gram450_run0_eq

private def box12112_11_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram450_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram450_left : Option (Grid 12) := box12112_11_gram450_leftRows.map Grid.ofRows
private theorem box12112_11_gram450_left_eq : splitChild? row12112Orientation.signs box12112_11_gram450_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram450_left := by decide +kernel

private def box12112_11_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram450_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram450_right : Option (Grid 12) := box12112_11_gram450_rightRows.map Grid.ofRows
private theorem box12112_11_gram450_right_eq : splitChild? row12112Orientation.signs box12112_11_gram450_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram450_right := by decide +kernel

private def box12112_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram450_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b372b263b372b16275217285b263b372752172857283))).map Grid.toRows)
private def box12112_11_gram451_run0 : Option (Grid 12) := box12112_11_gram451_run0Rows.map Grid.ofRows
private theorem box12112_11_gram451_run0_eq : (box12112_11_gram450_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b372b263b372b16275217285b263b372752172857283)) = box12112_11_gram451_run0 := by decide +kernel

private theorem box12112_11_gram451_run : box12112_11_gram450_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b372b263b372b16275217285b263b372752172857283) = box12112_11_gram451_run0 :=
  box12112_11_gram451_run0_eq

private def box12112_11_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram451_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram451_left : Option (Grid 12) := box12112_11_gram451_leftRows.map Grid.ofRows
private theorem box12112_11_gram451_left_eq : splitChild? row12112Orientation.signs box12112_11_gram451_run0 0 0 2 3 (63111116368393) false = box12112_11_gram451_left := by decide +kernel

private def box12112_11_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram451_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram451_right : Option (Grid 12) := box12112_11_gram451_rightRows.map Grid.ofRows
private theorem box12112_11_gram451_right_eq : splitChild? row12112Orientation.signs box12112_11_gram451_run0 0 0 2 3 (63111116368393) true = box12112_11_gram451_right := by decide +kernel

private def box12112_11_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram451_left.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab563b263b372b172a152a2b1b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130))).map Grid.toRows)
private def box12112_11_gram452_run0 : Option (Grid 12) := box12112_11_gram452_run0Rows.map Grid.ofRows
private theorem box12112_11_gram452_run0_eq : (box12112_11_gram451_left.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab563b263b372b172a152a2b1b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130)) = box12112_11_gram452_run0 := by decide +kernel

private theorem box12112_11_gram452_run : box12112_11_gram451_left.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab563b263b372b172a152a2b1b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130) = box12112_11_gram452_run0 :=
  box12112_11_gram452_run0_eq

def box12112_11_gram452 : Tree 12 := .close 28 0xb1a2a152a2b1a25151bab563b263b372b172a152a2b1b1a57285a1947283b563b263b372b172b36291627532653271326132513292712130
private theorem box12112_11_gram452_checked : box12112_11_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram452_run (by decide +kernel)

private def box12112_11_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram451_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a172a2b1a251b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_11_gram453_run0 : Option (Grid 12) := box12112_11_gram453_run0Rows.map Grid.ofRows
private theorem box12112_11_gram453_run0_eq : (box12112_11_gram451_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a172a2b1a251b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130)) = box12112_11_gram453_run0 := by decide +kernel

private theorem box12112_11_gram453_run : box12112_11_gram451_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a172a2b1a251b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130) = box12112_11_gram453_run0 :=
  box12112_11_gram453_run0_eq

def box12112_11_gram453 : Tree 12 := .close 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a172a2b1a251b321b1a57285a19472837183b563b263b372b172916281527532653281326132513292712130
private theorem box12112_11_gram453_checked : box12112_11_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram453_run (by decide +kernel)

def box12112_11_gram451 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372b263b372b263b372b16275217285b263b372752172857283 2 3 (63111116368393) box12112_11_gram452 box12112_11_gram453
private theorem box12112_11_gram451_checked : box12112_11_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram450_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram451_run box12112_11_gram451_left_eq box12112_11_gram451_right_eq box12112_11_gram452_checked box12112_11_gram453_checked

private def box12112_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram450_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_11_gram454_run0 : Option (Grid 12) := box12112_11_gram454_run0Rows.map Grid.ofRows
private theorem box12112_11_gram454_run0_eq : (box12112_11_gram450_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_11_gram454_run0 := by decide +kernel

private theorem box12112_11_gram454_run : box12112_11_gram450_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_11_gram454_run0 :=
  box12112_11_gram454_run0_eq

private def box12112_11_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram454_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram454_left : Option (Grid 12) := box12112_11_gram454_leftRows.map Grid.ofRows
private theorem box12112_11_gram454_left_eq : splitChild? row12112Orientation.signs box12112_11_gram454_run0 0 0 2 3 (63111116368393) false = box12112_11_gram454_left := by decide +kernel

private def box12112_11_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram454_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram454_right : Option (Grid 12) := box12112_11_gram454_rightRows.map Grid.ofRows
private theorem box12112_11_gram454_right_eq : splitChild? row12112Orientation.signs box12112_11_gram454_run0 0 0 2 3 (63111116368393) true = box12112_11_gram454_right := by decide +kernel

private def box12112_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram454_left.bind (run row12112Orientation.signs 19 0x312021b7b1a5b563b263b3727132b165a1947283b2637263b372916265326132513292712130))).map Grid.toRows)
private def box12112_11_gram455_run0 : Option (Grid 12) := box12112_11_gram455_run0Rows.map Grid.ofRows
private theorem box12112_11_gram455_run0_eq : (box12112_11_gram454_left.bind (run row12112Orientation.signs 19 0x312021b7b1a5b563b263b3727132b165a1947283b2637263b372916265326132513292712130)) = box12112_11_gram455_run0 := by decide +kernel

private theorem box12112_11_gram455_run : box12112_11_gram454_left.bind (run row12112Orientation.signs 19 0x312021b7b1a5b563b263b3727132b165a1947283b2637263b372916265326132513292712130) = box12112_11_gram455_run0 :=
  box12112_11_gram455_run0_eq

def box12112_11_gram455 : Tree 12 := .close 19 0x312021b7b1a5b563b263b3727132b165a1947283b2637263b372916265326132513292712130
private theorem box12112_11_gram455_checked : box12112_11_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram455_run (by decide +kernel)

private def box12112_11_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram454_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b17275bab563b263b372a7217285b263b372a25175217285a19472837563b263b162916265326132513292712130))).map Grid.toRows)
private def box12112_11_gram456_run0 : Option (Grid 12) := box12112_11_gram456_run0Rows.map Grid.ofRows
private theorem box12112_11_gram456_run0_eq : (box12112_11_gram454_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b17275bab563b263b372a7217285b263b372a25175217285a19472837563b263b162916265326132513292712130)) = box12112_11_gram456_run0 := by decide +kernel

private def box12112_11_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram456_run0.bind (run row12112Orientation.signs 11 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372))).map Grid.toRows)
private def box12112_11_gram456_run32 : Option (Grid 12) := box12112_11_gram456_run32Rows.map Grid.ofRows
private theorem box12112_11_gram456_run32_eq : (box12112_11_gram456_run0.bind (run row12112Orientation.signs 11 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372)) = box12112_11_gram456_run32 := by decide +kernel

private theorem box12112_11_gram456_run : box12112_11_gram454_right.bind (run row12112Orientation.signs 43 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b17275bab563b263b372a7217285b263b372a25175217285a19472837563b263b162916265326132513292712130) = box12112_11_gram456_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b17275bab563b263b372a7217285b263b372a25175217285a19472837563b263b162916265326132513292712130 box12112_11_gram456_run0_eq (box12112_11_gram456_run32_eq)

def box12112_11_gram456 : Tree 12 := .close 43 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b17275bab563b263b372a7217285b263b372a25175217285a19472837563b263b162916265326132513292712130
private theorem box12112_11_gram456_checked : box12112_11_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram456_run (by decide +kernel)

def box12112_11_gram454 : Tree 12 := .split 1 0x7285 2 3 (63111116368393) box12112_11_gram455 box12112_11_gram456
private theorem box12112_11_gram454_checked : box12112_11_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram450_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram454_run box12112_11_gram454_left_eq box12112_11_gram454_right_eq box12112_11_gram455_checked box12112_11_gram456_checked

def box12112_11_gram450 : Tree 12 := .split 8 0x7563726351327683b263516265326132 2 8 (-136074157382388) box12112_11_gram451 box12112_11_gram454
private theorem box12112_11_gram450_checked : box12112_11_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram449_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram450_run box12112_11_gram450_left_eq box12112_11_gram450_right_eq box12112_11_gram451_checked box12112_11_gram454_checked

private def box12112_11_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram449_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_11_gram457_run0 : Option (Grid 12) := box12112_11_gram457_run0Rows.map Grid.ofRows
private theorem box12112_11_gram457_run0_eq : (box12112_11_gram449_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_11_gram457_run0 := by decide +kernel

private theorem box12112_11_gram457_run : box12112_11_gram449_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_11_gram457_run0 :=
  box12112_11_gram457_run0_eq

private def box12112_11_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram457_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram457_left : Option (Grid 12) := box12112_11_gram457_leftRows.map Grid.ofRows
private theorem box12112_11_gram457_left_eq : splitChild? row12112Orientation.signs box12112_11_gram457_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram457_left := by decide +kernel

private def box12112_11_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram457_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram457_right : Option (Grid 12) := box12112_11_gram457_rightRows.map Grid.ofRows
private theorem box12112_11_gram457_right_eq : splitChild? row12112Orientation.signs box12112_11_gram457_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram457_right := by decide +kernel

private def box12112_11_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram457_left.bind (run row12112Orientation.signs 10 0xb263b372b362b263b372b263b372b26372857283))).map Grid.toRows)
private def box12112_11_gram458_run0 : Option (Grid 12) := box12112_11_gram458_run0Rows.map Grid.ofRows
private theorem box12112_11_gram458_run0_eq : (box12112_11_gram457_left.bind (run row12112Orientation.signs 10 0xb263b372b362b263b372b263b372b26372857283)) = box12112_11_gram458_run0 := by decide +kernel

private theorem box12112_11_gram458_run : box12112_11_gram457_left.bind (run row12112Orientation.signs 10 0xb263b372b362b263b372b263b372b26372857283) = box12112_11_gram458_run0 :=
  box12112_11_gram458_run0_eq

private def box12112_11_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram458_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram458_left : Option (Grid 12) := box12112_11_gram458_leftRows.map Grid.ofRows
private theorem box12112_11_gram458_left_eq : splitChild? row12112Orientation.signs box12112_11_gram458_run0 0 0 2 3 (63111116368393) false = box12112_11_gram458_left := by decide +kernel

private def box12112_11_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram458_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram458_right : Option (Grid 12) := box12112_11_gram458_rightRows.map Grid.ofRows
private theorem box12112_11_gram458_right_eq : splitChild? row12112Orientation.signs box12112_11_gram458_run0 0 0 2 3 (63111116368393) true = box12112_11_gram458_right := by decide +kernel

private def box12112_11_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram458_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b183b8738173b56381b271b2b3729172a152b321a2b8a8b5b1a57285a19472b3b873b5637563b263b372b362916281526532b1326132513292712130))).map Grid.toRows)
private def box12112_11_gram459_run0 : Option (Grid 12) := box12112_11_gram459_run0Rows.map Grid.ofRows
private theorem box12112_11_gram459_run0_eq : (box12112_11_gram458_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b183b8738173b56381b271b2b3729172a152b321a2b8a8b5b1a57285a19472b3b873b5637563b263b372b362916281526532b1326132513292712130)) = box12112_11_gram459_run0 := by decide +kernel

private def box12112_11_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram459_run0.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_11_gram459_run32 : Option (Grid 12) := box12112_11_gram459_run32Rows.map Grid.ofRows
private theorem box12112_11_gram459_run32_eq : (box12112_11_gram459_run0.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_11_gram459_run32 := by decide +kernel

private theorem box12112_11_gram459_run : box12112_11_gram458_left.bind (run row12112Orientation.signs 33 0xb1a5a194b583b183b8738173b56381b271b2b3729172a152b321a2b8a8b5b1a57285a19472b3b873b5637563b263b372b362916281526532b1326132513292712130) = box12112_11_gram459_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a5a194b583b183b8738173b56381b271b2b3729172a152b321a2b8a8b5b1a57285a19472b3b873b5637563b263b372b362916281526532b1326132513292712130 box12112_11_gram459_run0_eq (box12112_11_gram459_run32_eq)

def box12112_11_gram459 : Tree 12 := .close 33 0xb1a5a194b583b183b8738173b56381b271b2b3729172a152b321a2b8a8b5b1a57285a19472b3b873b5637563b263b372b362916281526532b1326132513292712130
private theorem box12112_11_gram459_checked : box12112_11_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram459_run (by decide +kernel)

private def box12112_11_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram458_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a5a19472837183b563b263b372b172b3629162815281326132513292712130))).map Grid.toRows)
private def box12112_11_gram460_run0 : Option (Grid 12) := box12112_11_gram460_run0Rows.map Grid.ofRows
private theorem box12112_11_gram460_run0_eq : (box12112_11_gram458_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a5a19472837183b563b263b372b172b3629162815281326132513292712130)) = box12112_11_gram460_run0 := by decide +kernel

private theorem box12112_11_gram460_run : box12112_11_gram458_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a5a19472837183b563b263b372b172b3629162815281326132513292712130) = box12112_11_gram460_run0 :=
  box12112_11_gram460_run0_eq

def box12112_11_gram460 : Tree 12 := .close 26 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a5a19472837183b563b263b372b172b3629162815281326132513292712130
private theorem box12112_11_gram460_checked : box12112_11_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram460_run (by decide +kernel)

def box12112_11_gram458 : Tree 12 := .split 10 0xb263b372b362b263b372b263b372b26372857283 2 3 (63111116368393) box12112_11_gram459 box12112_11_gram460
private theorem box12112_11_gram458_checked : box12112_11_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram458_run box12112_11_gram458_left_eq box12112_11_gram458_right_eq box12112_11_gram459_checked box12112_11_gram460_checked

private def box12112_11_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram457_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_11_gram461_run0 : Option (Grid 12) := box12112_11_gram461_run0Rows.map Grid.ofRows
private theorem box12112_11_gram461_run0_eq : (box12112_11_gram457_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263)) = box12112_11_gram461_run0 := by decide +kernel

private theorem box12112_11_gram461_run : box12112_11_gram457_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263) = box12112_11_gram461_run0 :=
  box12112_11_gram461_run0_eq

private def box12112_11_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram461_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram461_left : Option (Grid 12) := box12112_11_gram461_leftRows.map Grid.ofRows
private theorem box12112_11_gram461_left_eq : splitChild? row12112Orientation.signs box12112_11_gram461_run0 0 0 2 3 (63111116368393) false = box12112_11_gram461_left := by decide +kernel

private def box12112_11_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram461_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram461_right : Option (Grid 12) := box12112_11_gram461_rightRows.map Grid.ofRows
private theorem box12112_11_gram461_right_eq : splitChild? row12112Orientation.signs box12112_11_gram461_run0 0 0 2 3 (63111116368393) true = box12112_11_gram461_right := by decide +kernel

private def box12112_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram461_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b5837283b873b563b263b372b3629162653271326132513292712130))).map Grid.toRows)
private def box12112_11_gram462_run0 : Option (Grid 12) := box12112_11_gram462_run0Rows.map Grid.ofRows
private theorem box12112_11_gram462_run0_eq : (box12112_11_gram461_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b5837283b873b563b263b372b3629162653271326132513292712130)) = box12112_11_gram462_run0 := by decide +kernel

private theorem box12112_11_gram462_run : box12112_11_gram461_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b5837283b873b563b263b372b3629162653271326132513292712130) = box12112_11_gram462_run0 :=
  box12112_11_gram462_run0_eq

def box12112_11_gram462 : Tree 12 := .close 17 0x21b7b1a5a194b5837283b873b563b263b372b3629162653271326132513292712130
private theorem box12112_11_gram462_checked : box12112_11_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram462_run (by decide +kernel)

private def box12112_11_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram461_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a472b37183a1b281b2b372b172a152a2b14391a2514210b1a57285a1947183b873b5637563b26372638163b372b172b36293629162815265326132513292712130))).map Grid.toRows)
private def box12112_11_gram463_run0 : Option (Grid 12) := box12112_11_gram463_run0Rows.map Grid.ofRows
private theorem box12112_11_gram463_run0_eq : (box12112_11_gram461_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a472b37183a1b281b2b372b172a152a2b14391a2514210b1a57285a1947183b873b5637563b26372638163b372b172b36293629162815265326132513292712130)) = box12112_11_gram463_run0 := by decide +kernel

private def box12112_11_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram463_run0.bind (run row12112Orientation.signs 14 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a4))).map Grid.toRows)
private def box12112_11_gram463_run32 : Option (Grid 12) := box12112_11_gram463_run32Rows.map Grid.ofRows
private theorem box12112_11_gram463_run32_eq : (box12112_11_gram463_run0.bind (run row12112Orientation.signs 14 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a4)) = box12112_11_gram463_run32 := by decide +kernel

private theorem box12112_11_gram463_run : box12112_11_gram461_right.bind (run row12112Orientation.signs 46 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a472b37183a1b281b2b372b172a152a2b14391a2514210b1a57285a1947183b873b5637563b26372638163b372b172b36293629162815265326132513292712130) = box12112_11_gram463_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a472b37183a1b281b2b372b172a152a2b14391a2514210b1a57285a1947183b873b5637563b26372638163b372b172b36293629162815265326132513292712130 box12112_11_gram463_run0_eq (box12112_11_gram463_run32_eq)

def box12112_11_gram463 : Tree 12 := .close 46 0xb142b432b13242b1b2a142a142919271a2514251432151ba42a591a472b37183a1b281b2b372b172a152a2b14391a2514210b1a57285a1947183b873b5637563b26372638163b372b172b36293629162815265326132513292712130
private theorem box12112_11_gram463_checked : box12112_11_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram463_run (by decide +kernel)

def box12112_11_gram461 : Tree 12 := .split 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263 2 3 (63111116368393) box12112_11_gram462 box12112_11_gram463
private theorem box12112_11_gram461_checked : box12112_11_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram457_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram461_run box12112_11_gram461_left_eq box12112_11_gram461_right_eq box12112_11_gram462_checked box12112_11_gram463_checked

def box12112_11_gram457 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-136074157382388) box12112_11_gram458 box12112_11_gram461
private theorem box12112_11_gram457_checked : box12112_11_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram449_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram457_run box12112_11_gram457_left_eq box12112_11_gram457_right_eq box12112_11_gram458_checked box12112_11_gram461_checked

def box12112_11_gram449 : Tree 12 := .split 1 0x2130 3 6 (85926422635378) box12112_11_gram450 box12112_11_gram457
private theorem box12112_11_gram449_checked : box12112_11_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram449_run box12112_11_gram449_left_eq box12112_11_gram449_right_eq box12112_11_gram450_checked box12112_11_gram457_checked

def box12112_11_gram443 : Tree 12 := .split 1 0x6582 2 3 (48581940485434) box12112_11_gram444 box12112_11_gram449
private theorem box12112_11_gram443_checked : box12112_11_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram443_run box12112_11_gram443_left_eq box12112_11_gram443_right_eq box12112_11_gram444_checked box12112_11_gram449_checked

def box12112_11_gram431 : Tree 12 := .split 1 0x6130 2 8 (-159384271114962) box12112_11_gram432 box12112_11_gram443
theorem box12112_11_gram431_checked : box12112_11_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram355_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram431_run box12112_11_gram431_left_eq box12112_11_gram431_right_eq box12112_11_gram432_checked box12112_11_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
