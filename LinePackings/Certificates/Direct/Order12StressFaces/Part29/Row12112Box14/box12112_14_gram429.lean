module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram428_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_14_gram429_run0 : Option (Grid 12) := box12112_14_gram429_run0Rows.map Grid.ofRows
private theorem box12112_14_gram429_run0_eq : (box12112_14_gram428_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_14_gram429_run0 := by decide +kernel

private theorem box12112_14_gram429_run : box12112_14_gram428_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_14_gram429_run0 :=
  box12112_14_gram429_run0_eq

private def box12112_14_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram429_run0 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram429_left : Option (Grid 12) := box12112_14_gram429_leftRows.map Grid.ofRows
private theorem box12112_14_gram429_left_eq : splitChild? row12112Orientation.signs box12112_14_gram429_run0 0 0 3 6 (39037442363796) false = box12112_14_gram429_left := by decide +kernel

private def box12112_14_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram429_run0 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram429_right : Option (Grid 12) := box12112_14_gram429_rightRows.map Grid.ofRows
private theorem box12112_14_gram429_right_eq : splitChild? row12112Orientation.signs box12112_14_gram429_run0 0 0 3 6 (39037442363796) true = box12112_14_gram429_right := by decide +kernel

private def box12112_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram429_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_14_gram430_run0 : Option (Grid 12) := box12112_14_gram430_run0Rows.map Grid.ofRows
private theorem box12112_14_gram430_run0_eq : (box12112_14_gram429_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_14_gram430_run0 := by decide +kernel

private theorem box12112_14_gram430_run : box12112_14_gram429_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_14_gram430_run0 :=
  box12112_14_gram430_run0_eq

private def box12112_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram430_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram430_left : Option (Grid 12) := box12112_14_gram430_leftRows.map Grid.ofRows
private theorem box12112_14_gram430_left_eq : splitChild? row12112Orientation.signs box12112_14_gram430_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram430_left := by decide +kernel

private def box12112_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram430_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram430_right : Option (Grid 12) := box12112_14_gram430_rightRows.map Grid.ofRows
private theorem box12112_14_gram430_right_eq : splitChild? row12112Orientation.signs box12112_14_gram430_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram430_right := by decide +kernel

private def box12112_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram430_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_14_gram431_run0 : Option (Grid 12) := box12112_14_gram431_run0Rows.map Grid.ofRows
private theorem box12112_14_gram431_run0_eq : (box12112_14_gram430_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_14_gram431_run0 := by decide +kernel

private theorem box12112_14_gram431_run : box12112_14_gram430_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_14_gram431_run0 :=
  box12112_14_gram431_run0_eq

private def box12112_14_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram431_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram431_left : Option (Grid 12) := box12112_14_gram431_leftRows.map Grid.ofRows
private theorem box12112_14_gram431_left_eq : splitChild? row12112Orientation.signs box12112_14_gram431_run0 0 0 2 3 (35287065292926) false = box12112_14_gram431_left := by decide +kernel

private def box12112_14_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram431_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram431_right : Option (Grid 12) := box12112_14_gram431_rightRows.map Grid.ofRows
private theorem box12112_14_gram431_right_eq : splitChild? row12112Orientation.signs box12112_14_gram431_run0 0 0 2 3 (35287065292926) true = box12112_14_gram431_right := by decide +kernel

private def box12112_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram431_left.bind (run row12112Orientation.signs 22 0xb372b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263653251322130))).map Grid.toRows)
private def box12112_14_gram432_run0 : Option (Grid 12) := box12112_14_gram432_run0Rows.map Grid.ofRows
private theorem box12112_14_gram432_run0_eq : (box12112_14_gram431_left.bind (run row12112Orientation.signs 22 0xb372b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263653251322130)) = box12112_14_gram432_run0 := by decide +kernel

private theorem box12112_14_gram432_run : box12112_14_gram431_left.bind (run row12112Orientation.signs 22 0xb372b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263653251322130) = box12112_14_gram432_run0 :=
  box12112_14_gram432_run0_eq

private def box12112_14_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram432_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram432_left : Option (Grid 12) := box12112_14_gram432_leftRows.map Grid.ofRows
private theorem box12112_14_gram432_left_eq : splitChild? row12112Orientation.signs box12112_14_gram432_run0 0 0 3 6 (27071641644031) false = box12112_14_gram432_left := by decide +kernel

private def box12112_14_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram432_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram432_right : Option (Grid 12) := box12112_14_gram432_rightRows.map Grid.ofRows
private theorem box12112_14_gram432_right_eq : splitChild? row12112Orientation.signs box12112_14_gram432_run0 0 0 3 6 (27071641644031) true = box12112_14_gram432_right := by decide +kernel

private def box12112_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram432_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a186a865a365a6b3a6b243b2b372a341423140314310726343b2a1524251403154baa2b8a8b5a3b576b3b873b563b26343b2b372b832b432425154bab563b26381635163865265326132))).map Grid.toRows)
private def box12112_14_gram433_run0 : Option (Grid 12) := box12112_14_gram433_run0Rows.map Grid.ofRows
private theorem box12112_14_gram433_run0_eq : (box12112_14_gram432_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a186a865a365a6b3a6b243b2b372a341423140314310726343b2a1524251403154baa2b8a8b5a3b576b3b873b563b26343b2b372b832b432425154bab563b26381635163865265326132)) = box12112_14_gram433_run0 := by decide +kernel

private def box12112_14_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram433_run0.bind (run row12112Orientation.signs 9 0xb2a3a253a3414310a186a865a365a6b3a6b2))).map Grid.toRows)
private def box12112_14_gram433_run32 : Option (Grid 12) := box12112_14_gram433_run32Rows.map Grid.ofRows
private theorem box12112_14_gram433_run32_eq : (box12112_14_gram433_run0.bind (run row12112Orientation.signs 9 0xb2a3a253a3414310a186a865a365a6b3a6b2)) = box12112_14_gram433_run32 := by decide +kernel

private theorem box12112_14_gram433_run : box12112_14_gram432_left.bind (run row12112Orientation.signs 41 0xb2a3a253a3414310a186a865a365a6b3a6b243b2b372a341423140314310726343b2a1524251403154baa2b8a8b5a3b576b3b873b563b26343b2b372b832b432425154bab563b26381635163865265326132) = box12112_14_gram433_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb2a3a253a3414310a186a865a365a6b3a6b243b2b372a341423140314310726343b2a1524251403154baa2b8a8b5a3b576b3b873b563b26343b2b372b832b432425154bab563b26381635163865265326132 box12112_14_gram433_run0_eq (box12112_14_gram433_run32_eq)

def box12112_14_gram433 : Tree 12 := .close 41 0xb2a3a253a3414310a186a865a365a6b3a6b243b2b372a341423140314310726343b2a1524251403154baa2b8a8b5a3b576b3b873b563b26343b2b372b832b432425154bab563b26381635163865265326132
private theorem box12112_14_gram433_checked : box12112_14_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram432_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram433_run (by decide +kernel)

private def box12112_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram432_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b26351636132))).map Grid.toRows)
private def box12112_14_gram434_run0 : Option (Grid 12) := box12112_14_gram434_run0Rows.map Grid.ofRows
private theorem box12112_14_gram434_run0_eq : (box12112_14_gram432_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b26351636132)) = box12112_14_gram434_run0 := by decide +kernel

private theorem box12112_14_gram434_run : box12112_14_gram432_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b26351636132) = box12112_14_gram434_run0 :=
  box12112_14_gram434_run0_eq

def box12112_14_gram434 : Tree 12 := .close 26 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b26351636132
private theorem box12112_14_gram434_checked : box12112_14_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram434_run (by decide +kernel)

def box12112_14_gram432 : Tree 12 := .split 22 0xb372b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263653251322130 3 6 (27071641644031) box12112_14_gram433 box12112_14_gram434
private theorem box12112_14_gram432_checked : box12112_14_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram431_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram432_run box12112_14_gram432_left_eq box12112_14_gram432_right_eq box12112_14_gram433_checked box12112_14_gram434_checked

private def box12112_14_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram431_right.bind (run row12112Orientation.signs 12 0x72857532728575327285752172857283b162613251322130))).map Grid.toRows)
private def box12112_14_gram435_run0 : Option (Grid 12) := box12112_14_gram435_run0Rows.map Grid.ofRows
private theorem box12112_14_gram435_run0_eq : (box12112_14_gram431_right.bind (run row12112Orientation.signs 12 0x72857532728575327285752172857283b162613251322130)) = box12112_14_gram435_run0 := by decide +kernel

private theorem box12112_14_gram435_run : box12112_14_gram431_right.bind (run row12112Orientation.signs 12 0x72857532728575327285752172857283b162613251322130) = box12112_14_gram435_run0 :=
  box12112_14_gram435_run0_eq

private def box12112_14_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram435_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram435_left : Option (Grid 12) := box12112_14_gram435_leftRows.map Grid.ofRows
private theorem box12112_14_gram435_left_eq : splitChild? row12112Orientation.signs box12112_14_gram435_run0 0 0 3 6 (27071641644031) false = box12112_14_gram435_left := by decide +kernel

private def box12112_14_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram435_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram435_right : Option (Grid 12) := box12112_14_gram435_rightRows.map Grid.ofRows
private theorem box12112_14_gram435_right_eq : splitChild? row12112Orientation.signs box12112_14_gram435_run0 0 0 3 6 (27071641644031) true = box12112_14_gram435_right := by decide +kernel

private def box12112_14_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram435_left.bind (run row12112Orientation.signs 16 0xb132b372b563b263b372b263b372b263b372b263b37293629271b26365327132))).map Grid.toRows)
private def box12112_14_gram436_run0 : Option (Grid 12) := box12112_14_gram436_run0Rows.map Grid.ofRows
private theorem box12112_14_gram436_run0_eq : (box12112_14_gram435_left.bind (run row12112Orientation.signs 16 0xb132b372b563b263b372b263b372b263b372b263b37293629271b26365327132)) = box12112_14_gram436_run0 := by decide +kernel

private theorem box12112_14_gram436_run : box12112_14_gram435_left.bind (run row12112Orientation.signs 16 0xb132b372b563b263b372b263b372b263b372b263b37293629271b26365327132) = box12112_14_gram436_run0 :=
  box12112_14_gram436_run0_eq

private def box12112_14_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram436_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram436_left : Option (Grid 12) := box12112_14_gram436_leftRows.map Grid.ofRows
private theorem box12112_14_gram436_left_eq : splitChild? row12112Orientation.signs box12112_14_gram436_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram436_left := by decide +kernel

private def box12112_14_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram436_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram436_right : Option (Grid 12) := box12112_14_gram436_rightRows.map Grid.ofRows
private theorem box12112_14_gram436_right_eq : splitChild? row12112Orientation.signs box12112_14_gram436_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram436_right := by decide +kernel

private def box12112_14_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram436_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_14_gram437_run0 : Option (Grid 12) := box12112_14_gram437_run0Rows.map Grid.ofRows
private theorem box12112_14_gram437_run0_eq : (box12112_14_gram436_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_14_gram437_run0 := by decide +kernel

private theorem box12112_14_gram437_run : box12112_14_gram436_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_14_gram437_run0 :=
  box12112_14_gram437_run0_eq

def box12112_14_gram437 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_14_gram437_checked : box12112_14_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram436_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram437_run (by decide +kernel)

private def box12112_14_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram436_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b372a1527132a2b1b1a5a194728391838132))).map Grid.toRows)
private def box12112_14_gram438_run0 : Option (Grid 12) := box12112_14_gram438_run0Rows.map Grid.ofRows
private theorem box12112_14_gram438_run0_eq : (box12112_14_gram436_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b372a1527132a2b1b1a5a194728391838132)) = box12112_14_gram438_run0 := by decide +kernel

private theorem box12112_14_gram438_run : box12112_14_gram436_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b372a1527132a2b1b1a5a194728391838132) = box12112_14_gram438_run0 :=
  box12112_14_gram438_run0_eq

def box12112_14_gram438 : Tree 12 := .close 13 0x21b7b1a5b563b263b372a1527132a2b1b1a5a194728391838132
private theorem box12112_14_gram438_checked : box12112_14_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram438_run (by decide +kernel)

def box12112_14_gram436 : Tree 12 := .split 16 0xb132b372b563b263b372b263b372b263b372b263b37293629271b26365327132 2 8 (-148617386513094) box12112_14_gram437 box12112_14_gram438
private theorem box12112_14_gram436_checked : box12112_14_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram436_run box12112_14_gram436_left_eq box12112_14_gram436_right_eq box12112_14_gram437_checked box12112_14_gram438_checked

private def box12112_14_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram435_right.bind (run row12112Orientation.signs 13 0xb132b372b563b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_14_gram439_run0 : Option (Grid 12) := box12112_14_gram439_run0Rows.map Grid.ofRows
private theorem box12112_14_gram439_run0_eq : (box12112_14_gram435_right.bind (run row12112Orientation.signs 13 0xb132b372b563b263b372b263b372b263b372b263936265329271)) = box12112_14_gram439_run0 := by decide +kernel

private theorem box12112_14_gram439_run : box12112_14_gram435_right.bind (run row12112Orientation.signs 13 0xb132b372b563b263b372b263b372b263b372b263936265329271) = box12112_14_gram439_run0 :=
  box12112_14_gram439_run0_eq

private def box12112_14_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram439_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram439_left : Option (Grid 12) := box12112_14_gram439_leftRows.map Grid.ofRows
private theorem box12112_14_gram439_left_eq : splitChild? row12112Orientation.signs box12112_14_gram439_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram439_left := by decide +kernel

private def box12112_14_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram439_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram439_right : Option (Grid 12) := box12112_14_gram439_rightRows.map Grid.ofRows
private theorem box12112_14_gram439_right_eq : splitChild? row12112Orientation.signs box12112_14_gram439_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram439_right := by decide +kernel

private def box12112_14_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram439_left.bind (run row12112Orientation.signs 10 0xa052a2b1a051502151bab1a5a194918350828132))).map Grid.toRows)
private def box12112_14_gram440_run0 : Option (Grid 12) := box12112_14_gram440_run0Rows.map Grid.ofRows
private theorem box12112_14_gram440_run0_eq : (box12112_14_gram439_left.bind (run row12112Orientation.signs 10 0xa052a2b1a051502151bab1a5a194918350828132)) = box12112_14_gram440_run0 := by decide +kernel

private theorem box12112_14_gram440_run : box12112_14_gram439_left.bind (run row12112Orientation.signs 10 0xa052a2b1a051502151bab1a5a194918350828132) = box12112_14_gram440_run0 :=
  box12112_14_gram440_run0_eq

def box12112_14_gram440 : Tree 12 := .close 10 0xa052a2b1a051502151bab1a5a194918350828132
private theorem box12112_14_gram440_checked : box12112_14_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram440_run (by decide +kernel)

private def box12112_14_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram439_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283))).map Grid.toRows)
private def box12112_14_gram441_run0 : Option (Grid 12) := box12112_14_gram441_run0Rows.map Grid.ofRows
private theorem box12112_14_gram441_run0_eq : (box12112_14_gram439_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283)) = box12112_14_gram441_run0 := by decide +kernel

private theorem box12112_14_gram441_run : box12112_14_gram439_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283) = box12112_14_gram441_run0 :=
  box12112_14_gram441_run0_eq

def box12112_14_gram441 : Tree 12 := .close 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283
private theorem box12112_14_gram441_checked : box12112_14_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram441_run (by decide +kernel)

def box12112_14_gram439 : Tree 12 := .split 13 0xb132b372b563b263b372b263b372b263b372b263936265329271 2 8 (-148617386513094) box12112_14_gram440 box12112_14_gram441
private theorem box12112_14_gram439_checked : box12112_14_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram435_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram439_run box12112_14_gram439_left_eq box12112_14_gram439_right_eq box12112_14_gram440_checked box12112_14_gram441_checked

def box12112_14_gram435 : Tree 12 := .split 12 0x72857532728575327285752172857283b162613251322130 3 6 (27071641644031) box12112_14_gram436 box12112_14_gram439
private theorem box12112_14_gram435_checked : box12112_14_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram435_run box12112_14_gram435_left_eq box12112_14_gram435_right_eq box12112_14_gram436_checked box12112_14_gram439_checked

def box12112_14_gram431 : Tree 12 := .split 1 0xa285 2 3 (35287065292926) box12112_14_gram432 box12112_14_gram435
private theorem box12112_14_gram431_checked : box12112_14_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram431_run box12112_14_gram431_left_eq box12112_14_gram431_right_eq box12112_14_gram432_checked box12112_14_gram435_checked

private def box12112_14_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram430_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b3875386b873b8326532b263b3725386a265b173b2636532a3b75386b376768372838163863272858652))).map Grid.toRows)
private def box12112_14_gram442_run0 : Option (Grid 12) := box12112_14_gram442_run0Rows.map Grid.ofRows
private theorem box12112_14_gram442_run0_eq : (box12112_14_gram430_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b3875386b873b8326532b263b3725386a265b173b2636532a3b75386b376768372838163863272858652)) = box12112_14_gram442_run0 := by decide +kernel

private def box12112_14_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram442_run0.bind (run row12112Orientation.signs 10 0xa2b8b387a8b5b873b563b2637263b832b38776b3))).map Grid.toRows)
private def box12112_14_gram442_run32 : Option (Grid 12) := box12112_14_gram442_run32Rows.map Grid.ofRows
private theorem box12112_14_gram442_run32_eq : (box12112_14_gram442_run0.bind (run row12112Orientation.signs 10 0xa2b8b387a8b5b873b563b2637263b832b38776b3)) = box12112_14_gram442_run32 := by decide +kernel

private theorem box12112_14_gram442_run : box12112_14_gram430_right.bind (run row12112Orientation.signs 42 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b3875386b873b8326532b263b3725386a265b173b2636532a3b75386b376768372838163863272858652) = box12112_14_gram442_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b3875386b873b8326532b263b3725386a265b173b2636532a3b75386b376768372838163863272858652 box12112_14_gram442_run0_eq (box12112_14_gram442_run32_eq)

private def box12112_14_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram442_run32 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram442_left : Option (Grid 12) := box12112_14_gram442_leftRows.map Grid.ofRows
private theorem box12112_14_gram442_left_eq : splitChild? row12112Orientation.signs box12112_14_gram442_run32 0 0 2 3 (35287065292926) false = box12112_14_gram442_left := by decide +kernel

private def box12112_14_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram442_run32 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram442_right : Option (Grid 12) := box12112_14_gram442_rightRows.map Grid.ofRows
private theorem box12112_14_gram442_right_eq : splitChild? row12112Orientation.signs box12112_14_gram442_run32 0 0 2 3 (35287065292926) true = box12112_14_gram442_right := by decide +kernel

private def box12112_14_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram442_left.bind (run row12112Orientation.signs 17 0x51baa1865186a8b5b873b56381635163b372b832a63286326532b132813261322130))).map Grid.toRows)
private def box12112_14_gram443_run0 : Option (Grid 12) := box12112_14_gram443_run0Rows.map Grid.ofRows
private theorem box12112_14_gram443_run0_eq : (box12112_14_gram442_left.bind (run row12112Orientation.signs 17 0x51baa1865186a8b5b873b56381635163b372b832a63286326532b132813261322130)) = box12112_14_gram443_run0 := by decide +kernel

private theorem box12112_14_gram443_run : box12112_14_gram442_left.bind (run row12112Orientation.signs 17 0x51baa1865186a8b5b873b56381635163b372b832a63286326532b132813261322130) = box12112_14_gram443_run0 :=
  box12112_14_gram443_run0_eq

def box12112_14_gram443 : Tree 12 := .close 17 0x51baa1865186a8b5b873b56381635163b372b832a63286326532b132813261322130
private theorem box12112_14_gram443_checked : box12112_14_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram442_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram443_run (by decide +kernel)

private def box12112_14_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram442_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_14_gram444_run0 : Option (Grid 12) := box12112_14_gram444_run0Rows.map Grid.ofRows
private theorem box12112_14_gram444_run0_eq : (box12112_14_gram442_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_14_gram444_run0 := by decide +kernel

private theorem box12112_14_gram444_run : box12112_14_gram442_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_14_gram444_run0 :=
  box12112_14_gram444_run0_eq

def box12112_14_gram444 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_14_gram444_checked : box12112_14_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram442_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram444_run (by decide +kernel)

def box12112_14_gram442 : Tree 12 := .split 42 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b3875386b873b8326532b263b3725386a265b173b2636532a3b75386b376768372838163863272858652 2 3 (35287065292926) box12112_14_gram443 box12112_14_gram444
private theorem box12112_14_gram442_checked : box12112_14_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram430_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram442_run box12112_14_gram442_left_eq box12112_14_gram442_right_eq box12112_14_gram443_checked box12112_14_gram444_checked

def box12112_14_gram430 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-137029133327611) box12112_14_gram431 box12112_14_gram442
private theorem box12112_14_gram430_checked : box12112_14_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram430_run box12112_14_gram430_left_eq box12112_14_gram430_right_eq box12112_14_gram431_checked box12112_14_gram442_checked

private def box12112_14_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram429_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_14_gram445_run0 : Option (Grid 12) := box12112_14_gram445_run0Rows.map Grid.ofRows
private theorem box12112_14_gram445_run0_eq : (box12112_14_gram429_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132)) = box12112_14_gram445_run0 := by decide +kernel

private theorem box12112_14_gram445_run : box12112_14_gram429_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132) = box12112_14_gram445_run0 :=
  box12112_14_gram445_run0_eq

private def box12112_14_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram445_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram445_left : Option (Grid 12) := box12112_14_gram445_leftRows.map Grid.ofRows
private theorem box12112_14_gram445_left_eq : splitChild? row12112Orientation.signs box12112_14_gram445_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram445_left := by decide +kernel

private def box12112_14_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram445_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram445_right : Option (Grid 12) := box12112_14_gram445_rightRows.map Grid.ofRows
private theorem box12112_14_gram445_right_eq : splitChild? row12112Orientation.signs box12112_14_gram445_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram445_right := by decide +kernel

private def box12112_14_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram445_left.bind (run row12112Orientation.signs 3 0xb173a2857285))).map Grid.toRows)
private def box12112_14_gram446_run0 : Option (Grid 12) := box12112_14_gram446_run0Rows.map Grid.ofRows
private theorem box12112_14_gram446_run0_eq : (box12112_14_gram445_left.bind (run row12112Orientation.signs 3 0xb173a2857285)) = box12112_14_gram446_run0 := by decide +kernel

private theorem box12112_14_gram446_run : box12112_14_gram445_left.bind (run row12112Orientation.signs 3 0xb173a2857285) = box12112_14_gram446_run0 :=
  box12112_14_gram446_run0_eq

private def box12112_14_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram446_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram446_left : Option (Grid 12) := box12112_14_gram446_leftRows.map Grid.ofRows
private theorem box12112_14_gram446_left_eq : splitChild? row12112Orientation.signs box12112_14_gram446_run0 0 0 2 3 (35287065292926) false = box12112_14_gram446_left := by decide +kernel

private def box12112_14_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram446_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram446_right : Option (Grid 12) := box12112_14_gram446_rightRows.map Grid.ofRows
private theorem box12112_14_gram446_right_eq : splitChild? row12112Orientation.signs box12112_14_gram446_run0 0 0 2 3 (35287065292926) true = box12112_14_gram446_right := by decide +kernel

private def box12112_14_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram446_left.bind (run row12112Orientation.signs 11 0xb372b832a3b6b263b372b263b3724210728351322130))).map Grid.toRows)
private def box12112_14_gram447_run0 : Option (Grid 12) := box12112_14_gram447_run0Rows.map Grid.ofRows
private theorem box12112_14_gram447_run0_eq : (box12112_14_gram446_left.bind (run row12112Orientation.signs 11 0xb372b832a3b6b263b372b263b3724210728351322130)) = box12112_14_gram447_run0 := by decide +kernel

private theorem box12112_14_gram447_run : box12112_14_gram446_left.bind (run row12112Orientation.signs 11 0xb372b832a3b6b263b372b263b3724210728351322130) = box12112_14_gram447_run0 :=
  box12112_14_gram447_run0_eq

private def box12112_14_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram447_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram447_left : Option (Grid 12) := box12112_14_gram447_leftRows.map Grid.ofRows
private theorem box12112_14_gram447_left_eq : splitChild? row12112Orientation.signs box12112_14_gram447_run0 0 0 3 6 (51003243083561) false = box12112_14_gram447_left := by decide +kernel

private def box12112_14_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram447_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram447_right : Option (Grid 12) := box12112_14_gram447_rightRows.map Grid.ofRows
private theorem box12112_14_gram447_right_eq : splitChild? row12112Orientation.signs box12112_14_gram447_run0 0 0 3 6 (51003243083561) true = box12112_14_gram447_right := by decide +kernel

private def box12112_14_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram447_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b263516365326132))).map Grid.toRows)
private def box12112_14_gram448_run0 : Option (Grid 12) := box12112_14_gram448_run0Rows.map Grid.ofRows
private theorem box12112_14_gram448_run0_eq : (box12112_14_gram447_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b263516365326132)) = box12112_14_gram448_run0 := by decide +kernel

private theorem box12112_14_gram448_run : box12112_14_gram447_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b263516365326132) = box12112_14_gram448_run0 :=
  box12112_14_gram448_run0_eq

def box12112_14_gram448 : Tree 12 := .close 27 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b873b56343b2b372b832b432425154bab563b263516365326132
private theorem box12112_14_gram448_checked : box12112_14_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram448_run (by decide +kernel)

private def box12112_14_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram447_right.bind (run row12112Orientation.signs 21 0xb194b983b873b372b1729172b3629362b8327132213032b8928686b382b372b3b8738673b263b3627632))).map Grid.toRows)
private def box12112_14_gram449_run0 : Option (Grid 12) := box12112_14_gram449_run0Rows.map Grid.ofRows
private theorem box12112_14_gram449_run0_eq : (box12112_14_gram447_right.bind (run row12112Orientation.signs 21 0xb194b983b873b372b1729172b3629362b8327132213032b8928686b382b372b3b8738673b263b3627632)) = box12112_14_gram449_run0 := by decide +kernel

private theorem box12112_14_gram449_run : box12112_14_gram447_right.bind (run row12112Orientation.signs 21 0xb194b983b873b372b1729172b3629362b8327132213032b8928686b382b372b3b8738673b263b3627632) = box12112_14_gram449_run0 :=
  box12112_14_gram449_run0_eq

def box12112_14_gram449 : Tree 12 := .close 21 0xb194b983b873b372b1729172b3629362b8327132213032b8928686b382b372b3b8738673b263b3627632
private theorem box12112_14_gram449_checked : box12112_14_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram449_run (by decide +kernel)

def box12112_14_gram447 : Tree 12 := .split 11 0xb372b832a3b6b263b372b263b3724210728351322130 3 6 (51003243083561) box12112_14_gram448 box12112_14_gram449
private theorem box12112_14_gram447_checked : box12112_14_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram447_run box12112_14_gram447_left_eq box12112_14_gram447_right_eq box12112_14_gram448_checked box12112_14_gram449_checked

private def box12112_14_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram446_right.bind (run row12112Orientation.signs 11 0x92717285b263b37275327285b2637532728351322130))).map Grid.toRows)
private def box12112_14_gram450_run0 : Option (Grid 12) := box12112_14_gram450_run0Rows.map Grid.ofRows
private theorem box12112_14_gram450_run0_eq : (box12112_14_gram446_right.bind (run row12112Orientation.signs 11 0x92717285b263b37275327285b2637532728351322130)) = box12112_14_gram450_run0 := by decide +kernel

private theorem box12112_14_gram450_run : box12112_14_gram446_right.bind (run row12112Orientation.signs 11 0x92717285b263b37275327285b2637532728351322130) = box12112_14_gram450_run0 :=
  box12112_14_gram450_run0_eq

private def box12112_14_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram450_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram450_left : Option (Grid 12) := box12112_14_gram450_leftRows.map Grid.ofRows
private theorem box12112_14_gram450_left_eq : splitChild? row12112Orientation.signs box12112_14_gram450_run0 0 0 3 6 (51003243083561) false = box12112_14_gram450_left := by decide +kernel

private def box12112_14_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram450_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram450_right : Option (Grid 12) := box12112_14_gram450_rightRows.map Grid.ofRows
private theorem box12112_14_gram450_right_eq : splitChild? row12112Orientation.signs box12112_14_gram450_run0 0 0 3 6 (51003243083561) true = box12112_14_gram450_right := by decide +kernel

private def box12112_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram450_left.bind (run row12112Orientation.signs 9 0xb132b563b263b372b263b372b263b3729362))).map Grid.toRows)
private def box12112_14_gram451_run0 : Option (Grid 12) := box12112_14_gram451_run0Rows.map Grid.ofRows
private theorem box12112_14_gram451_run0_eq : (box12112_14_gram450_left.bind (run row12112Orientation.signs 9 0xb132b563b263b372b263b372b263b3729362)) = box12112_14_gram451_run0 := by decide +kernel

private theorem box12112_14_gram451_run : box12112_14_gram450_left.bind (run row12112Orientation.signs 9 0xb132b563b263b372b263b372b263b3729362) = box12112_14_gram451_run0 :=
  box12112_14_gram451_run0_eq

private def box12112_14_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram451_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram451_left : Option (Grid 12) := box12112_14_gram451_leftRows.map Grid.ofRows
private theorem box12112_14_gram451_left_eq : splitChild? row12112Orientation.signs box12112_14_gram451_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram451_left := by decide +kernel

private def box12112_14_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram451_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram451_right : Option (Grid 12) := box12112_14_gram451_rightRows.map Grid.ofRows
private theorem box12112_14_gram451_right_eq : splitChild? row12112Orientation.signs box12112_14_gram451_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram451_right := by decide +kernel

private def box12112_14_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram451_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949172a1527132a2b1b1a5a194728391838132))).map Grid.toRows)
private def box12112_14_gram452_run0 : Option (Grid 12) := box12112_14_gram452_run0Rows.map Grid.ofRows
private theorem box12112_14_gram452_run0_eq : (box12112_14_gram451_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949172a1527132a2b1b1a5a194728391838132)) = box12112_14_gram452_run0 := by decide +kernel

private theorem box12112_14_gram452_run : box12112_14_gram451_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949172a1527132a2b1b1a5a194728391838132) = box12112_14_gram452_run0 :=
  box12112_14_gram452_run0_eq

def box12112_14_gram452 : Tree 12 := .close 12 0x51bab1a5a1949172a1527132a2b1b1a5a194728391838132
private theorem box12112_14_gram452_checked : box12112_14_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram452_run (by decide +kernel)

private def box12112_14_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram451_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283))).map Grid.toRows)
private def box12112_14_gram453_run0 : Option (Grid 12) := box12112_14_gram453_run0Rows.map Grid.ofRows
private theorem box12112_14_gram453_run0_eq : (box12112_14_gram451_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283)) = box12112_14_gram453_run0 := by decide +kernel

private theorem box12112_14_gram453_run : box12112_14_gram451_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283) = box12112_14_gram453_run0 :=
  box12112_14_gram453_run0_eq

def box12112_14_gram453 : Tree 12 := .close 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b372917271327283
private theorem box12112_14_gram453_checked : box12112_14_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram453_run (by decide +kernel)

def box12112_14_gram451 : Tree 12 := .split 9 0xb132b563b263b372b263b372b263b3729362 2 8 (-148617386513094) box12112_14_gram452 box12112_14_gram453
private theorem box12112_14_gram451_checked : box12112_14_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram450_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram451_run box12112_14_gram451_left_eq box12112_14_gram451_right_eq box12112_14_gram452_checked box12112_14_gram453_checked

private def box12112_14_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram450_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b372a152b132a2b8a8b5b873b563b263b372b36272857563b263b372b362a1947683b263b372916265326132))).map Grid.toRows)
private def box12112_14_gram454_run0 : Option (Grid 12) := box12112_14_gram454_run0Rows.map Grid.ofRows
private theorem box12112_14_gram454_run0_eq : (box12112_14_gram450_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b372a152b132a2b8a8b5b873b563b263b372b36272857563b263b372b362a1947683b263b372916265326132)) = box12112_14_gram454_run0 := by decide +kernel

private theorem box12112_14_gram454_run : box12112_14_gram450_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b372a152b132a2b8a8b5b873b563b263b372b36272857563b263b372b362a1947683b263b372916265326132) = box12112_14_gram454_run0 :=
  box12112_14_gram454_run0_eq

def box12112_14_gram454 : Tree 12 := .close 32 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b372a152b132a2b8a8b5b873b563b263b372b36272857563b263b372b362a1947683b263b372916265326132
private theorem box12112_14_gram454_checked : box12112_14_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram450_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram454_run (by decide +kernel)

def box12112_14_gram450 : Tree 12 := .split 11 0x92717285b263b37275327285b2637532728351322130 3 6 (51003243083561) box12112_14_gram451 box12112_14_gram454
private theorem box12112_14_gram450_checked : box12112_14_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram450_run box12112_14_gram450_left_eq box12112_14_gram450_right_eq box12112_14_gram451_checked box12112_14_gram454_checked

def box12112_14_gram446 : Tree 12 := .split 3 0xb173a2857285 2 3 (35287065292926) box12112_14_gram447 box12112_14_gram450
private theorem box12112_14_gram446_checked : box12112_14_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram446_run box12112_14_gram446_left_eq box12112_14_gram446_right_eq box12112_14_gram447_checked box12112_14_gram450_checked

private def box12112_14_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram445_right.bind (run row12112Orientation.signs 32 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5b873b563b263a6b243b26532a2b8b387429653869286a8b542a5b873b563b26381638632a2b8b387a8b586b3b873b372b832b263b372b173b563b263b3727283))).map Grid.toRows)
private def box12112_14_gram455_run0 : Option (Grid 12) := box12112_14_gram455_run0Rows.map Grid.ofRows
private theorem box12112_14_gram455_run0_eq : (box12112_14_gram445_right.bind (run row12112Orientation.signs 32 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5b873b563b263a6b243b26532a2b8b387429653869286a8b542a5b873b563b26381638632a2b8b387a8b586b3b873b372b832b263b372b173b563b263b3727283)) = box12112_14_gram455_run0 := by decide +kernel

private def box12112_14_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram455_run0.bind (run row12112Orientation.signs 12 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5))).map Grid.toRows)
private def box12112_14_gram455_run32 : Option (Grid 12) := box12112_14_gram455_run32Rows.map Grid.ofRows
private theorem box12112_14_gram455_run32_eq : (box12112_14_gram455_run0.bind (run row12112Orientation.signs 12 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5)) = box12112_14_gram455_run32 := by decide +kernel

private theorem box12112_14_gram455_run : box12112_14_gram445_right.bind (run row12112Orientation.signs 44 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5b873b563b263a6b243b26532a2b8b387429653869286a8b542a5b873b563b26381638632a2b8b387a8b586b3b873b372b832b263b372b173b563b263b3727283) = box12112_14_gram455_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5b873b563b263a6b243b26532a2b8b387429653869286a8b542a5b873b563b26381638632a2b8b387a8b586b3b873b372b832b263b372b173b563b263b3727283 box12112_14_gram455_run0_eq (box12112_14_gram455_run32_eq)

def box12112_14_gram455 : Tree 12 := .close 44 0xb1a4b4324310b387a18642a5a865b1324031a6b8a2b8a8b5b873b563b263a6b243b26532a2b8b387429653869286a8b542a5b873b563b26381638632a2b8b387a8b586b3b873b372b832b263b372b173b563b263b3727283
private theorem box12112_14_gram455_checked : box12112_14_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram455_run (by decide +kernel)

def box12112_14_gram445 : Tree 12 := .split 9 0x7285756372637683b2635163516265326132 2 8 (-137029133327611) box12112_14_gram446 box12112_14_gram455
private theorem box12112_14_gram445_checked : box12112_14_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram445_run box12112_14_gram445_left_eq box12112_14_gram445_right_eq box12112_14_gram446_checked box12112_14_gram455_checked

def box12112_14_gram429 : Tree 12 := .split 1 0x2130 3 6 (39037442363796) box12112_14_gram430 box12112_14_gram445
theorem box12112_14_gram429_checked : box12112_14_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram428_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram429_run box12112_14_gram429_left_eq box12112_14_gram429_right_eq box12112_14_gram430_checked box12112_14_gram445_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
