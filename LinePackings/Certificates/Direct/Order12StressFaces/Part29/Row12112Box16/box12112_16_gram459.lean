module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram458_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_16_gram459_run0 : Option (Grid 12) := box12112_16_gram459_run0Rows.map Grid.ofRows
private theorem box12112_16_gram459_run0_eq : (box12112_16_gram458_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_16_gram459_run0 := by decide +kernel

private theorem box12112_16_gram459_run : box12112_16_gram458_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_16_gram459_run0 :=
  box12112_16_gram459_run0_eq

private def box12112_16_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram459_run0 0 0 3 6 (39803604224388) false).map Grid.toRows)
private def box12112_16_gram459_left : Option (Grid 12) := box12112_16_gram459_leftRows.map Grid.ofRows
private theorem box12112_16_gram459_left_eq : splitChild? row12112Orientation.signs box12112_16_gram459_run0 0 0 3 6 (39803604224388) false = box12112_16_gram459_left := by decide +kernel

private def box12112_16_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram459_run0 0 0 3 6 (39803604224388) true).map Grid.toRows)
private def box12112_16_gram459_right : Option (Grid 12) := box12112_16_gram459_rightRows.map Grid.ofRows
private theorem box12112_16_gram459_right_eq : splitChild? row12112Orientation.signs box12112_16_gram459_run0 0 0 3 6 (39803604224388) true = box12112_16_gram459_right := by decide +kernel

private def box12112_16_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram459_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
private def box12112_16_gram460_run0 : Option (Grid 12) := box12112_16_gram460_run0Rows.map Grid.ofRows
private theorem box12112_16_gram460_run0_eq : (box12112_16_gram459_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_16_gram460_run0 := by decide +kernel

private theorem box12112_16_gram460_run : box12112_16_gram459_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_16_gram460_run0 :=
  box12112_16_gram460_run0_eq

private def box12112_16_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram460_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram460_left : Option (Grid 12) := box12112_16_gram460_leftRows.map Grid.ofRows
private theorem box12112_16_gram460_left_eq : splitChild? row12112Orientation.signs box12112_16_gram460_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram460_left := by decide +kernel

private def box12112_16_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram460_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram460_right : Option (Grid 12) := box12112_16_gram460_rightRows.map Grid.ofRows
private theorem box12112_16_gram460_right_eq : splitChild? row12112Orientation.signs box12112_16_gram460_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram460_right := by decide +kernel

private def box12112_16_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram460_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_16_gram461_run0 : Option (Grid 12) := box12112_16_gram461_run0Rows.map Grid.ofRows
private theorem box12112_16_gram461_run0_eq : (box12112_16_gram460_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_16_gram461_run0 := by decide +kernel

private theorem box12112_16_gram461_run : box12112_16_gram460_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_16_gram461_run0 :=
  box12112_16_gram461_run0_eq

private def box12112_16_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram461_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram461_left : Option (Grid 12) := box12112_16_gram461_leftRows.map Grid.ofRows
private theorem box12112_16_gram461_left_eq : splitChild? row12112Orientation.signs box12112_16_gram461_run0 0 0 2 3 (36109087950165) false = box12112_16_gram461_left := by decide +kernel

private def box12112_16_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram461_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram461_right : Option (Grid 12) := box12112_16_gram461_rightRows.map Grid.ofRows
private theorem box12112_16_gram461_right_eq : splitChild? row12112Orientation.signs box12112_16_gram461_run0 0 0 2 3 (36109087950165) true = box12112_16_gram461_right := by decide +kernel

private def box12112_16_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram461_left.bind (run row12112Orientation.signs 13 0x72837285b1657532728575324210728572837563653251322130))).map Grid.toRows)
private def box12112_16_gram462_run0 : Option (Grid 12) := box12112_16_gram462_run0Rows.map Grid.ofRows
private theorem box12112_16_gram462_run0_eq : (box12112_16_gram461_left.bind (run row12112Orientation.signs 13 0x72837285b1657532728575324210728572837563653251322130)) = box12112_16_gram462_run0 := by decide +kernel

private theorem box12112_16_gram462_run : box12112_16_gram461_left.bind (run row12112Orientation.signs 13 0x72837285b1657532728575324210728572837563653251322130) = box12112_16_gram462_run0 :=
  box12112_16_gram462_run0_eq

private def box12112_16_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram462_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram462_left : Option (Grid 12) := box12112_16_gram462_leftRows.map Grid.ofRows
private theorem box12112_16_gram462_left_eq : splitChild? row12112Orientation.signs box12112_16_gram462_run0 0 0 3 6 (27866141072741) false = box12112_16_gram462_left := by decide +kernel

private def box12112_16_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram462_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram462_right : Option (Grid 12) := box12112_16_gram462_rightRows.map Grid.ofRows
private theorem box12112_16_gram462_right_eq : splitChild? row12112Orientation.signs box12112_16_gram462_run0 0 0 3 6 (27866141072741) true = box12112_16_gram462_right := by decide +kernel

private def box12112_16_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram462_left.bind (run row12112Orientation.signs 10 0xb873b263b372b263b372b2635163b37286526132))).map Grid.toRows)
private def box12112_16_gram463_run0 : Option (Grid 12) := box12112_16_gram463_run0Rows.map Grid.ofRows
private theorem box12112_16_gram463_run0_eq : (box12112_16_gram462_left.bind (run row12112Orientation.signs 10 0xb873b263b372b263b372b2635163b37286526132)) = box12112_16_gram463_run0 := by decide +kernel

private theorem box12112_16_gram463_run : box12112_16_gram462_left.bind (run row12112Orientation.signs 10 0xb873b263b372b263b372b2635163b37286526132) = box12112_16_gram463_run0 :=
  box12112_16_gram463_run0_eq

private def box12112_16_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram463_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram463_left : Option (Grid 12) := box12112_16_gram463_leftRows.map Grid.ofRows
private theorem box12112_16_gram463_left_eq : splitChild? row12112Orientation.signs box12112_16_gram463_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram463_left := by decide +kernel

private def box12112_16_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram463_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram463_right : Option (Grid 12) := box12112_16_gram463_rightRows.map Grid.ofRows
private theorem box12112_16_gram463_right_eq : splitChild? row12112Orientation.signs box12112_16_gram463_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram463_right := by decide +kernel

private def box12112_16_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram463_left.bind (run row12112Orientation.signs 18 0xb1a4a154b453431054bab432b13240314310403143b2b372425154bab563b263b3727283))).map Grid.toRows)
private def box12112_16_gram464_run0 : Option (Grid 12) := box12112_16_gram464_run0Rows.map Grid.ofRows
private theorem box12112_16_gram464_run0_eq : (box12112_16_gram463_left.bind (run row12112Orientation.signs 18 0xb1a4a154b453431054bab432b13240314310403143b2b372425154bab563b263b3727283)) = box12112_16_gram464_run0 := by decide +kernel

private theorem box12112_16_gram464_run : box12112_16_gram463_left.bind (run row12112Orientation.signs 18 0xb1a4a154b453431054bab432b13240314310403143b2b372425154bab563b263b3727283) = box12112_16_gram464_run0 :=
  box12112_16_gram464_run0_eq

def box12112_16_gram464 : Tree 12 := .close 18 0xb1a4a154b453431054bab432b13240314310403143b2b372425154bab563b263b3727283
private theorem box12112_16_gram464_checked : box12112_16_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram464_run (by decide +kernel)

private def box12112_16_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram463_right.bind (run row12112Orientation.signs 17 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b57283b5638163b8328632))).map Grid.toRows)
private def box12112_16_gram465_run0 : Option (Grid 12) := box12112_16_gram465_run0Rows.map Grid.ofRows
private theorem box12112_16_gram465_run0_eq : (box12112_16_gram463_right.bind (run row12112Orientation.signs 17 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b57283b5638163b8328632)) = box12112_16_gram465_run0 := by decide +kernel

private theorem box12112_16_gram465_run : box12112_16_gram463_right.bind (run row12112Orientation.signs 17 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b57283b5638163b8328632) = box12112_16_gram465_run0 :=
  box12112_16_gram465_run0_eq

def box12112_16_gram465 : Tree 12 := .close 17 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b57283b5638163b8328632
private theorem box12112_16_gram465_checked : box12112_16_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram465_run (by decide +kernel)

def box12112_16_gram463 : Tree 12 := .split 10 0xb873b263b372b263b372b2635163b37286526132 2 8 (-149210258988271) box12112_16_gram464 box12112_16_gram465
private theorem box12112_16_gram463_checked : box12112_16_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram463_run box12112_16_gram463_left_eq box12112_16_gram463_right_eq box12112_16_gram464_checked box12112_16_gram465_checked

private def box12112_16_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram462_right.bind (run row12112Orientation.signs 18 0x425154bab873b563b263a6b2b372b263b372b263b372b26351635063b372865265326132))).map Grid.toRows)
private def box12112_16_gram466_run0 : Option (Grid 12) := box12112_16_gram466_run0Rows.map Grid.ofRows
private theorem box12112_16_gram466_run0_eq : (box12112_16_gram462_right.bind (run row12112Orientation.signs 18 0x425154bab873b563b263a6b2b372b263b372b263b372b26351635063b372865265326132)) = box12112_16_gram466_run0 := by decide +kernel

private theorem box12112_16_gram466_run : box12112_16_gram462_right.bind (run row12112Orientation.signs 18 0x425154bab873b563b263a6b2b372b263b372b263b372b26351635063b372865265326132) = box12112_16_gram466_run0 :=
  box12112_16_gram466_run0_eq

private def box12112_16_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram466_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram466_left : Option (Grid 12) := box12112_16_gram466_leftRows.map Grid.ofRows
private theorem box12112_16_gram466_left_eq : splitChild? row12112Orientation.signs box12112_16_gram466_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram466_left := by decide +kernel

private def box12112_16_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram466_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram466_right : Option (Grid 12) := box12112_16_gram466_rightRows.map Grid.ofRows
private theorem box12112_16_gram466_right_eq : splitChild? row12112Orientation.signs box12112_16_gram466_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram466_right := by decide +kernel

private def box12112_16_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram466_left.bind (run row12112Orientation.signs 30 0x541054ba51bab4a5b1a4a154b563b453b1324031431054ba43b2b43242514031431054ba43b2b372b4324251403154bab563b26343b2b37272835082))).map Grid.toRows)
private def box12112_16_gram467_run0 : Option (Grid 12) := box12112_16_gram467_run0Rows.map Grid.ofRows
private theorem box12112_16_gram467_run0_eq : (box12112_16_gram466_left.bind (run row12112Orientation.signs 30 0x541054ba51bab4a5b1a4a154b563b453b1324031431054ba43b2b43242514031431054ba43b2b372b4324251403154bab563b26343b2b37272835082)) = box12112_16_gram467_run0 := by decide +kernel

private theorem box12112_16_gram467_run : box12112_16_gram466_left.bind (run row12112Orientation.signs 30 0x541054ba51bab4a5b1a4a154b563b453b1324031431054ba43b2b43242514031431054ba43b2b372b4324251403154bab563b26343b2b37272835082) = box12112_16_gram467_run0 :=
  box12112_16_gram467_run0_eq

def box12112_16_gram467 : Tree 12 := .close 30 0x541054ba51bab4a5b1a4a154b563b453b1324031431054ba43b2b43242514031431054ba43b2b372b4324251403154bab563b26343b2b37272835082
private theorem box12112_16_gram467_checked : box12112_16_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram467_run (by decide +kernel)

private def box12112_16_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram466_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563b3726532b1325386a186a8b57283b56381635382b8328632))).map Grid.toRows)
private def box12112_16_gram468_run0 : Option (Grid 12) := box12112_16_gram468_run0Rows.map Grid.ofRows
private theorem box12112_16_gram468_run0_eq : (box12112_16_gram466_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563b3726532b1325386a186a8b57283b56381635382b8328632)) = box12112_16_gram468_run0 := by decide +kernel

private theorem box12112_16_gram468_run : box12112_16_gram466_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563b3726532b1325386a186a8b57283b56381635382b8328632) = box12112_16_gram468_run0 :=
  box12112_16_gram468_run0_eq

def box12112_16_gram468 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5b873b563b3726532b1325386a186a8b57283b56381635382b8328632
private theorem box12112_16_gram468_checked : box12112_16_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram468_run (by decide +kernel)

def box12112_16_gram466 : Tree 12 := .split 18 0x425154bab873b563b263a6b2b372b263b372b263b372b26351635063b372865265326132 2 8 (-149210258988271) box12112_16_gram467 box12112_16_gram468
private theorem box12112_16_gram466_checked : box12112_16_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram466_run box12112_16_gram466_left_eq box12112_16_gram466_right_eq box12112_16_gram467_checked box12112_16_gram468_checked

def box12112_16_gram462 : Tree 12 := .split 13 0x72837285b1657532728575324210728572837563653251322130 3 6 (27866141072741) box12112_16_gram463 box12112_16_gram466
private theorem box12112_16_gram462_checked : box12112_16_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram462_run box12112_16_gram462_left_eq box12112_16_gram462_right_eq box12112_16_gram463_checked box12112_16_gram466_checked

private def box12112_16_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram461_right.bind (run row12112Orientation.signs 20 0x7285917275327285753272857532728575327285a05250327521728572835063b162513260322130))).map Grid.toRows)
private def box12112_16_gram469_run0 : Option (Grid 12) := box12112_16_gram469_run0Rows.map Grid.ofRows
private theorem box12112_16_gram469_run0_eq : (box12112_16_gram461_right.bind (run row12112Orientation.signs 20 0x7285917275327285753272857532728575327285a05250327521728572835063b162513260322130)) = box12112_16_gram469_run0 := by decide +kernel

private theorem box12112_16_gram469_run : box12112_16_gram461_right.bind (run row12112Orientation.signs 20 0x7285917275327285753272857532728575327285a05250327521728572835063b162513260322130) = box12112_16_gram469_run0 :=
  box12112_16_gram469_run0_eq

private def box12112_16_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram469_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram469_left : Option (Grid 12) := box12112_16_gram469_leftRows.map Grid.ofRows
private theorem box12112_16_gram469_left_eq : splitChild? row12112Orientation.signs box12112_16_gram469_run0 0 0 3 6 (27866141072741) false = box12112_16_gram469_left := by decide +kernel

private def box12112_16_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram469_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram469_right : Option (Grid 12) := box12112_16_gram469_rightRows.map Grid.ofRows
private theorem box12112_16_gram469_right_eq : splitChild? row12112Orientation.signs box12112_16_gram469_run0 0 0 3 6 (27866141072741) true = box12112_16_gram469_right := by decide +kernel

private def box12112_16_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram469_left.bind (run row12112Orientation.signs 24 0xb132b263b372b263b372b563b263b372b263b372b263b372b263b372b263b372b263b37293629271b263b37265327132))).map Grid.toRows)
private def box12112_16_gram470_run0 : Option (Grid 12) := box12112_16_gram470_run0Rows.map Grid.ofRows
private theorem box12112_16_gram470_run0_eq : (box12112_16_gram469_left.bind (run row12112Orientation.signs 24 0xb132b263b372b263b372b563b263b372b263b372b263b372b263b372b263b372b263b37293629271b263b37265327132)) = box12112_16_gram470_run0 := by decide +kernel

private theorem box12112_16_gram470_run : box12112_16_gram469_left.bind (run row12112Orientation.signs 24 0xb132b263b372b263b372b563b263b372b263b372b263b372b263b372b263b372b263b37293629271b263b37265327132) = box12112_16_gram470_run0 :=
  box12112_16_gram470_run0_eq

private def box12112_16_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram470_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram470_left : Option (Grid 12) := box12112_16_gram470_leftRows.map Grid.ofRows
private theorem box12112_16_gram470_left_eq : splitChild? row12112Orientation.signs box12112_16_gram470_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram470_left := by decide +kernel

private def box12112_16_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram470_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram470_right : Option (Grid 12) := box12112_16_gram470_rightRows.map Grid.ofRows
private theorem box12112_16_gram470_right_eq : splitChild? row12112Orientation.signs box12112_16_gram470_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram470_right := by decide +kernel

private def box12112_16_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram470_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_16_gram471_run0 : Option (Grid 12) := box12112_16_gram471_run0Rows.map Grid.ofRows
private theorem box12112_16_gram471_run0_eq : (box12112_16_gram470_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_16_gram471_run0 := by decide +kernel

private theorem box12112_16_gram471_run : box12112_16_gram470_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_16_gram471_run0 :=
  box12112_16_gram471_run0_eq

def box12112_16_gram471 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_16_gram471_checked : box12112_16_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram470_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram471_run (by decide +kernel)

private def box12112_16_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram470_right.bind (run row12112Orientation.signs 25 0x32b1b2513251b531b521b321532151bab1a5a1949183b563b263b372b1729362a1527132a2b19271b1a5a194728391838132))).map Grid.toRows)
private def box12112_16_gram472_run0 : Option (Grid 12) := box12112_16_gram472_run0Rows.map Grid.ofRows
private theorem box12112_16_gram472_run0_eq : (box12112_16_gram470_right.bind (run row12112Orientation.signs 25 0x32b1b2513251b531b521b321532151bab1a5a1949183b563b263b372b1729362a1527132a2b19271b1a5a194728391838132)) = box12112_16_gram472_run0 := by decide +kernel

private theorem box12112_16_gram472_run : box12112_16_gram470_right.bind (run row12112Orientation.signs 25 0x32b1b2513251b531b521b321532151bab1a5a1949183b563b263b372b1729362a1527132a2b19271b1a5a194728391838132) = box12112_16_gram472_run0 :=
  box12112_16_gram472_run0_eq

def box12112_16_gram472 : Tree 12 := .close 25 0x32b1b2513251b531b521b321532151bab1a5a1949183b563b263b372b1729362a1527132a2b19271b1a5a194728391838132
private theorem box12112_16_gram472_checked : box12112_16_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram472_run (by decide +kernel)

def box12112_16_gram470 : Tree 12 := .split 24 0xb132b263b372b263b372b563b263b372b263b372b263b372b263b372b263b372b263b37293629271b263b37265327132 2 8 (-149210258988271) box12112_16_gram471 box12112_16_gram472
private theorem box12112_16_gram470_checked : box12112_16_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram470_run box12112_16_gram470_left_eq box12112_16_gram470_right_eq box12112_16_gram471_checked box12112_16_gram472_checked

private def box12112_16_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram469_right.bind (run row12112Orientation.signs 22 0xb132b372b032b563b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372936265329271))).map Grid.toRows)
private def box12112_16_gram473_run0 : Option (Grid 12) := box12112_16_gram473_run0Rows.map Grid.ofRows
private theorem box12112_16_gram473_run0_eq : (box12112_16_gram469_right.bind (run row12112Orientation.signs 22 0xb132b372b032b563b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372936265329271)) = box12112_16_gram473_run0 := by decide +kernel

private theorem box12112_16_gram473_run : box12112_16_gram469_right.bind (run row12112Orientation.signs 22 0xb132b372b032b563b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372936265329271) = box12112_16_gram473_run0 :=
  box12112_16_gram473_run0_eq

private def box12112_16_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram473_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram473_left : Option (Grid 12) := box12112_16_gram473_leftRows.map Grid.ofRows
private theorem box12112_16_gram473_left_eq : splitChild? row12112Orientation.signs box12112_16_gram473_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram473_left := by decide +kernel

private def box12112_16_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram473_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram473_right : Option (Grid 12) := box12112_16_gram473_rightRows.map Grid.ofRows
private theorem box12112_16_gram473_right_eq : splitChild? row12112Orientation.signs box12112_16_gram473_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram473_right := by decide +kernel

private def box12112_16_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram473_left.bind (run row12112Orientation.signs 12 0xa2b1a251a15051baa0b8a8b5b1a5a19491838052b8328132))).map Grid.toRows)
private def box12112_16_gram474_run0 : Option (Grid 12) := box12112_16_gram474_run0Rows.map Grid.ofRows
private theorem box12112_16_gram474_run0_eq : (box12112_16_gram473_left.bind (run row12112Orientation.signs 12 0xa2b1a251a15051baa0b8a8b5b1a5a19491838052b8328132)) = box12112_16_gram474_run0 := by decide +kernel

private theorem box12112_16_gram474_run : box12112_16_gram473_left.bind (run row12112Orientation.signs 12 0xa2b1a251a15051baa0b8a8b5b1a5a19491838052b8328132) = box12112_16_gram474_run0 :=
  box12112_16_gram474_run0_eq

def box12112_16_gram474 : Tree 12 := .close 12 0xa2b1a251a15051baa0b8a8b5b1a5a19491838052b8328132
private theorem box12112_16_gram474_checked : box12112_16_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram474_run (by decide +kernel)

private def box12112_16_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram473_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152a2b1b132b1a5a194b563b263b372917271327283))).map Grid.toRows)
private def box12112_16_gram475_run0 : Option (Grid 12) := box12112_16_gram475_run0Rows.map Grid.ofRows
private theorem box12112_16_gram475_run0_eq : (box12112_16_gram473_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152a2b1b132b1a5a194b563b263b372917271327283)) = box12112_16_gram475_run0 := by decide +kernel

private theorem box12112_16_gram475_run : box12112_16_gram473_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152a2b1b132b1a5a194b563b263b372917271327283) = box12112_16_gram475_run0 :=
  box12112_16_gram475_run0_eq

def box12112_16_gram475 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a152a2b1b132b1a5a194b563b263b372917271327283
private theorem box12112_16_gram475_checked : box12112_16_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram475_run (by decide +kernel)

def box12112_16_gram473 : Tree 12 := .split 22 0xb132b372b032b563b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372936265329271 2 8 (-149210258988271) box12112_16_gram474 box12112_16_gram475
private theorem box12112_16_gram473_checked : box12112_16_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram469_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram473_run box12112_16_gram473_left_eq box12112_16_gram473_right_eq box12112_16_gram474_checked box12112_16_gram475_checked

def box12112_16_gram469 : Tree 12 := .split 20 0x7285917275327285753272857532728575327285a05250327521728572835063b162513260322130 3 6 (27866141072741) box12112_16_gram470 box12112_16_gram473
private theorem box12112_16_gram469_checked : box12112_16_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram469_run box12112_16_gram469_left_eq box12112_16_gram469_right_eq box12112_16_gram470_checked box12112_16_gram473_checked

def box12112_16_gram461 : Tree 12 := .split 1 0xa285 2 3 (36109087950165) box12112_16_gram462 box12112_16_gram469
private theorem box12112_16_gram461_checked : box12112_16_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram460_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram461_run box12112_16_gram461_left_eq box12112_16_gram461_right_eq box12112_16_gram462_checked box12112_16_gram469_checked

private def box12112_16_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram460_right.bind (run row12112Orientation.signs 32 0xa2b8a3b6538672638163863286b376b3b873b372b832b263b372b2637263b372a8b576b3b2637263b372b83276b3b873b563b2637263b37276b3b263b372726376b3b263b372b173b263b37272837285))).map Grid.toRows)
private def box12112_16_gram476_run0 : Option (Grid 12) := box12112_16_gram476_run0Rows.map Grid.ofRows
private theorem box12112_16_gram476_run0_eq : (box12112_16_gram460_right.bind (run row12112Orientation.signs 32 0xa2b8a3b6538672638163863286b376b3b873b372b832b263b372b2637263b372a8b576b3b2637263b372b83276b3b873b563b2637263b37276b3b263b372726376b3b263b372b173b263b37272837285)) = box12112_16_gram476_run0 := by decide +kernel

private def box12112_16_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram476_run0.bind (run row12112Orientation.signs 8 0xa2b8a3b6538672638163863286b376b3))).map Grid.toRows)
private def box12112_16_gram476_run32 : Option (Grid 12) := box12112_16_gram476_run32Rows.map Grid.ofRows
private theorem box12112_16_gram476_run32_eq : (box12112_16_gram476_run0.bind (run row12112Orientation.signs 8 0xa2b8a3b6538672638163863286b376b3)) = box12112_16_gram476_run32 := by decide +kernel

private theorem box12112_16_gram476_run : box12112_16_gram460_right.bind (run row12112Orientation.signs 40 0xa2b8a3b6538672638163863286b376b3b873b372b832b263b372b2637263b372a8b576b3b2637263b372b83276b3b873b563b2637263b37276b3b263b372726376b3b263b372b173b263b37272837285) = box12112_16_gram476_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa2b8a3b6538672638163863286b376b3b873b372b832b263b372b2637263b372a8b576b3b2637263b372b83276b3b873b563b2637263b37276b3b263b372726376b3b263b372b173b263b37272837285 box12112_16_gram476_run0_eq (box12112_16_gram476_run32_eq)

private def box12112_16_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram476_run32 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram476_left : Option (Grid 12) := box12112_16_gram476_leftRows.map Grid.ofRows
private theorem box12112_16_gram476_left_eq : splitChild? row12112Orientation.signs box12112_16_gram476_run32 0 0 2 3 (36109087950165) false = box12112_16_gram476_left := by decide +kernel

private def box12112_16_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram476_run32 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram476_right : Option (Grid 12) := box12112_16_gram476_rightRows.map Grid.ofRows
private theorem box12112_16_gram476_right_eq : splitChild? row12112Orientation.signs box12112_16_gram476_run32 0 0 2 3 (36109087950165) true = box12112_16_gram476_right := by decide +kernel

private def box12112_16_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram476_left.bind (run row12112Orientation.signs 22 0xb1a5b563b5326532b1325132b3875386a186a8b5b873b563b2635163b372b832a63286326532813261322130))).map Grid.toRows)
private def box12112_16_gram477_run0 : Option (Grid 12) := box12112_16_gram477_run0Rows.map Grid.ofRows
private theorem box12112_16_gram477_run0_eq : (box12112_16_gram476_left.bind (run row12112Orientation.signs 22 0xb1a5b563b5326532b1325132b3875386a186a8b5b873b563b2635163b372b832a63286326532813261322130)) = box12112_16_gram477_run0 := by decide +kernel

private theorem box12112_16_gram477_run : box12112_16_gram476_left.bind (run row12112Orientation.signs 22 0xb1a5b563b5326532b1325132b3875386a186a8b5b873b563b2635163b372b832a63286326532813261322130) = box12112_16_gram477_run0 :=
  box12112_16_gram477_run0_eq

def box12112_16_gram477 : Tree 12 := .close 22 0xb1a5b563b5326532b1325132b3875386a186a8b5b873b563b2635163b372b832a63286326532813261322130
private theorem box12112_16_gram477_checked : box12112_16_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram476_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram477_run (by decide +kernel)

private def box12112_16_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram476_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130))).map Grid.toRows)
private def box12112_16_gram478_run0 : Option (Grid 12) := box12112_16_gram478_run0Rows.map Grid.ofRows
private theorem box12112_16_gram478_run0_eq : (box12112_16_gram476_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130)) = box12112_16_gram478_run0 := by decide +kernel

private theorem box12112_16_gram478_run : box12112_16_gram476_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130) = box12112_16_gram478_run0 :=
  box12112_16_gram478_run0_eq

def box12112_16_gram478 : Tree 12 := .close 8 0x51bab1a5b563a1526532b13251322130
private theorem box12112_16_gram478_checked : box12112_16_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram476_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram478_run (by decide +kernel)

def box12112_16_gram476 : Tree 12 := .split 40 0xa2b8a3b6538672638163863286b376b3b873b372b832b263b372b2637263b372a8b576b3b2637263b372b83276b3b873b563b2637263b37276b3b263b372726376b3b263b372b173b263b37272837285 2 3 (36109087950165) box12112_16_gram477 box12112_16_gram478
private theorem box12112_16_gram476_checked : box12112_16_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram460_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram476_run box12112_16_gram476_left_eq box12112_16_gram476_right_eq box12112_16_gram477_checked box12112_16_gram478_checked

def box12112_16_gram460 : Tree 12 := .split 7 0x75637683b2635163516265326132 2 8 (-137666693116436) box12112_16_gram461 box12112_16_gram476
private theorem box12112_16_gram460_checked : box12112_16_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram459_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram460_run box12112_16_gram460_left_eq box12112_16_gram460_right_eq box12112_16_gram461_checked box12112_16_gram476_checked

private def box12112_16_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram459_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_16_gram479_run0 : Option (Grid 12) := box12112_16_gram479_run0Rows.map Grid.ofRows
private theorem box12112_16_gram479_run0_eq : (box12112_16_gram459_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132)) = box12112_16_gram479_run0 := by decide +kernel

private theorem box12112_16_gram479_run : box12112_16_gram459_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132) = box12112_16_gram479_run0 :=
  box12112_16_gram479_run0_eq

private def box12112_16_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram479_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram479_left : Option (Grid 12) := box12112_16_gram479_leftRows.map Grid.ofRows
private theorem box12112_16_gram479_left_eq : splitChild? row12112Orientation.signs box12112_16_gram479_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram479_left := by decide +kernel

private def box12112_16_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram479_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram479_right : Option (Grid 12) := box12112_16_gram479_rightRows.map Grid.ofRows
private theorem box12112_16_gram479_right_eq : splitChild? row12112Orientation.signs box12112_16_gram479_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram479_right := by decide +kernel

private def box12112_16_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram479_left.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_16_gram480_run0 : Option (Grid 12) := box12112_16_gram480_run0Rows.map Grid.ofRows
private theorem box12112_16_gram480_run0_eq : (box12112_16_gram479_left.bind (run row12112Orientation.signs 1 0xb173)) = box12112_16_gram480_run0 := by decide +kernel

private theorem box12112_16_gram480_run : box12112_16_gram479_left.bind (run row12112Orientation.signs 1 0xb173) = box12112_16_gram480_run0 :=
  box12112_16_gram480_run0_eq

private def box12112_16_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram480_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram480_left : Option (Grid 12) := box12112_16_gram480_leftRows.map Grid.ofRows
private theorem box12112_16_gram480_left_eq : splitChild? row12112Orientation.signs box12112_16_gram480_run0 0 0 2 3 (36109087950165) false = box12112_16_gram480_left := by decide +kernel

private def box12112_16_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram480_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram480_right : Option (Grid 12) := box12112_16_gram480_rightRows.map Grid.ofRows
private theorem box12112_16_gram480_right_eq : splitChild? row12112Orientation.signs box12112_16_gram480_run0 0 0 2 3 (36109087950165) true = box12112_16_gram480_right := by decide +kernel

private def box12112_16_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram480_left.bind (run row12112Orientation.signs 18 0xa3b6a6b2b372b263b37272837285b263b37275324210728572837563b263653251322130))).map Grid.toRows)
private def box12112_16_gram481_run0 : Option (Grid 12) := box12112_16_gram481_run0Rows.map Grid.ofRows
private theorem box12112_16_gram481_run0_eq : (box12112_16_gram480_left.bind (run row12112Orientation.signs 18 0xa3b6a6b2b372b263b37272837285b263b37275324210728572837563b263653251322130)) = box12112_16_gram481_run0 := by decide +kernel

private theorem box12112_16_gram481_run : box12112_16_gram480_left.bind (run row12112Orientation.signs 18 0xa3b6a6b2b372b263b37272837285b263b37275324210728572837563b263653251322130) = box12112_16_gram481_run0 :=
  box12112_16_gram481_run0_eq

private def box12112_16_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram481_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram481_left : Option (Grid 12) := box12112_16_gram481_leftRows.map Grid.ofRows
private theorem box12112_16_gram481_left_eq : splitChild? row12112Orientation.signs box12112_16_gram481_run0 0 0 3 6 (51741067376034) false = box12112_16_gram481_left := by decide +kernel

private def box12112_16_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram481_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram481_right : Option (Grid 12) := box12112_16_gram481_rightRows.map Grid.ofRows
private theorem box12112_16_gram481_right_eq : splitChild? row12112Orientation.signs box12112_16_gram481_run0 0 0 3 6 (51741067376034) true = box12112_16_gram481_right := by decide +kernel

private def box12112_16_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram481_left.bind (run row12112Orientation.signs 13 0xb873425154baa3b5b563b263a6b2b372b2635163865265326132))).map Grid.toRows)
private def box12112_16_gram482_run0 : Option (Grid 12) := box12112_16_gram482_run0Rows.map Grid.ofRows
private theorem box12112_16_gram482_run0_eq : (box12112_16_gram481_left.bind (run row12112Orientation.signs 13 0xb873425154baa3b5b563b263a6b2b372b2635163865265326132)) = box12112_16_gram482_run0 := by decide +kernel

private theorem box12112_16_gram482_run : box12112_16_gram481_left.bind (run row12112Orientation.signs 13 0xb873425154baa3b5b563b263a6b2b372b2635163865265326132) = box12112_16_gram482_run0 :=
  box12112_16_gram482_run0_eq

private def box12112_16_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram482_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram482_left : Option (Grid 12) := box12112_16_gram482_leftRows.map Grid.ofRows
private theorem box12112_16_gram482_left_eq : splitChild? row12112Orientation.signs box12112_16_gram482_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram482_left := by decide +kernel

private def box12112_16_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram482_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram482_right : Option (Grid 12) := box12112_16_gram482_rightRows.map Grid.ofRows
private theorem box12112_16_gram482_right_eq : splitChild? row12112Orientation.signs box12112_16_gram482_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram482_right := by decide +kernel

private def box12112_16_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram482_left.bind (run row12112Orientation.signs 30 0xb2a3b263a253a3414310a15443b2b43242314031431054ba43b2b43242514031431054bab56343b2b372b4324251403154bab563b26343b2b3727283))).map Grid.toRows)
private def box12112_16_gram483_run0 : Option (Grid 12) := box12112_16_gram483_run0Rows.map Grid.ofRows
private theorem box12112_16_gram483_run0_eq : (box12112_16_gram482_left.bind (run row12112Orientation.signs 30 0xb2a3b263a253a3414310a15443b2b43242314031431054ba43b2b43242514031431054bab56343b2b372b4324251403154bab563b26343b2b3727283)) = box12112_16_gram483_run0 := by decide +kernel

private theorem box12112_16_gram483_run : box12112_16_gram482_left.bind (run row12112Orientation.signs 30 0xb2a3b263a253a3414310a15443b2b43242314031431054ba43b2b43242514031431054bab56343b2b372b4324251403154bab563b26343b2b3727283) = box12112_16_gram483_run0 :=
  box12112_16_gram483_run0_eq

def box12112_16_gram483 : Tree 12 := .close 30 0xb2a3b263a253a3414310a15443b2b43242314031431054ba43b2b43242514031431054bab56343b2b372b4324251403154bab563b26343b2b3727283
private theorem box12112_16_gram483_checked : box12112_16_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram483_run (by decide +kernel)

private def box12112_16_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram482_right.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b873b563b372b1325132b3875386a186a8b572838163b8328632))).map Grid.toRows)
private def box12112_16_gram484_run0 : Option (Grid 12) := box12112_16_gram484_run0Rows.map Grid.ofRows
private theorem box12112_16_gram484_run0_eq : (box12112_16_gram482_right.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b873b563b372b1325132b3875386a186a8b572838163b8328632)) = box12112_16_gram484_run0 := by decide +kernel

private theorem box12112_16_gram484_run : box12112_16_gram482_right.bind (run row12112Orientation.signs 16 0x51baa1b8b1a5b873b563b372b1325132b3875386a186a8b572838163b8328632) = box12112_16_gram484_run0 :=
  box12112_16_gram484_run0_eq

def box12112_16_gram484 : Tree 12 := .close 16 0x51baa1b8b1a5b873b563b372b1325132b3875386a186a8b572838163b8328632
private theorem box12112_16_gram484_checked : box12112_16_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram484_run (by decide +kernel)

def box12112_16_gram482 : Tree 12 := .split 13 0xb873425154baa3b5b563b263a6b2b372b2635163865265326132 2 8 (-149210258988271) box12112_16_gram483 box12112_16_gram484
private theorem box12112_16_gram482_checked : box12112_16_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram482_run box12112_16_gram482_left_eq box12112_16_gram482_right_eq box12112_16_gram483_checked box12112_16_gram484_checked

private def box12112_16_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram481_right.bind (run row12112Orientation.signs 22 0x51bab1a5a165a6b3b563a1635163b372a352a152a632b532b132a3b8a2b8a8b572b3b873b563b263b3626132))).map Grid.toRows)
private def box12112_16_gram485_run0 : Option (Grid 12) := box12112_16_gram485_run0Rows.map Grid.ofRows
private theorem box12112_16_gram485_run0_eq : (box12112_16_gram481_right.bind (run row12112Orientation.signs 22 0x51bab1a5a165a6b3b563a1635163b372a352a152a632b532b132a3b8a2b8a8b572b3b873b563b263b3626132)) = box12112_16_gram485_run0 := by decide +kernel

private theorem box12112_16_gram485_run : box12112_16_gram481_right.bind (run row12112Orientation.signs 22 0x51bab1a5a165a6b3b563a1635163b372a352a152a632b532b132a3b8a2b8a8b572b3b873b563b263b3626132) = box12112_16_gram485_run0 :=
  box12112_16_gram485_run0_eq

def box12112_16_gram485 : Tree 12 := .close 22 0x51bab1a5a165a6b3b563a1635163b372a352a152a632b532b132a3b8a2b8a8b572b3b873b563b263b3626132
private theorem box12112_16_gram485_checked : box12112_16_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram485_run (by decide +kernel)

def box12112_16_gram481 : Tree 12 := .split 18 0xa3b6a6b2b372b263b37272837285b263b37275324210728572837563b263653251322130 3 6 (51741067376034) box12112_16_gram482 box12112_16_gram485
private theorem box12112_16_gram481_checked : box12112_16_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram481_run box12112_16_gram481_left_eq box12112_16_gram481_right_eq box12112_16_gram482_checked box12112_16_gram485_checked

private def box12112_16_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram480_right.bind (run row12112Orientation.signs 16 0x75327285b063b372753292717285b263b372753272857283b263513260322130))).map Grid.toRows)
private def box12112_16_gram486_run0 : Option (Grid 12) := box12112_16_gram486_run0Rows.map Grid.ofRows
private theorem box12112_16_gram486_run0_eq : (box12112_16_gram480_right.bind (run row12112Orientation.signs 16 0x75327285b063b372753292717285b263b372753272857283b263513260322130)) = box12112_16_gram486_run0 := by decide +kernel

private theorem box12112_16_gram486_run : box12112_16_gram480_right.bind (run row12112Orientation.signs 16 0x75327285b063b372753292717285b263b372753272857283b263513260322130) = box12112_16_gram486_run0 :=
  box12112_16_gram486_run0_eq

private def box12112_16_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram486_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram486_left : Option (Grid 12) := box12112_16_gram486_leftRows.map Grid.ofRows
private theorem box12112_16_gram486_left_eq : splitChild? row12112Orientation.signs box12112_16_gram486_run0 0 0 3 6 (51741067376034) false = box12112_16_gram486_left := by decide +kernel

private def box12112_16_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram486_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram486_right : Option (Grid 12) := box12112_16_gram486_rightRows.map Grid.ofRows
private theorem box12112_16_gram486_right_eq : splitChild? row12112Orientation.signs box12112_16_gram486_run0 0 0 3 6 (51741067376034) true = box12112_16_gram486_right := by decide +kernel

private def box12112_16_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram486_left.bind (run row12112Orientation.signs 16 0xb132b032b372b563b263b372b263b372b263b372a0525032b263506393626532))).map Grid.toRows)
private def box12112_16_gram487_run0 : Option (Grid 12) := box12112_16_gram487_run0Rows.map Grid.ofRows
private theorem box12112_16_gram487_run0_eq : (box12112_16_gram486_left.bind (run row12112Orientation.signs 16 0xb132b032b372b563b263b372b263b372b263b372a0525032b263506393626532)) = box12112_16_gram487_run0 := by decide +kernel

private theorem box12112_16_gram487_run : box12112_16_gram486_left.bind (run row12112Orientation.signs 16 0xb132b032b372b563b263b372b263b372b263b372a0525032b263506393626532) = box12112_16_gram487_run0 :=
  box12112_16_gram487_run0_eq

private def box12112_16_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram487_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram487_left : Option (Grid 12) := box12112_16_gram487_leftRows.map Grid.ofRows
private theorem box12112_16_gram487_left_eq : splitChild? row12112Orientation.signs box12112_16_gram487_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram487_left := by decide +kernel

private def box12112_16_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram487_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram487_right : Option (Grid 12) := box12112_16_gram487_rightRows.map Grid.ofRows
private theorem box12112_16_gram487_right_eq : splitChild? row12112Orientation.signs box12112_16_gram487_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram487_right := by decide +kernel

private def box12112_16_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram487_left.bind (run row12112Orientation.signs 21 0x51bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a57285a1947283918350828052b8328132))).map Grid.toRows)
private def box12112_16_gram488_run0 : Option (Grid 12) := box12112_16_gram488_run0Rows.map Grid.ofRows
private theorem box12112_16_gram488_run0_eq : (box12112_16_gram487_left.bind (run row12112Orientation.signs 21 0x51bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a57285a1947283918350828052b8328132)) = box12112_16_gram488_run0 := by decide +kernel

private theorem box12112_16_gram488_run : box12112_16_gram487_left.bind (run row12112Orientation.signs 21 0x51bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a57285a1947283918350828052b8328132) = box12112_16_gram488_run0 :=
  box12112_16_gram488_run0_eq

def box12112_16_gram488 : Tree 12 := .close 21 0x51bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a57285a1947283918350828052b8328132
private theorem box12112_16_gram488_checked : box12112_16_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram487_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram488_run (by decide +kernel)

private def box12112_16_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram487_right.bind (run row12112Orientation.signs 22 0xb1a4b4a2a152a2b142b1425154bab1a5b563b372a152b132a2b1b1a5a194b563b263b37291727132a2857283))).map Grid.toRows)
private def box12112_16_gram489_run0 : Option (Grid 12) := box12112_16_gram489_run0Rows.map Grid.ofRows
private theorem box12112_16_gram489_run0_eq : (box12112_16_gram487_right.bind (run row12112Orientation.signs 22 0xb1a4b4a2a152a2b142b1425154bab1a5b563b372a152b132a2b1b1a5a194b563b263b37291727132a2857283)) = box12112_16_gram489_run0 := by decide +kernel

private theorem box12112_16_gram489_run : box12112_16_gram487_right.bind (run row12112Orientation.signs 22 0xb1a4b4a2a152a2b142b1425154bab1a5b563b372a152b132a2b1b1a5a194b563b263b37291727132a2857283) = box12112_16_gram489_run0 :=
  box12112_16_gram489_run0_eq

def box12112_16_gram489 : Tree 12 := .close 22 0xb1a4b4a2a152a2b142b1425154bab1a5b563b372a152b132a2b1b1a5a194b563b263b37291727132a2857283
private theorem box12112_16_gram489_checked : box12112_16_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram487_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram489_run (by decide +kernel)

def box12112_16_gram487 : Tree 12 := .split 16 0xb132b032b372b563b263b372b263b372b263b372a0525032b263506393626532 2 8 (-149210258988271) box12112_16_gram488 box12112_16_gram489
private theorem box12112_16_gram487_checked : box12112_16_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram486_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram487_run box12112_16_gram487_left_eq box12112_16_gram487_right_eq box12112_16_gram488_checked box12112_16_gram489_checked

private def box12112_16_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram486_right.bind (run row12112Orientation.signs 18 0xb132b563b263b372b362b03272857563b263b372b362a05250327683b2635063b3726532))).map Grid.toRows)
private def box12112_16_gram490_run0 : Option (Grid 12) := box12112_16_gram490_run0Rows.map Grid.ofRows
private theorem box12112_16_gram490_run0_eq : (box12112_16_gram486_right.bind (run row12112Orientation.signs 18 0xb132b563b263b372b362b03272857563b263b372b362a05250327683b2635063b3726532)) = box12112_16_gram490_run0 := by decide +kernel

private theorem box12112_16_gram490_run : box12112_16_gram486_right.bind (run row12112Orientation.signs 18 0xb132b563b263b372b362b03272857563b263b372b362a05250327683b2635063b3726532) = box12112_16_gram490_run0 :=
  box12112_16_gram490_run0_eq

private def box12112_16_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram490_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram490_left : Option (Grid 12) := box12112_16_gram490_leftRows.map Grid.ofRows
private theorem box12112_16_gram490_left_eq : splitChild? row12112Orientation.signs box12112_16_gram490_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram490_left := by decide +kernel

private def box12112_16_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram490_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram490_right : Option (Grid 12) := box12112_16_gram490_rightRows.map Grid.ofRows
private theorem box12112_16_gram490_right_eq : splitChild? row12112Orientation.signs box12112_16_gram490_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram490_right := by decide +kernel

private def box12112_16_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram490_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832))).map Grid.toRows)
private def box12112_16_gram491_run0 : Option (Grid 12) := box12112_16_gram491_run0Rows.map Grid.ofRows
private theorem box12112_16_gram491_run0_eq : (box12112_16_gram490_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832)) = box12112_16_gram491_run0 := by decide +kernel

private theorem box12112_16_gram491_run : box12112_16_gram490_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832) = box12112_16_gram491_run0 :=
  box12112_16_gram491_run0_eq

def box12112_16_gram491 : Tree 12 := .close 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832
private theorem box12112_16_gram491_checked : box12112_16_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram490_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram491_run (by decide +kernel)

private def box12112_16_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram490_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b8a8b5a194b873b563b372917271327283))).map Grid.toRows)
private def box12112_16_gram492_run0 : Option (Grid 12) := box12112_16_gram492_run0Rows.map Grid.ofRows
private theorem box12112_16_gram492_run0_eq : (box12112_16_gram490_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b8a8b5a194b873b563b372917271327283)) = box12112_16_gram492_run0 := by decide +kernel

private theorem box12112_16_gram492_run : box12112_16_gram490_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b8a8b5a194b873b563b372917271327283) = box12112_16_gram492_run0 :=
  box12112_16_gram492_run0_eq

def box12112_16_gram492 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b8a8b5a194b873b563b372917271327283
private theorem box12112_16_gram492_checked : box12112_16_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram490_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram492_run (by decide +kernel)

def box12112_16_gram490 : Tree 12 := .split 18 0xb132b563b263b372b362b03272857563b263b372b362a05250327683b2635063b3726532 2 8 (-149210258988271) box12112_16_gram491 box12112_16_gram492
private theorem box12112_16_gram490_checked : box12112_16_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram486_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram490_run box12112_16_gram490_left_eq box12112_16_gram490_right_eq box12112_16_gram491_checked box12112_16_gram492_checked

def box12112_16_gram486 : Tree 12 := .split 16 0x75327285b063b372753292717285b263b372753272857283b263513260322130 3 6 (51741067376034) box12112_16_gram487 box12112_16_gram490
private theorem box12112_16_gram486_checked : box12112_16_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram486_run box12112_16_gram486_left_eq box12112_16_gram486_right_eq box12112_16_gram487_checked box12112_16_gram490_checked

def box12112_16_gram480 : Tree 12 := .split 1 0xb173 2 3 (36109087950165) box12112_16_gram481 box12112_16_gram486
private theorem box12112_16_gram480_checked : box12112_16_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram480_run box12112_16_gram480_left_eq box12112_16_gram480_right_eq box12112_16_gram481_checked box12112_16_gram486_checked

private def box12112_16_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram479_right.bind (run row12112Orientation.signs 14 0x86b3a6b2b832a2b8a8b5b873b563b263b372b832b173b263b3727283))).map Grid.toRows)
private def box12112_16_gram493_run0 : Option (Grid 12) := box12112_16_gram493_run0Rows.map Grid.ofRows
private theorem box12112_16_gram493_run0_eq : (box12112_16_gram479_right.bind (run row12112Orientation.signs 14 0x86b3a6b2b832a2b8a8b5b873b563b263b372b832b173b263b3727283)) = box12112_16_gram493_run0 := by decide +kernel

private theorem box12112_16_gram493_run : box12112_16_gram479_right.bind (run row12112Orientation.signs 14 0x86b3a6b2b832a2b8a8b5b873b563b263b372b832b173b263b3727283) = box12112_16_gram493_run0 :=
  box12112_16_gram493_run0_eq

private def box12112_16_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram493_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram493_left : Option (Grid 12) := box12112_16_gram493_leftRows.map Grid.ofRows
private theorem box12112_16_gram493_left_eq : splitChild? row12112Orientation.signs box12112_16_gram493_run0 0 0 2 3 (36109087950165) false = box12112_16_gram493_left := by decide +kernel

private def box12112_16_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram493_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram493_right : Option (Grid 12) := box12112_16_gram493_rightRows.map Grid.ofRows
private theorem box12112_16_gram493_right_eq : splitChild? row12112Orientation.signs box12112_16_gram493_run0 0 0 2 3 (36109087950165) true = box12112_16_gram493_right := by decide +kernel

private def box12112_16_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram493_left.bind (run row12112Orientation.signs 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130))).map Grid.toRows)
private def box12112_16_gram494_run0 : Option (Grid 12) := box12112_16_gram494_run0Rows.map Grid.ofRows
private theorem box12112_16_gram494_run0_eq : (box12112_16_gram493_left.bind (run row12112Orientation.signs 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130)) = box12112_16_gram494_run0 := by decide +kernel

private theorem box12112_16_gram494_run : box12112_16_gram493_left.bind (run row12112Orientation.signs 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130) = box12112_16_gram494_run0 :=
  box12112_16_gram494_run0_eq

def box12112_16_gram494 : Tree 12 := .close 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130
private theorem box12112_16_gram494_checked : box12112_16_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram493_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram494_run (by decide +kernel)

private def box12112_16_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram493_right.bind (run row12112Orientation.signs 14 0xb1a5b563b372a1526532b13251325386b2637263b372863265322130))).map Grid.toRows)
private def box12112_16_gram495_run0 : Option (Grid 12) := box12112_16_gram495_run0Rows.map Grid.ofRows
private theorem box12112_16_gram495_run0_eq : (box12112_16_gram493_right.bind (run row12112Orientation.signs 14 0xb1a5b563b372a1526532b13251325386b2637263b372863265322130)) = box12112_16_gram495_run0 := by decide +kernel

private theorem box12112_16_gram495_run : box12112_16_gram493_right.bind (run row12112Orientation.signs 14 0xb1a5b563b372a1526532b13251325386b2637263b372863265322130) = box12112_16_gram495_run0 :=
  box12112_16_gram495_run0_eq

def box12112_16_gram495 : Tree 12 := .close 14 0xb1a5b563b372a1526532b13251325386b2637263b372863265322130
private theorem box12112_16_gram495_checked : box12112_16_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram495_run (by decide +kernel)

def box12112_16_gram493 : Tree 12 := .split 14 0x86b3a6b2b832a2b8a8b5b873b563b263b372b832b173b263b3727283 2 3 (36109087950165) box12112_16_gram494 box12112_16_gram495
private theorem box12112_16_gram493_checked : box12112_16_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram479_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram493_run box12112_16_gram493_left_eq box12112_16_gram493_right_eq box12112_16_gram494_checked box12112_16_gram495_checked

def box12112_16_gram479 : Tree 12 := .split 9 0x7285756372637683b2635163516265326132 2 8 (-137666693116436) box12112_16_gram480 box12112_16_gram493
private theorem box12112_16_gram479_checked : box12112_16_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram459_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram479_run box12112_16_gram479_left_eq box12112_16_gram479_right_eq box12112_16_gram480_checked box12112_16_gram493_checked

def box12112_16_gram459 : Tree 12 := .split 1 0x2130 3 6 (39803604224388) box12112_16_gram460 box12112_16_gram479
theorem box12112_16_gram459_checked : box12112_16_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram458_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram459_run box12112_16_gram459_left_eq box12112_16_gram459_right_eq box12112_16_gram460_checked box12112_16_gram479_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
