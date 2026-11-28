module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram484_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_17_gram485_run0 : Option (Grid 12) := box12112_17_gram485_run0Rows.map Grid.ofRows
private theorem box12112_17_gram485_run0_eq : (box12112_17_gram484_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_17_gram485_run0 := by decide +kernel

private theorem box12112_17_gram485_run : box12112_17_gram484_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_17_gram485_run0 :=
  box12112_17_gram485_run0_eq

private def box12112_17_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram485_run0 0 0 3 6 (40188086196931) false).map Grid.toRows)
private def box12112_17_gram485_left : Option (Grid 12) := box12112_17_gram485_leftRows.map Grid.ofRows
private theorem box12112_17_gram485_left_eq : splitChild? row12112Orientation.signs box12112_17_gram485_run0 0 0 3 6 (40188086196931) false = box12112_17_gram485_left := by decide +kernel

private def box12112_17_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram485_run0 0 0 3 6 (40188086196931) true).map Grid.toRows)
private def box12112_17_gram485_right : Option (Grid 12) := box12112_17_gram485_rightRows.map Grid.ofRows
private theorem box12112_17_gram485_right_eq : splitChild? row12112Orientation.signs box12112_17_gram485_run0 0 0 3 6 (40188086196931) true = box12112_17_gram485_right := by decide +kernel

private def box12112_17_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram485_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_17_gram486_run0 : Option (Grid 12) := box12112_17_gram486_run0Rows.map Grid.ofRows
private theorem box12112_17_gram486_run0_eq : (box12112_17_gram485_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_17_gram486_run0 := by decide +kernel

private theorem box12112_17_gram486_run : box12112_17_gram485_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_17_gram486_run0 :=
  box12112_17_gram486_run0_eq

private def box12112_17_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram486_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram486_left : Option (Grid 12) := box12112_17_gram486_leftRows.map Grid.ofRows
private theorem box12112_17_gram486_left_eq : splitChild? row12112Orientation.signs box12112_17_gram486_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram486_left := by decide +kernel

private def box12112_17_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram486_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram486_right : Option (Grid 12) := box12112_17_gram486_rightRows.map Grid.ofRows
private theorem box12112_17_gram486_right_eq : splitChild? row12112Orientation.signs box12112_17_gram486_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram486_right := by decide +kernel

private theorem box12112_17_gram487_run : box12112_17_gram486_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram486_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram486_left

private def box12112_17_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram486_left 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram487_left : Option (Grid 12) := box12112_17_gram487_leftRows.map Grid.ofRows
private theorem box12112_17_gram487_left_eq : splitChild? row12112Orientation.signs box12112_17_gram486_left 0 0 2 3 (36519799600684) false = box12112_17_gram487_left := by decide +kernel

private def box12112_17_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram486_left 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram487_right : Option (Grid 12) := box12112_17_gram487_rightRows.map Grid.ofRows
private theorem box12112_17_gram487_right_eq : splitChild? row12112Orientation.signs box12112_17_gram486_left 0 0 2 3 (36519799600684) true = box12112_17_gram487_right := by decide +kernel

private def box12112_17_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram487_left.bind (run row12112Orientation.signs 18 0x7283b2637285b37275327285b173b263b372753272857532728572837563b26365322130))).map Grid.toRows)
private def box12112_17_gram488_run0 : Option (Grid 12) := box12112_17_gram488_run0Rows.map Grid.ofRows
private theorem box12112_17_gram488_run0_eq : (box12112_17_gram487_left.bind (run row12112Orientation.signs 18 0x7283b2637285b37275327285b173b263b372753272857532728572837563b26365322130)) = box12112_17_gram488_run0 := by decide +kernel

private theorem box12112_17_gram488_run : box12112_17_gram487_left.bind (run row12112Orientation.signs 18 0x7283b2637285b37275327285b173b263b372753272857532728572837563b26365322130) = box12112_17_gram488_run0 :=
  box12112_17_gram488_run0_eq

private def box12112_17_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram488_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram488_left : Option (Grid 12) := box12112_17_gram488_leftRows.map Grid.ofRows
private theorem box12112_17_gram488_left_eq : splitChild? row12112Orientation.signs box12112_17_gram488_run0 0 0 3 6 (28264891903790) false = box12112_17_gram488_left := by decide +kernel

private def box12112_17_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram488_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram488_right : Option (Grid 12) := box12112_17_gram488_rightRows.map Grid.ofRows
private theorem box12112_17_gram488_right_eq : splitChild? row12112Orientation.signs box12112_17_gram488_run0 0 0 3 6 (28264891903790) true = box12112_17_gram488_right := by decide +kernel

private def box12112_17_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram488_left.bind (run row12112Orientation.signs 8 0xb873b263b372b2635163b37286526132))).map Grid.toRows)
private def box12112_17_gram489_run0 : Option (Grid 12) := box12112_17_gram489_run0Rows.map Grid.ofRows
private theorem box12112_17_gram489_run0_eq : (box12112_17_gram488_left.bind (run row12112Orientation.signs 8 0xb873b263b372b2635163b37286526132)) = box12112_17_gram489_run0 := by decide +kernel

private theorem box12112_17_gram489_run : box12112_17_gram488_left.bind (run row12112Orientation.signs 8 0xb873b263b372b2635163b37286526132) = box12112_17_gram489_run0 :=
  box12112_17_gram489_run0_eq

private def box12112_17_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram489_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram489_left : Option (Grid 12) := box12112_17_gram489_leftRows.map Grid.ofRows
private theorem box12112_17_gram489_left_eq : splitChild? row12112Orientation.signs box12112_17_gram489_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram489_left := by decide +kernel

private def box12112_17_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram489_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram489_right : Option (Grid 12) := box12112_17_gram489_rightRows.map Grid.ofRows
private theorem box12112_17_gram489_right_eq : splitChild? row12112Orientation.signs box12112_17_gram489_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram489_right := by decide +kernel

private def box12112_17_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram489_left.bind (run row12112Orientation.signs 1 0xb372))).map Grid.toRows)
private def box12112_17_gram490_run0 : Option (Grid 12) := box12112_17_gram490_run0Rows.map Grid.ofRows
private theorem box12112_17_gram490_run0_eq : (box12112_17_gram489_left.bind (run row12112Orientation.signs 1 0xb372)) = box12112_17_gram490_run0 := by decide +kernel

private theorem box12112_17_gram490_run : box12112_17_gram489_left.bind (run row12112Orientation.signs 1 0xb372) = box12112_17_gram490_run0 :=
  box12112_17_gram490_run0_eq

private def box12112_17_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram490_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram490_left : Option (Grid 12) := box12112_17_gram490_leftRows.map Grid.ofRows
private theorem box12112_17_gram490_left_eq : splitChild? row12112Orientation.signs box12112_17_gram490_run0 0 0 2 3 (29646888894187) false = box12112_17_gram490_left := by decide +kernel

private def box12112_17_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram490_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram490_right : Option (Grid 12) := box12112_17_gram490_rightRows.map Grid.ofRows
private theorem box12112_17_gram490_right_eq : splitChild? row12112Orientation.signs box12112_17_gram490_run0 0 0 2 3 (29646888894187) true = box12112_17_gram490_right := by decide +kernel

private def box12112_17_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram490_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b13281324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130))).map Grid.toRows)
private def box12112_17_gram491_run0 : Option (Grid 12) := box12112_17_gram491_run0Rows.map Grid.ofRows
private theorem box12112_17_gram491_run0_eq : (box12112_17_gram490_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b13281324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130)) = box12112_17_gram491_run0 := by decide +kernel

private theorem box12112_17_gram491_run : box12112_17_gram490_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b13281324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130) = box12112_17_gram491_run0 :=
  box12112_17_gram491_run0_eq

def box12112_17_gram491 : Tree 12 := .close 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b13281324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130
private theorem box12112_17_gram491_checked : box12112_17_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram490_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram491_run (by decide +kernel)

private def box12112_17_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram490_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_17_gram492_run0 : Option (Grid 12) := box12112_17_gram492_run0Rows.map Grid.ofRows
private theorem box12112_17_gram492_run0_eq : (box12112_17_gram490_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_17_gram492_run0 := by decide +kernel

private theorem box12112_17_gram492_run : box12112_17_gram490_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_17_gram492_run0 :=
  box12112_17_gram492_run0_eq

def box12112_17_gram492 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_17_gram492_checked : box12112_17_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram490_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram492_run (by decide +kernel)

def box12112_17_gram490 : Tree 12 := .split 1 0xb372 2 3 (29646888894187) box12112_17_gram491 box12112_17_gram492
private theorem box12112_17_gram490_checked : box12112_17_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram489_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram490_run box12112_17_gram490_left_eq box12112_17_gram490_right_eq box12112_17_gram491_checked box12112_17_gram492_checked

private def box12112_17_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram489_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a152b83275326532b13281325132a2b8b3875386a8b57283b56381635382b8328632))).map Grid.toRows)
private def box12112_17_gram493_run0 : Option (Grid 12) := box12112_17_gram493_run0Rows.map Grid.ofRows
private theorem box12112_17_gram493_run0_eq : (box12112_17_gram489_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a152b83275326532b13281325132a2b8b3875386a8b57283b56381635382b8328632)) = box12112_17_gram493_run0 := by decide +kernel

private theorem box12112_17_gram493_run : box12112_17_gram489_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a152b83275326532b13281325132a2b8b3875386a8b57283b56381635382b8328632) = box12112_17_gram493_run0 :=
  box12112_17_gram493_run0_eq

def box12112_17_gram493 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a152b83275326532b13281325132a2b8b3875386a8b57283b56381635382b8328632
private theorem box12112_17_gram493_checked : box12112_17_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram493_run (by decide +kernel)

def box12112_17_gram489 : Tree 12 := .split 8 0xb873b263b372b2635163b37286526132 2 8 (-149506922515528) box12112_17_gram490 box12112_17_gram493
private theorem box12112_17_gram489_checked : box12112_17_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram488_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram489_run box12112_17_gram489_left_eq box12112_17_gram489_right_eq box12112_17_gram490_checked box12112_17_gram493_checked

private def box12112_17_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram488_right.bind (run row12112Orientation.signs 12 0xa3b6a8b5b873b563b263b372b2635163b372865265326132))).map Grid.toRows)
private def box12112_17_gram494_run0 : Option (Grid 12) := box12112_17_gram494_run0Rows.map Grid.ofRows
private theorem box12112_17_gram494_run0_eq : (box12112_17_gram488_right.bind (run row12112Orientation.signs 12 0xa3b6a8b5b873b563b263b372b2635163b372865265326132)) = box12112_17_gram494_run0 := by decide +kernel

private theorem box12112_17_gram494_run : box12112_17_gram488_right.bind (run row12112Orientation.signs 12 0xa3b6a8b5b873b563b263b372b2635163b372865265326132) = box12112_17_gram494_run0 :=
  box12112_17_gram494_run0_eq

private def box12112_17_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram494_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram494_left : Option (Grid 12) := box12112_17_gram494_leftRows.map Grid.ofRows
private theorem box12112_17_gram494_left_eq : splitChild? row12112Orientation.signs box12112_17_gram494_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram494_left := by decide +kernel

private def box12112_17_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram494_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram494_right : Option (Grid 12) := box12112_17_gram494_rightRows.map Grid.ofRows
private theorem box12112_17_gram494_right_eq : splitChild? row12112Orientation.signs box12112_17_gram494_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram494_right := by decide +kernel

private def box12112_17_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram494_left.bind (run row12112Orientation.signs 14 0xa6b2b263a253a3b2b372b263a253b372a3b5b563b263b372a2857283))).map Grid.toRows)
private def box12112_17_gram495_run0 : Option (Grid 12) := box12112_17_gram495_run0Rows.map Grid.ofRows
private theorem box12112_17_gram495_run0_eq : (box12112_17_gram494_left.bind (run row12112Orientation.signs 14 0xa6b2b263a253a3b2b372b263a253b372a3b5b563b263b372a2857283)) = box12112_17_gram495_run0 := by decide +kernel

private theorem box12112_17_gram495_run : box12112_17_gram494_left.bind (run row12112Orientation.signs 14 0xa6b2b263a253a3b2b372b263a253b372a3b5b563b263b372a2857283) = box12112_17_gram495_run0 :=
  box12112_17_gram495_run0_eq

private def box12112_17_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram495_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram495_left : Option (Grid 12) := box12112_17_gram495_leftRows.map Grid.ofRows
private theorem box12112_17_gram495_left_eq : splitChild? row12112Orientation.signs box12112_17_gram495_run0 0 0 2 3 (29646888894187) false = box12112_17_gram495_left := by decide +kernel

private def box12112_17_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram495_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram495_right : Option (Grid 12) := box12112_17_gram495_rightRows.map Grid.ofRows
private theorem box12112_17_gram495_right_eq : splitChild? row12112Orientation.signs box12112_17_gram495_run0 0 0 2 3 (29646888894187) true = box12112_17_gram495_right := by decide +kernel

private def box12112_17_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram495_left.bind (run row12112Orientation.signs 26 0x31b6b1a5b563b372a1325132a2b85386a186a8b5a3b5a3657283b873b563b263816351635382b372b83286326532b13261322130))).map Grid.toRows)
private def box12112_17_gram496_run0 : Option (Grid 12) := box12112_17_gram496_run0Rows.map Grid.ofRows
private theorem box12112_17_gram496_run0_eq : (box12112_17_gram495_left.bind (run row12112Orientation.signs 26 0x31b6b1a5b563b372a1325132a2b85386a186a8b5a3b5a3657283b873b563b263816351635382b372b83286326532b13261322130)) = box12112_17_gram496_run0 := by decide +kernel

private theorem box12112_17_gram496_run : box12112_17_gram495_left.bind (run row12112Orientation.signs 26 0x31b6b1a5b563b372a1325132a2b85386a186a8b5a3b5a3657283b873b563b263816351635382b372b83286326532b13261322130) = box12112_17_gram496_run0 :=
  box12112_17_gram496_run0_eq

def box12112_17_gram496 : Tree 12 := .close 26 0x31b6b1a5b563b372a1325132a2b85386a186a8b5a3b5a3657283b873b563b263816351635382b372b83286326532b13261322130
private theorem box12112_17_gram496_checked : box12112_17_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram496_run (by decide +kernel)

private def box12112_17_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram495_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_17_gram497_run0 : Option (Grid 12) := box12112_17_gram497_run0Rows.map Grid.ofRows
private theorem box12112_17_gram497_run0_eq : (box12112_17_gram495_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_17_gram497_run0 := by decide +kernel

private theorem box12112_17_gram497_run : box12112_17_gram495_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_17_gram497_run0 :=
  box12112_17_gram497_run0_eq

def box12112_17_gram497 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_17_gram497_checked : box12112_17_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram497_run (by decide +kernel)

def box12112_17_gram495 : Tree 12 := .split 14 0xa6b2b263a253a3b2b372b263a253b372a3b5b563b263b372a2857283 2 3 (29646888894187) box12112_17_gram496 box12112_17_gram497
private theorem box12112_17_gram495_checked : box12112_17_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram495_run box12112_17_gram495_left_eq box12112_17_gram495_right_eq box12112_17_gram496_checked box12112_17_gram497_checked

private def box12112_17_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram494_right.bind (run row12112Orientation.signs 20 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5728381635382b8328632))).map Grid.toRows)
private def box12112_17_gram498_run0 : Option (Grid 12) := box12112_17_gram498_run0Rows.map Grid.ofRows
private theorem box12112_17_gram498_run0_eq : (box12112_17_gram494_right.bind (run row12112Orientation.signs 20 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5728381635382b8328632)) = box12112_17_gram498_run0 := by decide +kernel

private theorem box12112_17_gram498_run : box12112_17_gram494_right.bind (run row12112Orientation.signs 20 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5728381635382b8328632) = box12112_17_gram498_run0 :=
  box12112_17_gram498_run0_eq

def box12112_17_gram498 : Tree 12 := .close 20 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5728381635382b8328632
private theorem box12112_17_gram498_checked : box12112_17_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram498_run (by decide +kernel)

def box12112_17_gram494 : Tree 12 := .split 12 0xa3b6a8b5b873b563b263b372b2635163b372865265326132 2 8 (-149506922515528) box12112_17_gram495 box12112_17_gram498
private theorem box12112_17_gram494_checked : box12112_17_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram488_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram494_run box12112_17_gram494_left_eq box12112_17_gram494_right_eq box12112_17_gram495_checked box12112_17_gram498_checked

def box12112_17_gram488 : Tree 12 := .split 18 0x7283b2637285b37275327285b173b263b372753272857532728572837563b26365322130 3 6 (28264891903790) box12112_17_gram489 box12112_17_gram494
private theorem box12112_17_gram488_checked : box12112_17_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram487_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram488_run box12112_17_gram488_left_eq box12112_17_gram488_right_eq box12112_17_gram489_checked box12112_17_gram494_checked

private def box12112_17_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram487_right.bind (run row12112Orientation.signs 24 0x728575327132728591727532728575327285753272857532728550327521728572835063b16265326132513260322130))).map Grid.toRows)
private def box12112_17_gram499_run0 : Option (Grid 12) := box12112_17_gram499_run0Rows.map Grid.ofRows
private theorem box12112_17_gram499_run0_eq : (box12112_17_gram487_right.bind (run row12112Orientation.signs 24 0x728575327132728591727532728575327285753272857532728550327521728572835063b16265326132513260322130)) = box12112_17_gram499_run0 := by decide +kernel

private theorem box12112_17_gram499_run : box12112_17_gram487_right.bind (run row12112Orientation.signs 24 0x728575327132728591727532728575327285753272857532728550327521728572835063b16265326132513260322130) = box12112_17_gram499_run0 :=
  box12112_17_gram499_run0_eq

private def box12112_17_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram499_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram499_left : Option (Grid 12) := box12112_17_gram499_leftRows.map Grid.ofRows
private theorem box12112_17_gram499_left_eq : splitChild? row12112Orientation.signs box12112_17_gram499_run0 0 0 3 6 (28264891903790) false = box12112_17_gram499_left := by decide +kernel

private def box12112_17_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram499_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram499_right : Option (Grid 12) := box12112_17_gram499_rightRows.map Grid.ofRows
private theorem box12112_17_gram499_right_eq : splitChild? row12112Orientation.signs box12112_17_gram499_run0 0 0 3 6 (28264891903790) true = box12112_17_gram499_right := by decide +kernel

private def box12112_17_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram499_left.bind (run row12112Orientation.signs 16 0xb132b563b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_17_gram500_run0 : Option (Grid 12) := box12112_17_gram500_run0Rows.map Grid.ofRows
private theorem box12112_17_gram500_run0_eq : (box12112_17_gram499_left.bind (run row12112Orientation.signs 16 0xb132b563b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_17_gram500_run0 := by decide +kernel

private theorem box12112_17_gram500_run : box12112_17_gram499_left.bind (run row12112Orientation.signs 16 0xb132b563b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_17_gram500_run0 :=
  box12112_17_gram500_run0_eq

private def box12112_17_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram500_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram500_left : Option (Grid 12) := box12112_17_gram500_leftRows.map Grid.ofRows
private theorem box12112_17_gram500_left_eq : splitChild? row12112Orientation.signs box12112_17_gram500_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram500_left := by decide +kernel

private def box12112_17_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram500_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram500_right : Option (Grid 12) := box12112_17_gram500_rightRows.map Grid.ofRows
private theorem box12112_17_gram500_right_eq : splitChild? row12112Orientation.signs box12112_17_gram500_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram500_right := by decide +kernel

private def box12112_17_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram500_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_17_gram501_run0 : Option (Grid 12) := box12112_17_gram501_run0Rows.map Grid.ofRows
private theorem box12112_17_gram501_run0_eq : (box12112_17_gram500_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_17_gram501_run0 := by decide +kernel

private theorem box12112_17_gram501_run : box12112_17_gram500_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_17_gram501_run0 :=
  box12112_17_gram501_run0_eq

def box12112_17_gram501 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_17_gram501_checked : box12112_17_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram500_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram501_run (by decide +kernel)

private def box12112_17_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram500_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b3729362a152b132a2b19271b263b372b1a5a194728391838132))).map Grid.toRows)
private def box12112_17_gram502_run0 : Option (Grid 12) := box12112_17_gram502_run0Rows.map Grid.ofRows
private theorem box12112_17_gram502_run0_eq : (box12112_17_gram500_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b3729362a152b132a2b19271b263b372b1a5a194728391838132)) = box12112_17_gram502_run0 := by decide +kernel

private theorem box12112_17_gram502_run : box12112_17_gram500_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b3729362a152b132a2b19271b263b372b1a5a194728391838132) = box12112_17_gram502_run0 :=
  box12112_17_gram502_run0_eq

def box12112_17_gram502 : Tree 12 := .close 18 0x51bab1a5a1949183b563b3729362a152b132a2b19271b263b372b1a5a194728391838132
private theorem box12112_17_gram502_checked : box12112_17_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram502_run (by decide +kernel)

def box12112_17_gram500 : Tree 12 := .split 16 0xb132b563b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-149506922515528) box12112_17_gram501 box12112_17_gram502
private theorem box12112_17_gram500_checked : box12112_17_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram499_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram500_run box12112_17_gram500_left_eq box12112_17_gram500_right_eq box12112_17_gram501_checked box12112_17_gram502_checked

private def box12112_17_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram499_right.bind (run row12112Orientation.signs 24 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271))).map Grid.toRows)
private def box12112_17_gram503_run0 : Option (Grid 12) := box12112_17_gram503_run0Rows.map Grid.ofRows
private theorem box12112_17_gram503_run0_eq : (box12112_17_gram499_right.bind (run row12112Orientation.signs 24 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271)) = box12112_17_gram503_run0 := by decide +kernel

private theorem box12112_17_gram503_run : box12112_17_gram499_right.bind (run row12112Orientation.signs 24 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271) = box12112_17_gram503_run0 :=
  box12112_17_gram503_run0_eq

private def box12112_17_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram503_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram503_left : Option (Grid 12) := box12112_17_gram503_leftRows.map Grid.ofRows
private theorem box12112_17_gram503_left_eq : splitChild? row12112Orientation.signs box12112_17_gram503_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram503_left := by decide +kernel

private def box12112_17_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram503_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram503_right : Option (Grid 12) := box12112_17_gram503_rightRows.map Grid.ofRows
private theorem box12112_17_gram503_right_eq : splitChild? row12112Orientation.signs box12112_17_gram503_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram503_right := by decide +kernel

private def box12112_17_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram503_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_17_gram504_run0 : Option (Grid 12) := box12112_17_gram504_run0Rows.map Grid.ofRows
private theorem box12112_17_gram504_run0_eq : (box12112_17_gram503_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_17_gram504_run0 := by decide +kernel

private theorem box12112_17_gram504_run : box12112_17_gram503_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_17_gram504_run0 :=
  box12112_17_gram504_run0_eq

def box12112_17_gram504 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_17_gram504_checked : box12112_17_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram503_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram504_run (by decide +kernel)

private def box12112_17_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram503_right.bind (run row12112Orientation.signs 32 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563a152b132a2b1b1a5b372a152a2b1a150a0b8a8b5b873b563b263a052b132b032a285b372a8b5a194b873b563b263b063b37291727132728350828052))).map Grid.toRows)
private def box12112_17_gram505_run0 : Option (Grid 12) := box12112_17_gram505_run0Rows.map Grid.ofRows
private theorem box12112_17_gram505_run0_eq : (box12112_17_gram503_right.bind (run row12112Orientation.signs 32 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563a152b132a2b1b1a5b372a152a2b1a150a0b8a8b5b873b563b263a052b132b032a285b372a8b5a194b873b563b263b063b37291727132728350828052)) = box12112_17_gram505_run0 := by decide +kernel

private def box12112_17_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram505_run0.bind (run row12112Orientation.signs 12 0xa154a1b2a1525432a2b142b15461a2514251532154ba51ba))).map Grid.toRows)
private def box12112_17_gram505_run32 : Option (Grid 12) := box12112_17_gram505_run32Rows.map Grid.ofRows
private theorem box12112_17_gram505_run32_eq : (box12112_17_gram505_run0.bind (run row12112Orientation.signs 12 0xa154a1b2a1525432a2b142b15461a2514251532154ba51ba)) = box12112_17_gram505_run32 := by decide +kernel

private theorem box12112_17_gram505_run : box12112_17_gram503_right.bind (run row12112Orientation.signs 44 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563a152b132a2b1b1a5b372a152a2b1a150a0b8a8b5b873b563b263a052b132b032a285b372a8b5a194b873b563b263b063b37291727132728350828052) = box12112_17_gram505_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563a152b132a2b1b1a5b372a152a2b1a150a0b8a8b5b873b563b263a052b132b032a285b372a8b5a194b873b563b263b063b37291727132728350828052 box12112_17_gram505_run0_eq (box12112_17_gram505_run32_eq)

def box12112_17_gram505 : Tree 12 := .close 44 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563a152b132a2b1b1a5b372a152a2b1a150a0b8a8b5b873b563b263a052b132b032a285b372a8b5a194b873b563b263b063b37291727132728350828052
private theorem box12112_17_gram505_checked : box12112_17_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram505_run (by decide +kernel)

def box12112_17_gram503 : Tree 12 := .split 24 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271 2 8 (-149506922515528) box12112_17_gram504 box12112_17_gram505
private theorem box12112_17_gram503_checked : box12112_17_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram499_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram503_run box12112_17_gram503_left_eq box12112_17_gram503_right_eq box12112_17_gram504_checked box12112_17_gram505_checked

def box12112_17_gram499 : Tree 12 := .split 24 0x728575327132728591727532728575327285753272857532728550327521728572835063b16265326132513260322130 3 6 (28264891903790) box12112_17_gram500 box12112_17_gram503
private theorem box12112_17_gram499_checked : box12112_17_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram499_run box12112_17_gram499_left_eq box12112_17_gram499_right_eq box12112_17_gram500_checked box12112_17_gram503_checked

def box12112_17_gram487 : Tree 12 := .split 0 0x0 2 3 (36519799600684) box12112_17_gram488 box12112_17_gram499
private theorem box12112_17_gram487_checked : box12112_17_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram486_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram487_run box12112_17_gram487_left_eq box12112_17_gram487_right_eq box12112_17_gram488_checked box12112_17_gram499_checked

private def box12112_17_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram486_right.bind (run row12112Orientation.signs 22 0x726376b3b263b372b263726376b3b372b2637263a28576b3b372b263b372b263b372b173b263728372858652))).map Grid.toRows)
private def box12112_17_gram506_run0 : Option (Grid 12) := box12112_17_gram506_run0Rows.map Grid.ofRows
private theorem box12112_17_gram506_run0_eq : (box12112_17_gram486_right.bind (run row12112Orientation.signs 22 0x726376b3b263b372b263726376b3b372b2637263a28576b3b372b263b372b263b372b173b263728372858652)) = box12112_17_gram506_run0 := by decide +kernel

private theorem box12112_17_gram506_run : box12112_17_gram486_right.bind (run row12112Orientation.signs 22 0x726376b3b263b372b263726376b3b372b2637263a28576b3b372b263b372b263b372b173b263728372858652) = box12112_17_gram506_run0 :=
  box12112_17_gram506_run0_eq

private def box12112_17_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram506_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram506_left : Option (Grid 12) := box12112_17_gram506_leftRows.map Grid.ofRows
private theorem box12112_17_gram506_left_eq : splitChild? row12112Orientation.signs box12112_17_gram506_run0 0 0 2 3 (36519799600684) false = box12112_17_gram506_left := by decide +kernel

private def box12112_17_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram506_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram506_right : Option (Grid 12) := box12112_17_gram506_rightRows.map Grid.ofRows
private theorem box12112_17_gram506_right_eq : splitChild? row12112Orientation.signs box12112_17_gram506_run0 0 0 2 3 (36519799600684) true = box12112_17_gram506_right := by decide +kernel

private def box12112_17_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram506_left.bind (run row12112Orientation.signs 21 0x51baa1b8b1a5b873b563a152b13281325132a2b8b3875386a8b5b873b563b26381635163b83286322130))).map Grid.toRows)
private def box12112_17_gram507_run0 : Option (Grid 12) := box12112_17_gram507_run0Rows.map Grid.ofRows
private theorem box12112_17_gram507_run0_eq : (box12112_17_gram506_left.bind (run row12112Orientation.signs 21 0x51baa1b8b1a5b873b563a152b13281325132a2b8b3875386a8b5b873b563b26381635163b83286322130)) = box12112_17_gram507_run0 := by decide +kernel

private theorem box12112_17_gram507_run : box12112_17_gram506_left.bind (run row12112Orientation.signs 21 0x51baa1b8b1a5b873b563a152b13281325132a2b8b3875386a8b5b873b563b26381635163b83286322130) = box12112_17_gram507_run0 :=
  box12112_17_gram507_run0_eq

def box12112_17_gram507 : Tree 12 := .close 21 0x51baa1b8b1a5b873b563a152b13281325132a2b8b3875386a8b5b873b563b26381635163b83286322130
private theorem box12112_17_gram507_checked : box12112_17_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram506_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram507_run (by decide +kernel)

private def box12112_17_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram506_right.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5b873b563b372a152b8326532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632653261322130))).map Grid.toRows)
private def box12112_17_gram508_run0 : Option (Grid 12) := box12112_17_gram508_run0Rows.map Grid.ofRows
private theorem box12112_17_gram508_run0_eq : (box12112_17_gram506_right.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5b873b563b372a152b8326532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632653261322130)) = box12112_17_gram508_run0 := by decide +kernel

private theorem box12112_17_gram508_run : box12112_17_gram506_right.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5b873b563b372a152b8326532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632653261322130) = box12112_17_gram508_run0 :=
  box12112_17_gram508_run0_eq

def box12112_17_gram508 : Tree 12 := .close 27 0x51baa1b8a8b5b1a5b873b563b372a152b8326532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632653261322130
private theorem box12112_17_gram508_checked : box12112_17_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram508_run (by decide +kernel)

def box12112_17_gram506 : Tree 12 := .split 22 0x726376b3b263b372b263726376b3b372b2637263a28576b3b372b263b372b263b372b173b263728372858652 2 3 (36519799600684) box12112_17_gram507 box12112_17_gram508
private theorem box12112_17_gram506_checked : box12112_17_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram486_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram506_run box12112_17_gram506_left_eq box12112_17_gram506_right_eq box12112_17_gram507_checked box12112_17_gram508_checked

def box12112_17_gram486 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-137985745758452) box12112_17_gram487 box12112_17_gram506
private theorem box12112_17_gram486_checked : box12112_17_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram485_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram486_run box12112_17_gram486_left_eq box12112_17_gram486_right_eq box12112_17_gram487_checked box12112_17_gram506_checked

private def box12112_17_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram485_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_17_gram509_run0 : Option (Grid 12) := box12112_17_gram509_run0Rows.map Grid.ofRows
private theorem box12112_17_gram509_run0_eq : (box12112_17_gram485_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132)) = box12112_17_gram509_run0 := by decide +kernel

private theorem box12112_17_gram509_run : box12112_17_gram485_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132) = box12112_17_gram509_run0 :=
  box12112_17_gram509_run0_eq

private def box12112_17_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram509_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram509_left : Option (Grid 12) := box12112_17_gram509_leftRows.map Grid.ofRows
private theorem box12112_17_gram509_left_eq : splitChild? row12112Orientation.signs box12112_17_gram509_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram509_left := by decide +kernel

private def box12112_17_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram509_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram509_right : Option (Grid 12) := box12112_17_gram509_rightRows.map Grid.ofRows
private theorem box12112_17_gram509_right_eq : splitChild? row12112Orientation.signs box12112_17_gram509_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram509_right := by decide +kernel

private def box12112_17_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram509_left.bind (run row12112Orientation.signs 3 0xb173b3727283))).map Grid.toRows)
private def box12112_17_gram510_run0 : Option (Grid 12) := box12112_17_gram510_run0Rows.map Grid.ofRows
private theorem box12112_17_gram510_run0_eq : (box12112_17_gram509_left.bind (run row12112Orientation.signs 3 0xb173b3727283)) = box12112_17_gram510_run0 := by decide +kernel

private theorem box12112_17_gram510_run : box12112_17_gram509_left.bind (run row12112Orientation.signs 3 0xb173b3727283) = box12112_17_gram510_run0 :=
  box12112_17_gram510_run0_eq

private def box12112_17_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram510_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram510_left : Option (Grid 12) := box12112_17_gram510_leftRows.map Grid.ofRows
private theorem box12112_17_gram510_left_eq : splitChild? row12112Orientation.signs box12112_17_gram510_run0 0 0 2 3 (36519799600684) false = box12112_17_gram510_left := by decide +kernel

private def box12112_17_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram510_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram510_right : Option (Grid 12) := box12112_17_gram510_rightRows.map Grid.ofRows
private theorem box12112_17_gram510_right_eq : splitChild? row12112Orientation.signs box12112_17_gram510_run0 0 0 2 3 (36519799600684) true = box12112_17_gram510_right := by decide +kernel

private def box12112_17_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram510_left.bind (run row12112Orientation.signs 19 0xa3b6a6b2b372b263b372b263b372b26372837285b37275327285b263b3727532728351322130))).map Grid.toRows)
private def box12112_17_gram511_run0 : Option (Grid 12) := box12112_17_gram511_run0Rows.map Grid.ofRows
private theorem box12112_17_gram511_run0_eq : (box12112_17_gram510_left.bind (run row12112Orientation.signs 19 0xa3b6a6b2b372b263b372b263b372b26372837285b37275327285b263b3727532728351322130)) = box12112_17_gram511_run0 := by decide +kernel

private theorem box12112_17_gram511_run : box12112_17_gram510_left.bind (run row12112Orientation.signs 19 0xa3b6a6b2b372b263b372b263b372b26372837285b37275327285b263b3727532728351322130) = box12112_17_gram511_run0 :=
  box12112_17_gram511_run0_eq

private def box12112_17_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram511_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram511_left : Option (Grid 12) := box12112_17_gram511_leftRows.map Grid.ofRows
private theorem box12112_17_gram511_left_eq : splitChild? row12112Orientation.signs box12112_17_gram511_run0 0 0 3 6 (52111280490072) false = box12112_17_gram511_left := by decide +kernel

private def box12112_17_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram511_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram511_right : Option (Grid 12) := box12112_17_gram511_rightRows.map Grid.ofRows
private theorem box12112_17_gram511_right_eq : splitChild? row12112Orientation.signs box12112_17_gram511_run0 0 0 3 6 (52111280490072) true = box12112_17_gram511_right := by decide +kernel

private def box12112_17_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram511_left.bind (run row12112Orientation.signs 9 0xa632a3b5b873a3b68673b563763265326132))).map Grid.toRows)
private def box12112_17_gram512_run0 : Option (Grid 12) := box12112_17_gram512_run0Rows.map Grid.ofRows
private theorem box12112_17_gram512_run0_eq : (box12112_17_gram511_left.bind (run row12112Orientation.signs 9 0xa632a3b5b873a3b68673b563763265326132)) = box12112_17_gram512_run0 := by decide +kernel

private theorem box12112_17_gram512_run : box12112_17_gram511_left.bind (run row12112Orientation.signs 9 0xa632a3b5b873a3b68673b563763265326132) = box12112_17_gram512_run0 :=
  box12112_17_gram512_run0_eq

private def box12112_17_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram512_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram512_left : Option (Grid 12) := box12112_17_gram512_leftRows.map Grid.ofRows
private theorem box12112_17_gram512_left_eq : splitChild? row12112Orientation.signs box12112_17_gram512_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram512_left := by decide +kernel

private def box12112_17_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram512_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram512_right : Option (Grid 12) := box12112_17_gram512_rightRows.map Grid.ofRows
private theorem box12112_17_gram512_right_eq : splitChild? row12112Orientation.signs box12112_17_gram512_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram512_right := by decide +kernel

private def box12112_17_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram512_left.bind (run row12112Orientation.signs 7 0xb263a253a3b2b372b263a2857283))).map Grid.toRows)
private def box12112_17_gram513_run0 : Option (Grid 12) := box12112_17_gram513_run0Rows.map Grid.ofRows
private theorem box12112_17_gram513_run0_eq : (box12112_17_gram512_left.bind (run row12112Orientation.signs 7 0xb263a253a3b2b372b263a2857283)) = box12112_17_gram513_run0 := by decide +kernel

private theorem box12112_17_gram513_run : box12112_17_gram512_left.bind (run row12112Orientation.signs 7 0xb263a253a3b2b372b263a2857283) = box12112_17_gram513_run0 :=
  box12112_17_gram513_run0_eq

private def box12112_17_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram513_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram513_left : Option (Grid 12) := box12112_17_gram513_leftRows.map Grid.ofRows
private theorem box12112_17_gram513_left_eq : splitChild? row12112Orientation.signs box12112_17_gram513_run0 0 0 2 3 (29646888894187) false = box12112_17_gram513_left := by decide +kernel

private def box12112_17_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram513_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram513_right : Option (Grid 12) := box12112_17_gram513_rightRows.map Grid.ofRows
private theorem box12112_17_gram513_right_eq : splitChild? row12112Orientation.signs box12112_17_gram513_run0 0 0 2 3 (29646888894187) true = box12112_17_gram513_right := by decide +kernel

private def box12112_17_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram513_left.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b873b563816351635382b372b362b8328632b13261322130))).map Grid.toRows)
private def box12112_17_gram514_run0 : Option (Grid 12) := box12112_17_gram514_run0Rows.map Grid.ofRows
private theorem box12112_17_gram514_run0_eq : (box12112_17_gram513_left.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b873b563816351635382b372b362b8328632b13261322130)) = box12112_17_gram514_run0 := by decide +kernel

private theorem box12112_17_gram514_run : box12112_17_gram513_left.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b873b563816351635382b372b362b8328632b13261322130) = box12112_17_gram514_run0 :=
  box12112_17_gram514_run0_eq

def box12112_17_gram514 : Tree 12 := .close 16 0x51baa1b8a186a8b5b873b563816351635382b372b362b8328632b13261322130
private theorem box12112_17_gram514_checked : box12112_17_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram513_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram514_run (by decide +kernel)

private def box12112_17_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram513_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5639162a1526532b1326132513292712130))).map Grid.toRows)
private def box12112_17_gram515_run0 : Option (Grid 12) := box12112_17_gram515_run0Rows.map Grid.ofRows
private theorem box12112_17_gram515_run0_eq : (box12112_17_gram513_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5639162a1526532b1326132513292712130)) = box12112_17_gram515_run0 := by decide +kernel

private theorem box12112_17_gram515_run : box12112_17_gram513_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5639162a1526532b1326132513292712130) = box12112_17_gram515_run0 :=
  box12112_17_gram515_run0_eq

def box12112_17_gram515 : Tree 12 := .close 11 0xb1a5a194b5639162a1526532b1326132513292712130
private theorem box12112_17_gram515_checked : box12112_17_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram513_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram515_run (by decide +kernel)

def box12112_17_gram513 : Tree 12 := .split 7 0xb263a253a3b2b372b263a2857283 2 3 (29646888894187) box12112_17_gram514 box12112_17_gram515
private theorem box12112_17_gram513_checked : box12112_17_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram513_run box12112_17_gram513_left_eq box12112_17_gram513_right_eq box12112_17_gram514_checked box12112_17_gram515_checked

private def box12112_17_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram512_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b3726532b132813251325386a186a8b57283b563816351635382b8328632))).map Grid.toRows)
private def box12112_17_gram516_run0 : Option (Grid 12) := box12112_17_gram516_run0Rows.map Grid.ofRows
private theorem box12112_17_gram516_run0_eq : (box12112_17_gram512_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b3726532b132813251325386a186a8b57283b563816351635382b8328632)) = box12112_17_gram516_run0 := by decide +kernel

private theorem box12112_17_gram516_run : box12112_17_gram512_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b3726532b132813251325386a186a8b57283b563816351635382b8328632) = box12112_17_gram516_run0 :=
  box12112_17_gram516_run0_eq

def box12112_17_gram516 : Tree 12 := .close 20 0x51baa1b8b1a5b873b563b3726532b132813251325386a186a8b57283b563816351635382b8328632
private theorem box12112_17_gram516_checked : box12112_17_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram516_run (by decide +kernel)

def box12112_17_gram512 : Tree 12 := .split 9 0xa632a3b5b873a3b68673b563763265326132 2 8 (-149506922515528) box12112_17_gram513 box12112_17_gram516
private theorem box12112_17_gram512_checked : box12112_17_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram512_run box12112_17_gram512_left_eq box12112_17_gram512_right_eq box12112_17_gram513_checked box12112_17_gram516_checked

private def box12112_17_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram511_right.bind (run row12112Orientation.signs 26 0x215351bab1a5a165a6b3b563a163b372a352a152a632a3b8a2b8a8b5a3b5a28582b372b3b873b563b2635163b3626532b1326132))).map Grid.toRows)
private def box12112_17_gram517_run0 : Option (Grid 12) := box12112_17_gram517_run0Rows.map Grid.ofRows
private theorem box12112_17_gram517_run0_eq : (box12112_17_gram511_right.bind (run row12112Orientation.signs 26 0x215351bab1a5a165a6b3b563a163b372a352a152a632a3b8a2b8a8b5a3b5a28582b372b3b873b563b2635163b3626532b1326132)) = box12112_17_gram517_run0 := by decide +kernel

private theorem box12112_17_gram517_run : box12112_17_gram511_right.bind (run row12112Orientation.signs 26 0x215351bab1a5a165a6b3b563a163b372a352a152a632a3b8a2b8a8b5a3b5a28582b372b3b873b563b2635163b3626532b1326132) = box12112_17_gram517_run0 :=
  box12112_17_gram517_run0_eq

def box12112_17_gram517 : Tree 12 := .close 26 0x215351bab1a5a165a6b3b563a163b372a352a152a632a3b8a2b8a8b5a3b5a28582b372b3b873b563b2635163b3626532b1326132
private theorem box12112_17_gram517_checked : box12112_17_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram517_run (by decide +kernel)

def box12112_17_gram511 : Tree 12 := .split 19 0xa3b6a6b2b372b263b372b263b372b26372837285b37275327285b263b3727532728351322130 3 6 (52111280490072) box12112_17_gram512 box12112_17_gram517
private theorem box12112_17_gram511_checked : box12112_17_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram511_run box12112_17_gram511_left_eq box12112_17_gram511_right_eq box12112_17_gram512_checked box12112_17_gram517_checked

private def box12112_17_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram510_right.bind (run row12112Orientation.signs 20 0x7285753292717285753271327285b063b372917275327285b263b37275327283b263513260322130))).map Grid.toRows)
private def box12112_17_gram518_run0 : Option (Grid 12) := box12112_17_gram518_run0Rows.map Grid.ofRows
private theorem box12112_17_gram518_run0_eq : (box12112_17_gram510_right.bind (run row12112Orientation.signs 20 0x7285753292717285753271327285b063b372917275327285b263b37275327283b263513260322130)) = box12112_17_gram518_run0 := by decide +kernel

private theorem box12112_17_gram518_run : box12112_17_gram510_right.bind (run row12112Orientation.signs 20 0x7285753292717285753271327285b063b372917275327285b263b37275327283b263513260322130) = box12112_17_gram518_run0 :=
  box12112_17_gram518_run0_eq

private def box12112_17_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram518_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram518_left : Option (Grid 12) := box12112_17_gram518_leftRows.map Grid.ofRows
private theorem box12112_17_gram518_left_eq : splitChild? row12112Orientation.signs box12112_17_gram518_run0 0 0 3 6 (52111280490072) false = box12112_17_gram518_left := by decide +kernel

private def box12112_17_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram518_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram518_right : Option (Grid 12) := box12112_17_gram518_rightRows.map Grid.ofRows
private theorem box12112_17_gram518_right_eq : splitChild? row12112Orientation.signs box12112_17_gram518_run0 0 0 3 6 (52111280490072) true = box12112_17_gram518_right := by decide +kernel

private def box12112_17_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram518_left.bind (run row12112Orientation.signs 24 0xb132b032a8b5b563b263b372b263b372b263b372b263b372b263b372b263b372a0525032b2635063b372936265326132))).map Grid.toRows)
private def box12112_17_gram519_run0 : Option (Grid 12) := box12112_17_gram519_run0Rows.map Grid.ofRows
private theorem box12112_17_gram519_run0_eq : (box12112_17_gram518_left.bind (run row12112Orientation.signs 24 0xb132b032a8b5b563b263b372b263b372b263b372b263b372b263b372b263b372a0525032b2635063b372936265326132)) = box12112_17_gram519_run0 := by decide +kernel

private theorem box12112_17_gram519_run : box12112_17_gram518_left.bind (run row12112Orientation.signs 24 0xb132b032a8b5b563b263b372b263b372b263b372b263b372b263b372b263b372a0525032b2635063b372936265326132) = box12112_17_gram519_run0 :=
  box12112_17_gram519_run0_eq

private def box12112_17_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram519_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram519_left : Option (Grid 12) := box12112_17_gram519_leftRows.map Grid.ofRows
private theorem box12112_17_gram519_left_eq : splitChild? row12112Orientation.signs box12112_17_gram519_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram519_left := by decide +kernel

private def box12112_17_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram519_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram519_right : Option (Grid 12) := box12112_17_gram519_rightRows.map Grid.ofRows
private theorem box12112_17_gram519_right_eq : splitChild? row12112Orientation.signs box12112_17_gram519_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram519_right := by decide +kernel

private def box12112_17_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram519_left.bind (run row12112Orientation.signs 24 0x5132325151bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132))).map Grid.toRows)
private def box12112_17_gram520_run0 : Option (Grid 12) := box12112_17_gram520_run0Rows.map Grid.ofRows
private theorem box12112_17_gram520_run0_eq : (box12112_17_gram519_left.bind (run row12112Orientation.signs 24 0x5132325151bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132)) = box12112_17_gram520_run0 := by decide +kernel

private theorem box12112_17_gram520_run : box12112_17_gram519_left.bind (run row12112Orientation.signs 24 0x5132325151bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132) = box12112_17_gram520_run0 :=
  box12112_17_gram520_run0_eq

def box12112_17_gram520 : Tree 12 := .close 24 0x5132325151bab1a5a194b563b3729172a1527132a2b1a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132
private theorem box12112_17_gram520_checked : box12112_17_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram519_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram520_run (by decide +kernel)

private def box12112_17_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram519_right.bind (run row12112Orientation.signs 30 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563b263a152a2b1b1a5a152b132a2b1b372b132a194b563b263b372917271327283))).map Grid.toRows)
private def box12112_17_gram521_run0 : Option (Grid 12) := box12112_17_gram521_run0Rows.map Grid.ofRows
private theorem box12112_17_gram521_run0_eq : (box12112_17_gram519_right.bind (run row12112Orientation.signs 30 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563b263a152a2b1b1a5a152b132a2b1b372b132a194b563b263b372917271327283)) = box12112_17_gram521_run0 := by decide +kernel

private theorem box12112_17_gram521_run : box12112_17_gram519_right.bind (run row12112Orientation.signs 30 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563b263a152a2b1b1a5a152b132a2b1b372b132a194b563b263b372917271327283) = box12112_17_gram521_run0 :=
  box12112_17_gram521_run0_eq

def box12112_17_gram521 : Tree 12 := .close 30 0xa154a1b2a1525432a2b142b15461a2514251532154ba51bab1a5b563b263a152a2b1b1a5a152b132a2b1b372b132a194b563b263b372917271327283
private theorem box12112_17_gram521_checked : box12112_17_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram519_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram521_run (by decide +kernel)

def box12112_17_gram519 : Tree 12 := .split 24 0xb132b032a8b5b563b263b372b263b372b263b372b263b372b263b372b263b372a0525032b2635063b372936265326132 2 8 (-149506922515528) box12112_17_gram520 box12112_17_gram521
private theorem box12112_17_gram519_checked : box12112_17_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram518_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram519_run box12112_17_gram519_left_eq box12112_17_gram519_right_eq box12112_17_gram520_checked box12112_17_gram521_checked

private def box12112_17_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram518_right.bind (run row12112Orientation.signs 27 0xb132a8b5b873b563b372b362b263b372b362b032b263b372b263b37272857563b263b372a05250327683b2635063b062653261326032))).map Grid.toRows)
private def box12112_17_gram522_run0 : Option (Grid 12) := box12112_17_gram522_run0Rows.map Grid.ofRows
private theorem box12112_17_gram522_run0_eq : (box12112_17_gram518_right.bind (run row12112Orientation.signs 27 0xb132a8b5b873b563b372b362b263b372b362b032b263b372b263b37272857563b263b372a05250327683b2635063b062653261326032)) = box12112_17_gram522_run0 := by decide +kernel

private theorem box12112_17_gram522_run : box12112_17_gram518_right.bind (run row12112Orientation.signs 27 0xb132a8b5b873b563b372b362b263b372b362b032b263b372b263b37272857563b263b372a05250327683b2635063b062653261326032) = box12112_17_gram522_run0 :=
  box12112_17_gram522_run0_eq

private def box12112_17_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram522_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram522_left : Option (Grid 12) := box12112_17_gram522_leftRows.map Grid.ofRows
private theorem box12112_17_gram522_left_eq : splitChild? row12112Orientation.signs box12112_17_gram522_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram522_left := by decide +kernel

private def box12112_17_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram522_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram522_right : Option (Grid 12) := box12112_17_gram522_rightRows.map Grid.ofRows
private theorem box12112_17_gram522_right_eq : splitChild? row12112Orientation.signs box12112_17_gram522_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram522_right := by decide +kernel

private def box12112_17_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram522_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832))).map Grid.toRows)
private def box12112_17_gram523_run0 : Option (Grid 12) := box12112_17_gram523_run0Rows.map Grid.ofRows
private theorem box12112_17_gram523_run0_eq : (box12112_17_gram522_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832)) = box12112_17_gram523_run0 := by decide +kernel

private theorem box12112_17_gram523_run : box12112_17_gram522_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832) = box12112_17_gram523_run0 :=
  box12112_17_gram523_run0_eq

def box12112_17_gram523 : Tree 12 := .close 15 0x51bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832
private theorem box12112_17_gram523_checked : box12112_17_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram522_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram523_run (by decide +kernel)

private def box12112_17_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram522_right.bind (run row12112Orientation.signs 26 0x51a4a152a2b1546151bab1a5a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b37291727132a150a0b8728350828052))).map Grid.toRows)
private def box12112_17_gram524_run0 : Option (Grid 12) := box12112_17_gram524_run0Rows.map Grid.ofRows
private theorem box12112_17_gram524_run0_eq : (box12112_17_gram522_right.bind (run row12112Orientation.signs 26 0x51a4a152a2b1546151bab1a5a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b37291727132a150a0b8728350828052)) = box12112_17_gram524_run0 := by decide +kernel

private theorem box12112_17_gram524_run : box12112_17_gram522_right.bind (run row12112Orientation.signs 26 0x51a4a152a2b1546151bab1a5a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b37291727132a150a0b8728350828052) = box12112_17_gram524_run0 :=
  box12112_17_gram524_run0_eq

def box12112_17_gram524 : Tree 12 := .close 26 0x51a4a152a2b1546151bab1a5a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b37291727132a150a0b8728350828052
private theorem box12112_17_gram524_checked : box12112_17_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram522_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram524_run (by decide +kernel)

def box12112_17_gram522 : Tree 12 := .split 27 0xb132a8b5b873b563b372b362b263b372b362b032b263b372b263b37272857563b263b372a05250327683b2635063b062653261326032 2 8 (-149506922515528) box12112_17_gram523 box12112_17_gram524
private theorem box12112_17_gram522_checked : box12112_17_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram518_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram522_run box12112_17_gram522_left_eq box12112_17_gram522_right_eq box12112_17_gram523_checked box12112_17_gram524_checked

def box12112_17_gram518 : Tree 12 := .split 20 0x7285753292717285753271327285b063b372917275327285b263b37275327283b263513260322130 3 6 (52111280490072) box12112_17_gram519 box12112_17_gram522
private theorem box12112_17_gram518_checked : box12112_17_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram518_run box12112_17_gram518_left_eq box12112_17_gram518_right_eq box12112_17_gram519_checked box12112_17_gram522_checked

def box12112_17_gram510 : Tree 12 := .split 3 0xb173b3727283 2 3 (36519799600684) box12112_17_gram511 box12112_17_gram518
private theorem box12112_17_gram510_checked : box12112_17_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram510_run box12112_17_gram510_left_eq box12112_17_gram510_right_eq box12112_17_gram511_checked box12112_17_gram518_checked

private def box12112_17_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram509_right.bind (run row12112Orientation.signs 14 0x86b3a6b2a2b8a8b5b873b563b372b832b263b372b173b263b3727283))).map Grid.toRows)
private def box12112_17_gram525_run0 : Option (Grid 12) := box12112_17_gram525_run0Rows.map Grid.ofRows
private theorem box12112_17_gram525_run0_eq : (box12112_17_gram509_right.bind (run row12112Orientation.signs 14 0x86b3a6b2a2b8a8b5b873b563b372b832b263b372b173b263b3727283)) = box12112_17_gram525_run0 := by decide +kernel

private theorem box12112_17_gram525_run : box12112_17_gram509_right.bind (run row12112Orientation.signs 14 0x86b3a6b2a2b8a8b5b873b563b372b832b263b372b173b263b3727283) = box12112_17_gram525_run0 :=
  box12112_17_gram525_run0_eq

private def box12112_17_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram525_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram525_left : Option (Grid 12) := box12112_17_gram525_leftRows.map Grid.ofRows
private theorem box12112_17_gram525_left_eq : splitChild? row12112Orientation.signs box12112_17_gram525_run0 0 0 2 3 (36519799600684) false = box12112_17_gram525_left := by decide +kernel

private def box12112_17_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram525_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram525_right : Option (Grid 12) := box12112_17_gram525_rightRows.map Grid.ofRows
private theorem box12112_17_gram525_right_eq : splitChild? row12112Orientation.signs box12112_17_gram525_run0 0 0 2 3 (36519799600684) true = box12112_17_gram525_right := by decide +kernel

private def box12112_17_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram525_left.bind (run row12112Orientation.signs 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130))).map Grid.toRows)
private def box12112_17_gram526_run0 : Option (Grid 12) := box12112_17_gram526_run0Rows.map Grid.ofRows
private theorem box12112_17_gram526_run0_eq : (box12112_17_gram525_left.bind (run row12112Orientation.signs 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130)) = box12112_17_gram526_run0 := by decide +kernel

private theorem box12112_17_gram526_run : box12112_17_gram525_left.bind (run row12112Orientation.signs 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130) = box12112_17_gram526_run0 :=
  box12112_17_gram526_run0_eq

def box12112_17_gram526 : Tree 12 := .close 16 0x51baa1865186a8b5b863b5638163516363825382b37286326532b13261322130
private theorem box12112_17_gram526_checked : box12112_17_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram526_run (by decide +kernel)

private def box12112_17_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram525_right.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a1525132538672838632b1322130))).map Grid.toRows)
private def box12112_17_gram527_run0 : Option (Grid 12) := box12112_17_gram527_run0Rows.map Grid.ofRows
private theorem box12112_17_gram527_run0_eq : (box12112_17_gram525_right.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a1525132538672838632b1322130)) = box12112_17_gram527_run0 := by decide +kernel

private theorem box12112_17_gram527_run : box12112_17_gram525_right.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a1525132538672838632b1322130) = box12112_17_gram527_run0 :=
  box12112_17_gram527_run0_eq

def box12112_17_gram527 : Tree 12 := .close 11 0x51bab1a5b563b372a1525132538672838632b1322130
private theorem box12112_17_gram527_checked : box12112_17_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram527_run (by decide +kernel)

def box12112_17_gram525 : Tree 12 := .split 14 0x86b3a6b2a2b8a8b5b873b563b372b832b263b372b173b263b3727283 2 3 (36519799600684) box12112_17_gram526 box12112_17_gram527
private theorem box12112_17_gram525_checked : box12112_17_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram509_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram525_run box12112_17_gram525_left_eq box12112_17_gram525_right_eq box12112_17_gram526_checked box12112_17_gram527_checked

def box12112_17_gram509 : Tree 12 := .split 9 0x7285756372637683b2635163516265326132 2 8 (-137985745758452) box12112_17_gram510 box12112_17_gram525
private theorem box12112_17_gram509_checked : box12112_17_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram485_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram509_run box12112_17_gram509_left_eq box12112_17_gram509_right_eq box12112_17_gram510_checked box12112_17_gram525_checked

def box12112_17_gram485 : Tree 12 := .split 1 0x2130 3 6 (40188086196931) box12112_17_gram486 box12112_17_gram509
theorem box12112_17_gram485_checked : box12112_17_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram484_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram485_run box12112_17_gram485_left_eq box12112_17_gram485_right_eq box12112_17_gram486_checked box12112_17_gram509_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
