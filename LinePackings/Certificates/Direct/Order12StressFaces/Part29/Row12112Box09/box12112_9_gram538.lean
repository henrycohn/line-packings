module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_9_gram538_run : box12112_9_gram334_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram334_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram334_right

private def box12112_9_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram334_right 0 0 2 8 (-112039533656831) false).map Grid.toRows)
private def box12112_9_gram538_left : Option (Grid 12) := box12112_9_gram538_leftRows.map Grid.ofRows
private theorem box12112_9_gram538_left_eq : splitChild? row12112Orientation.signs box12112_9_gram334_right 0 0 2 8 (-112039533656831) false = box12112_9_gram538_left := by decide +kernel

private def box12112_9_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram334_right 0 0 2 8 (-112039533656831) true).map Grid.toRows)
private def box12112_9_gram538_right : Option (Grid 12) := box12112_9_gram538_rightRows.map Grid.ofRows
private theorem box12112_9_gram538_right_eq : splitChild? row12112Orientation.signs box12112_9_gram334_right 0 0 2 8 (-112039533656831) true = box12112_9_gram538_right := by decide +kernel

private theorem box12112_9_gram539_run : box12112_9_gram538_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram538_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram538_left

private def box12112_9_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram538_left 0 0 2 3 (77584860830264) false).map Grid.toRows)
private def box12112_9_gram539_left : Option (Grid 12) := box12112_9_gram539_leftRows.map Grid.ofRows
private theorem box12112_9_gram539_left_eq : splitChild? row12112Orientation.signs box12112_9_gram538_left 0 0 2 3 (77584860830264) false = box12112_9_gram539_left := by decide +kernel

private def box12112_9_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram538_left 0 0 2 3 (77584860830264) true).map Grid.toRows)
private def box12112_9_gram539_right : Option (Grid 12) := box12112_9_gram539_rightRows.map Grid.ofRows
private theorem box12112_9_gram539_right_eq : splitChild? row12112Orientation.signs box12112_9_gram538_left 0 0 2 3 (77584860830264) true = box12112_9_gram539_right := by decide +kernel

private theorem box12112_9_gram540_run : box12112_9_gram539_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram539_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram539_left

private def box12112_9_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram539_left 0 0 3 6 (157493143118943) false).map Grid.toRows)
private def box12112_9_gram540_left : Option (Grid 12) := box12112_9_gram540_leftRows.map Grid.ofRows
private theorem box12112_9_gram540_left_eq : splitChild? row12112Orientation.signs box12112_9_gram539_left 0 0 3 6 (157493143118943) false = box12112_9_gram540_left := by decide +kernel

private def box12112_9_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram539_left 0 0 3 6 (157493143118943) true).map Grid.toRows)
private def box12112_9_gram540_right : Option (Grid 12) := box12112_9_gram540_rightRows.map Grid.ofRows
private theorem box12112_9_gram540_right_eq : splitChild? row12112Orientation.signs box12112_9_gram539_left 0 0 3 6 (157493143118943) true = box12112_9_gram540_right := by decide +kernel

private def box12112_9_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram540_left.bind (run row12112Orientation.signs 25 0x32b6b263b38732b6b873b362b38732b6b873b263b362b387b873b173b263b362b387b873b263b387b873b3628673b2636130))).map Grid.toRows)
private def box12112_9_gram541_run0 : Option (Grid 12) := box12112_9_gram541_run0Rows.map Grid.ofRows
private theorem box12112_9_gram541_run0_eq : (box12112_9_gram540_left.bind (run row12112Orientation.signs 25 0x32b6b263b38732b6b873b362b38732b6b873b263b362b387b873b173b263b362b387b873b263b387b873b3628673b2636130)) = box12112_9_gram541_run0 := by decide +kernel

private theorem box12112_9_gram541_run : box12112_9_gram540_left.bind (run row12112Orientation.signs 25 0x32b6b263b38732b6b873b362b38732b6b873b263b362b387b873b173b263b362b387b873b263b387b873b3628673b2636130) = box12112_9_gram541_run0 :=
  box12112_9_gram541_run0_eq

private def box12112_9_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram541_run0 0 0 2 8 (-156389153734356) false).map Grid.toRows)
private def box12112_9_gram541_left : Option (Grid 12) := box12112_9_gram541_leftRows.map Grid.ofRows
private theorem box12112_9_gram541_left_eq : splitChild? row12112Orientation.signs box12112_9_gram541_run0 0 0 2 8 (-156389153734356) false = box12112_9_gram541_left := by decide +kernel

private def box12112_9_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram541_run0 0 0 2 8 (-156389153734356) true).map Grid.toRows)
private def box12112_9_gram541_right : Option (Grid 12) := box12112_9_gram541_rightRows.map Grid.ofRows
private theorem box12112_9_gram541_right_eq : splitChild? row12112Orientation.signs box12112_9_gram541_run0 0 0 2 8 (-156389153734356) true = box12112_9_gram541_right := by decide +kernel

private def box12112_9_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram541_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_9_gram542_run0 : Option (Grid 12) := box12112_9_gram542_run0Rows.map Grid.ofRows
private theorem box12112_9_gram542_run0_eq : (box12112_9_gram541_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362)) = box12112_9_gram542_run0 := by decide +kernel

private def box12112_9_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram542_run0.bind (run row12112Orientation.signs 27 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_9_gram542_run32 : Option (Grid 12) := box12112_9_gram542_run32Rows.map Grid.ofRows
private theorem box12112_9_gram542_run32_eq : (box12112_9_gram542_run0.bind (run row12112Orientation.signs 27 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6)) = box12112_9_gram542_run32 := by decide +kernel

private theorem box12112_9_gram542_run : box12112_9_gram541_left.bind (run row12112Orientation.signs 59 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362) = box12112_9_gram542_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362 box12112_9_gram542_run0_eq (box12112_9_gram542_run32_eq)

private def box12112_9_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram542_run32 0 0 3 6 (133422183341826) false).map Grid.toRows)
private def box12112_9_gram542_left : Option (Grid 12) := box12112_9_gram542_leftRows.map Grid.ofRows
private theorem box12112_9_gram542_left_eq : splitChild? row12112Orientation.signs box12112_9_gram542_run32 0 0 3 6 (133422183341826) false = box12112_9_gram542_left := by decide +kernel

private def box12112_9_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram542_run32 0 0 3 6 (133422183341826) true).map Grid.toRows)
private def box12112_9_gram542_right : Option (Grid 12) := box12112_9_gram542_rightRows.map Grid.ofRows
private theorem box12112_9_gram542_right_eq : splitChild? row12112Orientation.signs box12112_9_gram542_run32 0 0 3 6 (133422183341826) true = box12112_9_gram542_right := by decide +kernel

private def box12112_9_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram542_left.bind (run row12112Orientation.signs 15 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_9_gram543_run0 : Option (Grid 12) := box12112_9_gram543_run0Rows.map Grid.ofRows
private theorem box12112_9_gram543_run0_eq : (box12112_9_gram542_left.bind (run row12112Orientation.signs 15 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_9_gram543_run0 := by decide +kernel

private theorem box12112_9_gram543_run : box12112_9_gram542_left.bind (run row12112Orientation.signs 15 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_9_gram543_run0 :=
  box12112_9_gram543_run0_eq

def box12112_9_gram543 : Tree 12 := .close 15 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362
private theorem box12112_9_gram543_checked : box12112_9_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram543_run (by decide +kernel)

private def box12112_9_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram542_right.bind (run row12112Orientation.signs 5 0x8231213032b681322130))).map Grid.toRows)
private def box12112_9_gram544_run0 : Option (Grid 12) := box12112_9_gram544_run0Rows.map Grid.ofRows
private theorem box12112_9_gram544_run0_eq : (box12112_9_gram542_right.bind (run row12112Orientation.signs 5 0x8231213032b681322130)) = box12112_9_gram544_run0 := by decide +kernel

private theorem box12112_9_gram544_run : box12112_9_gram542_right.bind (run row12112Orientation.signs 5 0x8231213032b681322130) = box12112_9_gram544_run0 :=
  box12112_9_gram544_run0_eq

def box12112_9_gram544 : Tree 12 := .close 5 0x8231213032b681322130
private theorem box12112_9_gram544_checked : box12112_9_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram542_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram544_run (by decide +kernel)

def box12112_9_gram542 : Tree 12 := .split 59 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362 3 6 (133422183341826) box12112_9_gram543 box12112_9_gram544
private theorem box12112_9_gram542_checked : box12112_9_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram542_run box12112_9_gram542_left_eq box12112_9_gram542_right_eq box12112_9_gram543_checked box12112_9_gram544_checked

private def box12112_9_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram541_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b2636582b362))).map Grid.toRows)
private def box12112_9_gram545_run0 : Option (Grid 12) := box12112_9_gram545_run0Rows.map Grid.ofRows
private theorem box12112_9_gram545_run0_eq : (box12112_9_gram541_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b2636582b362)) = box12112_9_gram545_run0 := by decide +kernel

private def box12112_9_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram545_run0.bind (run row12112Orientation.signs 20 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387))).map Grid.toRows)
private def box12112_9_gram545_run32 : Option (Grid 12) := box12112_9_gram545_run32Rows.map Grid.ofRows
private theorem box12112_9_gram545_run32_eq : (box12112_9_gram545_run0.bind (run row12112Orientation.signs 20 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387)) = box12112_9_gram545_run32 := by decide +kernel

private theorem box12112_9_gram545_run : box12112_9_gram541_right.bind (run row12112Orientation.signs 52 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b2636582b362) = box12112_9_gram545_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b2636582b362 box12112_9_gram545_run0_eq (box12112_9_gram545_run32_eq)

private def box12112_9_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram545_run32 0 0 3 6 (133422183341826) false).map Grid.toRows)
private def box12112_9_gram545_left : Option (Grid 12) := box12112_9_gram545_leftRows.map Grid.ofRows
private theorem box12112_9_gram545_left_eq : splitChild? row12112Orientation.signs box12112_9_gram545_run32 0 0 3 6 (133422183341826) false = box12112_9_gram545_left := by decide +kernel

private def box12112_9_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram545_run32 0 0 3 6 (133422183341826) true).map Grid.toRows)
private def box12112_9_gram545_right : Option (Grid 12) := box12112_9_gram545_rightRows.map Grid.ofRows
private theorem box12112_9_gram545_right_eq : splitChild? row12112Orientation.signs box12112_9_gram545_run32 0 0 3 6 (133422183341826) true = box12112_9_gram545_right := by decide +kernel

private def box12112_9_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram545_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b5728572b3b583b873b5637563b2638163b372b3626532613232b6728576b372b37563b26372638653b362653221305120b38732b67683b873b2635063b36265326032))).map Grid.toRows)
private def box12112_9_gram546_run0 : Option (Grid 12) := box12112_9_gram546_run0Rows.map Grid.ofRows
private theorem box12112_9_gram546_run0_eq : (box12112_9_gram545_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b5728572b3b583b873b5637563b2638163b372b3626532613232b6728576b372b37563b26372638653b362653221305120b38732b67683b873b2635063b36265326032)) = box12112_9_gram546_run0 := by decide +kernel

private def box12112_9_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram546_run0.bind (run row12112Orientation.signs 26 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b57285))).map Grid.toRows)
private def box12112_9_gram546_run32 : Option (Grid 12) := box12112_9_gram546_run32Rows.map Grid.ofRows
private theorem box12112_9_gram546_run32_eq : (box12112_9_gram546_run0.bind (run row12112Orientation.signs 26 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b57285)) = box12112_9_gram546_run32 := by decide +kernel

private theorem box12112_9_gram546_run : box12112_9_gram545_left.bind (run row12112Orientation.signs 58 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b5728572b3b583b873b5637563b2638163b372b3626532613232b6728576b372b37563b26372638653b362653221305120b38732b67683b873b2635063b36265326032) = box12112_9_gram546_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b5728572b3b583b873b5637563b2638163b372b3626532613232b6728576b372b37563b26372638653b362653221305120b38732b67683b873b2635063b36265326032 box12112_9_gram546_run0_eq (box12112_9_gram546_run32_eq)

def box12112_9_gram546 : Tree 12 := .close 58 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b65186a8b5728572b3b583b873b5637563b2638163b372b3626532613232b6728576b372b37563b26372638653b362653221305120b38732b67683b873b2635063b36265326032
private theorem box12112_9_gram546_checked : box12112_9_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram546_run (by decide +kernel)

private def box12112_9_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram545_right.bind (run row12112Orientation.signs 27 0x21b5b1a5b165a194b583b183b873b563b263b3629162816265326132513221305120b38732b6b2869286b87350638653b36265326032))).map Grid.toRows)
private def box12112_9_gram547_run0 : Option (Grid 12) := box12112_9_gram547_run0Rows.map Grid.ofRows
private theorem box12112_9_gram547_run0_eq : (box12112_9_gram545_right.bind (run row12112Orientation.signs 27 0x21b5b1a5b165a194b583b183b873b563b263b3629162816265326132513221305120b38732b6b2869286b87350638653b36265326032)) = box12112_9_gram547_run0 := by decide +kernel

private theorem box12112_9_gram547_run : box12112_9_gram545_right.bind (run row12112Orientation.signs 27 0x21b5b1a5b165a194b583b183b873b563b263b3629162816265326132513221305120b38732b6b2869286b87350638653b36265326032) = box12112_9_gram547_run0 :=
  box12112_9_gram547_run0_eq

def box12112_9_gram547 : Tree 12 := .close 27 0x21b5b1a5b165a194b583b183b873b563b263b3629162816265326132513221305120b38732b6b2869286b87350638653b36265326032
private theorem box12112_9_gram547_checked : box12112_9_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram547_run (by decide +kernel)

def box12112_9_gram545 : Tree 12 := .split 52 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b2636582b362 3 6 (133422183341826) box12112_9_gram546 box12112_9_gram547
private theorem box12112_9_gram545_checked : box12112_9_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram545_run box12112_9_gram545_left_eq box12112_9_gram545_right_eq box12112_9_gram546_checked box12112_9_gram547_checked

def box12112_9_gram541 : Tree 12 := .split 25 0x32b6b263b38732b6b873b362b38732b6b873b263b362b387b873b173b263b362b387b873b263b387b873b3628673b2636130 2 8 (-156389153734356) box12112_9_gram542 box12112_9_gram545
private theorem box12112_9_gram541_checked : box12112_9_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram541_run box12112_9_gram541_left_eq box12112_9_gram541_right_eq box12112_9_gram542_checked box12112_9_gram545_checked

private def box12112_9_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram540_right.bind (run row12112Orientation.signs 3 0x806386526583))).map Grid.toRows)
private def box12112_9_gram548_run0 : Option (Grid 12) := box12112_9_gram548_run0Rows.map Grid.ofRows
private theorem box12112_9_gram548_run0_eq : (box12112_9_gram540_right.bind (run row12112Orientation.signs 3 0x806386526583)) = box12112_9_gram548_run0 := by decide +kernel

private theorem box12112_9_gram548_run : box12112_9_gram540_right.bind (run row12112Orientation.signs 3 0x806386526583) = box12112_9_gram548_run0 :=
  box12112_9_gram548_run0_eq

def box12112_9_gram548 : Tree 12 := .close 3 0x806386526583
private theorem box12112_9_gram548_checked : box12112_9_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram548_run (by decide +kernel)

def box12112_9_gram540 : Tree 12 := .split 0 0x0 3 6 (157493143118943) box12112_9_gram541 box12112_9_gram548
private theorem box12112_9_gram540_checked : box12112_9_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram540_run box12112_9_gram540_left_eq box12112_9_gram540_right_eq box12112_9_gram541_checked box12112_9_gram548_checked

private def box12112_9_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram539_right.bind (run row12112Orientation.signs 25 0x3210b06260322130321065828231213032107283867376212130321081326132823121303210728321306120321072302130))).map Grid.toRows)
private def box12112_9_gram549_run0 : Option (Grid 12) := box12112_9_gram549_run0Rows.map Grid.ofRows
private theorem box12112_9_gram549_run0_eq : (box12112_9_gram539_right.bind (run row12112Orientation.signs 25 0x3210b06260322130321065828231213032107283867376212130321081326132823121303210728321306120321072302130)) = box12112_9_gram549_run0 := by decide +kernel

private theorem box12112_9_gram549_run : box12112_9_gram539_right.bind (run row12112Orientation.signs 25 0x3210b06260322130321065828231213032107283867376212130321081326132823121303210728321306120321072302130) = box12112_9_gram549_run0 :=
  box12112_9_gram549_run0_eq

private def box12112_9_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram549_run0 0 0 3 6 (157493143118943) false).map Grid.toRows)
private def box12112_9_gram549_left : Option (Grid 12) := box12112_9_gram549_leftRows.map Grid.ofRows
private theorem box12112_9_gram549_left_eq : splitChild? row12112Orientation.signs box12112_9_gram549_run0 0 0 3 6 (157493143118943) false = box12112_9_gram549_left := by decide +kernel

private def box12112_9_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram549_run0 0 0 3 6 (157493143118943) true).map Grid.toRows)
private def box12112_9_gram549_right : Option (Grid 12) := box12112_9_gram549_rightRows.map Grid.ofRows
private theorem box12112_9_gram549_right_eq : splitChild? row12112Orientation.signs box12112_9_gram549_run0 0 0 3 6 (157493143118943) true = box12112_9_gram549_right := by decide +kernel

private def box12112_9_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram549_left.bind (run row12112Orientation.signs 13 0xb263b387b873b3625132927151868673b173b263516265326132))).map Grid.toRows)
private def box12112_9_gram550_run0 : Option (Grid 12) := box12112_9_gram550_run0Rows.map Grid.ofRows
private theorem box12112_9_gram550_run0_eq : (box12112_9_gram549_left.bind (run row12112Orientation.signs 13 0xb263b387b873b3625132927151868673b173b263516265326132)) = box12112_9_gram550_run0 := by decide +kernel

private theorem box12112_9_gram550_run : box12112_9_gram549_left.bind (run row12112Orientation.signs 13 0xb263b387b873b3625132927151868673b173b263516265326132) = box12112_9_gram550_run0 :=
  box12112_9_gram550_run0_eq

private def box12112_9_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram550_run0 0 0 3 6 (133422183341826) false).map Grid.toRows)
private def box12112_9_gram550_left : Option (Grid 12) := box12112_9_gram550_leftRows.map Grid.ofRows
private theorem box12112_9_gram550_left_eq : splitChild? row12112Orientation.signs box12112_9_gram550_run0 0 0 3 6 (133422183341826) false = box12112_9_gram550_left := by decide +kernel

private def box12112_9_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram550_run0 0 0 3 6 (133422183341826) true).map Grid.toRows)
private def box12112_9_gram550_right : Option (Grid 12) := box12112_9_gram550_rightRows.map Grid.ofRows
private theorem box12112_9_gram550_right_eq : splitChild? row12112Orientation.signs box12112_9_gram550_run0 0 0 3 6 (133422183341826) true = box12112_9_gram550_right := by decide +kernel

private def box12112_9_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram550_left.bind (run row12112Orientation.signs 13 0x7521b387b873b2637263b387a1947683b873b362916261326032))).map Grid.toRows)
private def box12112_9_gram551_run0 : Option (Grid 12) := box12112_9_gram551_run0Rows.map Grid.ofRows
private theorem box12112_9_gram551_run0_eq : (box12112_9_gram550_left.bind (run row12112Orientation.signs 13 0x7521b387b873b2637263b387a1947683b873b362916261326032)) = box12112_9_gram551_run0 := by decide +kernel

private theorem box12112_9_gram551_run : box12112_9_gram550_left.bind (run row12112Orientation.signs 13 0x7521b387b873b2637263b387a1947683b873b362916261326032) = box12112_9_gram551_run0 :=
  box12112_9_gram551_run0_eq

private def box12112_9_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram551_run0 0 0 2 8 (-132620312242519) false).map Grid.toRows)
private def box12112_9_gram551_left : Option (Grid 12) := box12112_9_gram551_leftRows.map Grid.ofRows
private theorem box12112_9_gram551_left_eq : splitChild? row12112Orientation.signs box12112_9_gram551_run0 0 0 2 8 (-132620312242519) false = box12112_9_gram551_left := by decide +kernel

private def box12112_9_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram551_run0 0 0 2 8 (-132620312242519) true).map Grid.toRows)
private def box12112_9_gram551_right : Option (Grid 12) := box12112_9_gram551_rightRows.map Grid.ofRows
private theorem box12112_9_gram551_right_eq : splitChild? row12112Orientation.signs box12112_9_gram551_run0 0 0 2 8 (-132620312242519) true = box12112_9_gram551_right := by decide +kernel

private def box12112_9_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram551_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram552_run0 : Option (Grid 12) := box12112_9_gram552_run0Rows.map Grid.ofRows
private theorem box12112_9_gram552_run0_eq : (box12112_9_gram551_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram552_run0 := by decide +kernel

private theorem box12112_9_gram552_run : box12112_9_gram551_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram552_run0 :=
  box12112_9_gram552_run0_eq

def box12112_9_gram552 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram552_checked : box12112_9_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram551_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram552_run (by decide +kernel)

private def box12112_9_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram551_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b3627285b263b362))).map Grid.toRows)
private def box12112_9_gram553_run0 : Option (Grid 12) := box12112_9_gram553_run0Rows.map Grid.ofRows
private theorem box12112_9_gram553_run0_eq : (box12112_9_gram551_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b3627285b263b362)) = box12112_9_gram553_run0 := by decide +kernel

private def box12112_9_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram553_run0.bind (run row12112Orientation.signs 26 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372))).map Grid.toRows)
private def box12112_9_gram553_run32 : Option (Grid 12) := box12112_9_gram553_run32Rows.map Grid.ofRows
private theorem box12112_9_gram553_run32_eq : (box12112_9_gram553_run0.bind (run row12112Orientation.signs 26 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372)) = box12112_9_gram553_run32 := by decide +kernel

private theorem box12112_9_gram553_run : box12112_9_gram551_right.bind (run row12112Orientation.signs 58 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b3627285b263b362) = box12112_9_gram553_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b3627285b263b362 box12112_9_gram553_run0_eq (box12112_9_gram553_run32_eq)

private def box12112_9_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram553_run32 0 0 3 6 (121386703453268) false).map Grid.toRows)
private def box12112_9_gram553_left : Option (Grid 12) := box12112_9_gram553_leftRows.map Grid.ofRows
private theorem box12112_9_gram553_left_eq : splitChild? row12112Orientation.signs box12112_9_gram553_run32 0 0 3 6 (121386703453268) false = box12112_9_gram553_left := by decide +kernel

private def box12112_9_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram553_run32 0 0 3 6 (121386703453268) true).map Grid.toRows)
private def box12112_9_gram553_right : Option (Grid 12) := box12112_9_gram553_rightRows.map Grid.ofRows
private theorem box12112_9_gram553_right_eq : splitChild? row12112Orientation.signs box12112_9_gram553_run32 0 0 3 6 (121386703453268) true = box12112_9_gram553_right := by decide +kernel

private def box12112_9_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram553_left.bind (run row12112Orientation.signs 32 0xb14242b14251b421b480421051ba42a5b1a4b583b873b563b2638453b372b172b362a1524391b480a2b8a8b572b3b873b563b263b063b372b36293629162653261326032403184b0))).map Grid.toRows)
private def box12112_9_gram554_run0 : Option (Grid 12) := box12112_9_gram554_run0Rows.map Grid.ofRows
private theorem box12112_9_gram554_run0_eq : (box12112_9_gram553_left.bind (run row12112Orientation.signs 32 0xb14242b14251b421b480421051ba42a5b1a4b583b873b563b2638453b372b172b362a1524391b480a2b8a8b572b3b873b563b263b063b372b36293629162653261326032403184b0)) = box12112_9_gram554_run0 := by decide +kernel

private def box12112_9_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram554_run0.bind (run row12112Orientation.signs 4 0xb14242b14251b421))).map Grid.toRows)
private def box12112_9_gram554_run32 : Option (Grid 12) := box12112_9_gram554_run32Rows.map Grid.ofRows
private theorem box12112_9_gram554_run32_eq : (box12112_9_gram554_run0.bind (run row12112Orientation.signs 4 0xb14242b14251b421)) = box12112_9_gram554_run32 := by decide +kernel

private theorem box12112_9_gram554_run : box12112_9_gram553_left.bind (run row12112Orientation.signs 36 0xb14242b14251b421b480421051ba42a5b1a4b583b873b563b2638453b372b172b362a1524391b480a2b8a8b572b3b873b563b263b063b372b36293629162653261326032403184b0) = box12112_9_gram554_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb14242b14251b421b480421051ba42a5b1a4b583b873b563b2638453b372b172b362a1524391b480a2b8a8b572b3b873b563b263b063b372b36293629162653261326032403184b0 box12112_9_gram554_run0_eq (box12112_9_gram554_run32_eq)

def box12112_9_gram554 : Tree 12 := .close 36 0xb14242b14251b421b480421051ba42a5b1a4b583b873b563b2638453b372b172b362a1524391b480a2b8a8b572b3b873b563b263b063b372b36293629162653261326032403184b0
private theorem box12112_9_gram554_checked : box12112_9_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram553_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram554_run (by decide +kernel)

private def box12112_9_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram553_right.bind (run row12112Orientation.signs 12 0xb1a4b172a152b480a2b8a8b572b3b583b873b073b563b362))).map Grid.toRows)
private def box12112_9_gram555_run0 : Option (Grid 12) := box12112_9_gram555_run0Rows.map Grid.ofRows
private theorem box12112_9_gram555_run0_eq : (box12112_9_gram553_right.bind (run row12112Orientation.signs 12 0xb1a4b172a152b480a2b8a8b572b3b583b873b073b563b362)) = box12112_9_gram555_run0 := by decide +kernel

private theorem box12112_9_gram555_run : box12112_9_gram553_right.bind (run row12112Orientation.signs 12 0xb1a4b172a152b480a2b8a8b572b3b583b873b073b563b362) = box12112_9_gram555_run0 :=
  box12112_9_gram555_run0_eq

def box12112_9_gram555 : Tree 12 := .close 12 0xb1a4b172a152b480a2b8a8b572b3b583b873b073b563b362
private theorem box12112_9_gram555_checked : box12112_9_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram553_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram555_run (by decide +kernel)

def box12112_9_gram553 : Tree 12 := .split 58 0x72b3b873b263b063b372b3624391403193b672b3b263b372b962b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b3627285b263b362 3 6 (121386703453268) box12112_9_gram554 box12112_9_gram555
private theorem box12112_9_gram553_checked : box12112_9_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram551_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram553_run box12112_9_gram553_left_eq box12112_9_gram553_right_eq box12112_9_gram554_checked box12112_9_gram555_checked

def box12112_9_gram551 : Tree 12 := .split 13 0x7521b387b873b2637263b387a1947683b873b362916261326032 2 8 (-132620312242519) box12112_9_gram552 box12112_9_gram553
private theorem box12112_9_gram551_checked : box12112_9_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram551_run box12112_9_gram551_left_eq box12112_9_gram551_right_eq box12112_9_gram552_checked box12112_9_gram553_checked

private def box12112_9_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram550_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253b362439140317621a7b8b38793b653867285b8738673b5637563b2637263b362439176216521b980b3877683b873b263b063b36293629162b062906261326032))).map Grid.toRows)
private def box12112_9_gram556_run0 : Option (Grid 12) := box12112_9_gram556_run0Rows.map Grid.ofRows
private theorem box12112_9_gram556_run0_eq : (box12112_9_gram550_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253b362439140317621a7b8b38793b653867285b8738673b5637563b2637263b362439176216521b980b3877683b873b263b063b36293629162b062906261326032)) = box12112_9_gram556_run0 := by decide +kernel

private def box12112_9_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram556_run0.bind (run row12112Orientation.signs 29 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253))).map Grid.toRows)
private def box12112_9_gram556_run32 : Option (Grid 12) := box12112_9_gram556_run32Rows.map Grid.ofRows
private theorem box12112_9_gram556_run32_eq : (box12112_9_gram556_run0.bind (run row12112Orientation.signs 29 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253)) = box12112_9_gram556_run32 := by decide +kernel

private theorem box12112_9_gram556_run : box12112_9_gram550_right.bind (run row12112Orientation.signs 61 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253b362439140317621a7b8b38793b653867285b8738673b5637563b2637263b362439176216521b980b3877683b873b263b063b36293629162b062906261326032) = box12112_9_gram556_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253b362439140317621a7b8b38793b653867285b8738673b5637563b2637263b362439176216521b980b3877683b873b263b063b36293629162b062906261326032 box12112_9_gram556_run0_eq (box12112_9_gram556_run32_eq)

def box12112_9_gram556 : Tree 12 := .close 61 0xb1a4a194a953b453b172a152b1325132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b572855493b58395837583b8738673b2634253b362439140317621a7b8b38793b653867285b8738673b5637563b2637263b362439176216521b980b3877683b873b263b063b36293629162b062906261326032
private theorem box12112_9_gram556_checked : box12112_9_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram550_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram556_run (by decide +kernel)

def box12112_9_gram550 : Tree 12 := .split 13 0xb263b387b873b3625132927151868673b173b263516265326132 3 6 (133422183341826) box12112_9_gram551 box12112_9_gram556
private theorem box12112_9_gram550_checked : box12112_9_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram549_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram550_run box12112_9_gram550_left_eq box12112_9_gram550_right_eq box12112_9_gram551_checked box12112_9_gram556_checked

private def box12112_9_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram549_right.bind (run row12112Orientation.signs 9 0x608286528265658360838673653276216130))).map Grid.toRows)
private def box12112_9_gram557_run0 : Option (Grid 12) := box12112_9_gram557_run0Rows.map Grid.ofRows
private theorem box12112_9_gram557_run0_eq : (box12112_9_gram549_right.bind (run row12112Orientation.signs 9 0x608286528265658360838673653276216130)) = box12112_9_gram557_run0 := by decide +kernel

private theorem box12112_9_gram557_run : box12112_9_gram549_right.bind (run row12112Orientation.signs 9 0x608286528265658360838673653276216130) = box12112_9_gram557_run0 :=
  box12112_9_gram557_run0_eq

def box12112_9_gram557 : Tree 12 := .close 9 0x608286528265658360838673653276216130
private theorem box12112_9_gram557_checked : box12112_9_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram557_run (by decide +kernel)

def box12112_9_gram549 : Tree 12 := .split 25 0x3210b06260322130321065828231213032107283867376212130321081326132823121303210728321306120321072302130 3 6 (157493143118943) box12112_9_gram550 box12112_9_gram557
private theorem box12112_9_gram549_checked : box12112_9_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram539_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram549_run box12112_9_gram549_left_eq box12112_9_gram549_right_eq box12112_9_gram550_checked box12112_9_gram557_checked

def box12112_9_gram539 : Tree 12 := .split 0 0x0 2 3 (77584860830264) box12112_9_gram540 box12112_9_gram549
private theorem box12112_9_gram539_checked : box12112_9_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram538_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram539_run box12112_9_gram539_left_eq box12112_9_gram539_right_eq box12112_9_gram540_checked box12112_9_gram549_checked

private theorem box12112_9_gram558_run : box12112_9_gram538_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram538_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram538_right

private def box12112_9_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram538_right 0 0 2 3 (84436012466180) false).map Grid.toRows)
private def box12112_9_gram558_left : Option (Grid 12) := box12112_9_gram558_leftRows.map Grid.ofRows
private theorem box12112_9_gram558_left_eq : splitChild? row12112Orientation.signs box12112_9_gram538_right 0 0 2 3 (84436012466180) false = box12112_9_gram558_left := by decide +kernel

private def box12112_9_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram538_right 0 0 2 3 (84436012466180) true).map Grid.toRows)
private def box12112_9_gram558_right : Option (Grid 12) := box12112_9_gram558_rightRows.map Grid.ofRows
private theorem box12112_9_gram558_right_eq : splitChild? row12112Orientation.signs box12112_9_gram538_right 0 0 2 3 (84436012466180) true = box12112_9_gram558_right := by decide +kernel

private theorem box12112_9_gram559_run : box12112_9_gram558_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram558_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram558_left

private def box12112_9_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram558_left 0 0 3 6 (157493143118943) false).map Grid.toRows)
private def box12112_9_gram559_left : Option (Grid 12) := box12112_9_gram559_leftRows.map Grid.ofRows
private theorem box12112_9_gram559_left_eq : splitChild? row12112Orientation.signs box12112_9_gram558_left 0 0 3 6 (157493143118943) false = box12112_9_gram559_left := by decide +kernel

private def box12112_9_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram558_left 0 0 3 6 (157493143118943) true).map Grid.toRows)
private def box12112_9_gram559_right : Option (Grid 12) := box12112_9_gram559_rightRows.map Grid.ofRows
private theorem box12112_9_gram559_right_eq : splitChild? row12112Orientation.signs box12112_9_gram558_left 0 0 3 6 (157493143118943) true = box12112_9_gram559_right := by decide +kernel

private def box12112_9_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram559_left.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b3626032b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_9_gram560_run0 : Option (Grid 12) := box12112_9_gram560_run0Rows.map Grid.ofRows
private theorem box12112_9_gram560_run0_eq : (box12112_9_gram559_left.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b3626032b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130)) = box12112_9_gram560_run0 := by decide +kernel

private theorem box12112_9_gram560_run : box12112_9_gram559_left.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b3626032b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130) = box12112_9_gram560_run0 :=
  box12112_9_gram560_run0_eq

private def box12112_9_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram560_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram560_left : Option (Grid 12) := box12112_9_gram560_leftRows.map Grid.ofRows
private theorem box12112_9_gram560_left_eq : splitChild? row12112Orientation.signs box12112_9_gram560_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram560_left := by decide +kernel

private def box12112_9_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram560_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram560_right : Option (Grid 12) := box12112_9_gram560_rightRows.map Grid.ofRows
private theorem box12112_9_gram560_right_eq : splitChild? row12112Orientation.signs box12112_9_gram560_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram560_right := by decide +kernel

private def box12112_9_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram560_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_9_gram561_run0 : Option (Grid 12) := box12112_9_gram561_run0Rows.map Grid.ofRows
private theorem box12112_9_gram561_run0_eq : (box12112_9_gram560_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_9_gram561_run0 := by decide +kernel

private theorem box12112_9_gram561_run : box12112_9_gram560_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_9_gram561_run0 :=
  box12112_9_gram561_run0_eq

private def box12112_9_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram561_run0 0 0 2 3 (56476171836253) false).map Grid.toRows)
private def box12112_9_gram561_left : Option (Grid 12) := box12112_9_gram561_leftRows.map Grid.ofRows
private theorem box12112_9_gram561_left_eq : splitChild? row12112Orientation.signs box12112_9_gram561_run0 0 0 2 3 (56476171836253) false = box12112_9_gram561_left := by decide +kernel

private def box12112_9_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram561_run0 0 0 2 3 (56476171836253) true).map Grid.toRows)
private def box12112_9_gram561_right : Option (Grid 12) := box12112_9_gram561_rightRows.map Grid.ofRows
private theorem box12112_9_gram561_right_eq : splitChild? row12112Orientation.signs box12112_9_gram561_run0 0 0 2 3 (56476171836253) true = box12112_9_gram561_right := by decide +kernel

private def box12112_9_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram561_left.bind (run row12112Orientation.signs 2 0x32b6b283))).map Grid.toRows)
private def box12112_9_gram562_run0 : Option (Grid 12) := box12112_9_gram562_run0Rows.map Grid.ofRows
private theorem box12112_9_gram562_run0_eq : (box12112_9_gram561_left.bind (run row12112Orientation.signs 2 0x32b6b283)) = box12112_9_gram562_run0 := by decide +kernel

private theorem box12112_9_gram562_run : box12112_9_gram561_left.bind (run row12112Orientation.signs 2 0x32b6b283) = box12112_9_gram562_run0 :=
  box12112_9_gram562_run0_eq

def box12112_9_gram562 : Tree 12 := .close 2 0x32b6b283
private theorem box12112_9_gram562_checked : box12112_9_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram562_run (by decide +kernel)

private def box12112_9_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram561_right.bind (run row12112Orientation.signs 19 0x7120728371832183813282317280813072857083756370638162806286526532613260322130))).map Grid.toRows)
private def box12112_9_gram563_run0 : Option (Grid 12) := box12112_9_gram563_run0Rows.map Grid.ofRows
private theorem box12112_9_gram563_run0_eq : (box12112_9_gram561_right.bind (run row12112Orientation.signs 19 0x7120728371832183813282317280813072857083756370638162806286526532613260322130)) = box12112_9_gram563_run0 := by decide +kernel

private theorem box12112_9_gram563_run : box12112_9_gram561_right.bind (run row12112Orientation.signs 19 0x7120728371832183813282317280813072857083756370638162806286526532613260322130) = box12112_9_gram563_run0 :=
  box12112_9_gram563_run0_eq

def box12112_9_gram563 : Tree 12 := .close 19 0x7120728371832183813282317280813072857083756370638162806286526532613260322130
private theorem box12112_9_gram563_checked : box12112_9_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram563_run (by decide +kernel)

def box12112_9_gram561 : Tree 12 := .split 1 0x6582 2 3 (56476171836253) box12112_9_gram562 box12112_9_gram563
private theorem box12112_9_gram561_checked : box12112_9_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram561_run box12112_9_gram561_left_eq box12112_9_gram561_right_eq box12112_9_gram562_checked box12112_9_gram563_checked

private def box12112_9_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram560_right.bind (run row12112Orientation.signs 3 0xb863b8328620))).map Grid.toRows)
private def box12112_9_gram564_run0 : Option (Grid 12) := box12112_9_gram564_run0Rows.map Grid.ofRows
private theorem box12112_9_gram564_run0_eq : (box12112_9_gram560_right.bind (run row12112Orientation.signs 3 0xb863b8328620)) = box12112_9_gram564_run0 := by decide +kernel

private theorem box12112_9_gram564_run : box12112_9_gram560_right.bind (run row12112Orientation.signs 3 0xb863b8328620) = box12112_9_gram564_run0 :=
  box12112_9_gram564_run0_eq

def box12112_9_gram564 : Tree 12 := .close 3 0xb863b8328620
private theorem box12112_9_gram564_checked : box12112_9_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram560_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram564_run (by decide +kernel)

def box12112_9_gram560 : Tree 12 := .split 31 0xb38732b6b873b263b3626032b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 2 8 (-65241769148658) box12112_9_gram561 box12112_9_gram564
private theorem box12112_9_gram560_checked : box12112_9_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram559_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram560_run box12112_9_gram560_left_eq box12112_9_gram560_right_eq box12112_9_gram561_checked box12112_9_gram564_checked

private def box12112_9_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram559_right.bind (run row12112Orientation.signs 8 0x32b6b263b38732b6b386b8738673b362))).map Grid.toRows)
private def box12112_9_gram565_run0 : Option (Grid 12) := box12112_9_gram565_run0Rows.map Grid.ofRows
private theorem box12112_9_gram565_run0_eq : (box12112_9_gram559_right.bind (run row12112Orientation.signs 8 0x32b6b263b38732b6b386b8738673b362)) = box12112_9_gram565_run0 := by decide +kernel

private theorem box12112_9_gram565_run : box12112_9_gram559_right.bind (run row12112Orientation.signs 8 0x32b6b263b38732b6b386b8738673b362) = box12112_9_gram565_run0 :=
  box12112_9_gram565_run0_eq

def box12112_9_gram565 : Tree 12 := .close 8 0x32b6b263b38732b6b386b8738673b362
private theorem box12112_9_gram565_checked : box12112_9_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram559_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram565_run (by decide +kernel)

def box12112_9_gram559 : Tree 12 := .split 0 0x0 3 6 (157493143118943) box12112_9_gram560 box12112_9_gram565
private theorem box12112_9_gram559_checked : box12112_9_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram558_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram559_run box12112_9_gram559_left_eq box12112_9_gram559_right_eq box12112_9_gram560_checked box12112_9_gram565_checked

private def box12112_9_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram558_right.bind (run row12112Orientation.signs 32 0x816280626032823186736582816261328231762121303210728386738162823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130))).map Grid.toRows)
private def box12112_9_gram566_run0 : Option (Grid 12) := box12112_9_gram566_run0Rows.map Grid.ofRows
private theorem box12112_9_gram566_run0_eq : (box12112_9_gram558_right.bind (run row12112Orientation.signs 32 0x816280626032823186736582816261328231762121303210728386738162823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130)) = box12112_9_gram566_run0 := by decide +kernel

private def box12112_9_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram566_run0.bind (run row12112Orientation.signs 7 0x8162806260328231867365828162))).map Grid.toRows)
private def box12112_9_gram566_run32 : Option (Grid 12) := box12112_9_gram566_run32Rows.map Grid.ofRows
private theorem box12112_9_gram566_run32_eq : (box12112_9_gram566_run0.bind (run row12112Orientation.signs 7 0x8162806260328231867365828162)) = box12112_9_gram566_run32 := by decide +kernel

private theorem box12112_9_gram566_run : box12112_9_gram558_right.bind (run row12112Orientation.signs 39 0x816280626032823186736582816261328231762121303210728386738162823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130) = box12112_9_gram566_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x816280626032823186736582816261328231762121303210728386738162823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130 box12112_9_gram566_run0_eq (box12112_9_gram566_run32_eq)

private def box12112_9_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram566_run32 0 0 3 6 (157493143118943) false).map Grid.toRows)
private def box12112_9_gram566_left : Option (Grid 12) := box12112_9_gram566_leftRows.map Grid.ofRows
private theorem box12112_9_gram566_left_eq : splitChild? row12112Orientation.signs box12112_9_gram566_run32 0 0 3 6 (157493143118943) false = box12112_9_gram566_left := by decide +kernel

private def box12112_9_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram566_run32 0 0 3 6 (157493143118943) true).map Grid.toRows)
private def box12112_9_gram566_right : Option (Grid 12) := box12112_9_gram566_rightRows.map Grid.ofRows
private theorem box12112_9_gram566_right_eq : splitChild? row12112Orientation.signs box12112_9_gram566_run32 0 0 3 6 (157493143118943) true = box12112_9_gram566_right := by decide +kernel

private def box12112_9_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram566_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b26343914031b3629362916290624391927172318621b120b387a19471837083b873b2637263b063706361826082b3629362916281628062865265326132603292718231))).map Grid.toRows)
private def box12112_9_gram567_run0 : Option (Grid 12) := box12112_9_gram567_run0Rows.map Grid.ofRows
private theorem box12112_9_gram567_run0_eq : (box12112_9_gram566_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b26343914031b3629362916290624391927172318621b120b387a19471837083b873b2637263b063706361826082b3629362916281628062865265326132603292718231)) = box12112_9_gram567_run0 := by decide +kernel

private def box12112_9_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram567_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b2634391))).map Grid.toRows)
private def box12112_9_gram567_run32 : Option (Grid 12) := box12112_9_gram567_run32Rows.map Grid.ofRows
private theorem box12112_9_gram567_run32_eq : (box12112_9_gram567_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b2634391)) = box12112_9_gram567_run32 := by decide +kernel

private def box12112_9_gram567_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram567_run32.bind (run row12112Orientation.signs 17 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b387))).map Grid.toRows)
private def box12112_9_gram567_run64 : Option (Grid 12) := box12112_9_gram567_run64Rows.map Grid.ofRows
private theorem box12112_9_gram567_run64_eq : (box12112_9_gram567_run32.bind (run row12112Orientation.signs 17 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b387)) = box12112_9_gram567_run64 := by decide +kernel

private theorem box12112_9_gram567_run : box12112_9_gram566_left.bind (run row12112Orientation.signs 81 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b26343914031b3629362916290624391927172318621b120b387a19471837083b873b2637263b063706361826082b3629362916281628062865265326132603292718231) = box12112_9_gram567_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b26343914031b3629362916290624391927172318621b120b387a19471837083b873b2637263b063706361826082b3629362916281628062865265326132603292718231 box12112_9_gram567_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b2634391 box12112_9_gram567_run32_eq (box12112_9_gram567_run64_eq))

def box12112_9_gram567 : Tree 12 := .close 81 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b26343914031b3629362916290624391927172318621b120b387a19471837083b873b2637263b063706361826082b3629362916281628062865265326132603292718231
private theorem box12112_9_gram567_checked : box12112_9_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram566_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram567_run (by decide +kernel)

private def box12112_9_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram566_right.bind (run row12112Orientation.signs 5 0x60836082862186306130))).map Grid.toRows)
private def box12112_9_gram568_run0 : Option (Grid 12) := box12112_9_gram568_run0Rows.map Grid.ofRows
private theorem box12112_9_gram568_run0_eq : (box12112_9_gram566_right.bind (run row12112Orientation.signs 5 0x60836082862186306130)) = box12112_9_gram568_run0 := by decide +kernel

private theorem box12112_9_gram568_run : box12112_9_gram566_right.bind (run row12112Orientation.signs 5 0x60836082862186306130) = box12112_9_gram568_run0 :=
  box12112_9_gram568_run0_eq

def box12112_9_gram568 : Tree 12 := .close 5 0x60836082862186306130
private theorem box12112_9_gram568_checked : box12112_9_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram568_run (by decide +kernel)

def box12112_9_gram566 : Tree 12 := .split 39 0x816280626032823186736582816261328231762121303210728386738162823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130 3 6 (157493143118943) box12112_9_gram567 box12112_9_gram568
private theorem box12112_9_gram566_checked : box12112_9_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram558_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram566_run box12112_9_gram566_left_eq box12112_9_gram566_right_eq box12112_9_gram567_checked box12112_9_gram568_checked

def box12112_9_gram558 : Tree 12 := .split 0 0x0 2 3 (84436012466180) box12112_9_gram559 box12112_9_gram566
private theorem box12112_9_gram558_checked : box12112_9_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram538_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram558_run box12112_9_gram558_left_eq box12112_9_gram558_right_eq box12112_9_gram559_checked box12112_9_gram566_checked

def box12112_9_gram538 : Tree 12 := .split 0 0x0 2 8 (-112039533656831) box12112_9_gram539 box12112_9_gram558
theorem box12112_9_gram538_checked : box12112_9_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram538_run box12112_9_gram538_left_eq box12112_9_gram538_right_eq box12112_9_gram539_checked box12112_9_gram558_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
