module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram741_left.bind (run row12112Orientation.signs 3 0x328565828652))).map Grid.toRows)
private def box12112_23_gram742_run0 : Option (Grid 12) := box12112_23_gram742_run0Rows.map Grid.ofRows
private theorem box12112_23_gram742_run0_eq : (box12112_23_gram741_left.bind (run row12112Orientation.signs 3 0x328565828652)) = box12112_23_gram742_run0 := by decide +kernel

private theorem box12112_23_gram742_run : box12112_23_gram741_left.bind (run row12112Orientation.signs 3 0x328565828652) = box12112_23_gram742_run0 :=
  box12112_23_gram742_run0_eq

private def box12112_23_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram742_run0 0 0 3 6 (89859350602758) false).map Grid.toRows)
private def box12112_23_gram742_left : Option (Grid 12) := box12112_23_gram742_leftRows.map Grid.ofRows
private theorem box12112_23_gram742_left_eq : splitChild? row12112Orientation.signs box12112_23_gram742_run0 0 0 3 6 (89859350602758) false = box12112_23_gram742_left := by decide +kernel

private def box12112_23_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram742_run0 0 0 3 6 (89859350602758) true).map Grid.toRows)
private def box12112_23_gram742_right : Option (Grid 12) := box12112_23_gram742_rightRows.map Grid.ofRows
private theorem box12112_23_gram742_right_eq : splitChild? row12112Orientation.signs box12112_23_gram742_run0 0 0 3 6 (89859350602758) true = box12112_23_gram742_right := by decide +kernel

private def box12112_23_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram742_left.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_23_gram743_run0 : Option (Grid 12) := box12112_23_gram743_run0Rows.map Grid.ofRows
private theorem box12112_23_gram743_run0_eq : (box12112_23_gram742_left.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_23_gram743_run0 := by decide +kernel

private theorem box12112_23_gram743_run : box12112_23_gram742_left.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_23_gram743_run0 :=
  box12112_23_gram743_run0_eq

private def box12112_23_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram743_run0 0 0 2 8 (-185448702706802) false).map Grid.toRows)
private def box12112_23_gram743_left : Option (Grid 12) := box12112_23_gram743_leftRows.map Grid.ofRows
private theorem box12112_23_gram743_left_eq : splitChild? row12112Orientation.signs box12112_23_gram743_run0 0 0 2 8 (-185448702706802) false = box12112_23_gram743_left := by decide +kernel

private def box12112_23_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram743_run0 0 0 2 8 (-185448702706802) true).map Grid.toRows)
private def box12112_23_gram743_right : Option (Grid 12) := box12112_23_gram743_rightRows.map Grid.ofRows
private theorem box12112_23_gram743_right_eq : splitChild? row12112Orientation.signs box12112_23_gram743_run0 0 0 2 8 (-185448702706802) true = box12112_23_gram743_right := by decide +kernel

private def box12112_23_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram743_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram744_run0 : Option (Grid 12) := box12112_23_gram744_run0Rows.map Grid.ofRows
private theorem box12112_23_gram744_run0_eq : (box12112_23_gram743_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram744_run0 := by decide +kernel

private theorem box12112_23_gram744_run : box12112_23_gram743_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram744_run0 :=
  box12112_23_gram744_run0_eq

def box12112_23_gram744 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram744_checked : box12112_23_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram743_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram744_run (by decide +kernel)

private theorem box12112_23_gram745_run : box12112_23_gram743_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram743_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram743_right

private def box12112_23_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram743_right 0 0 2 3 (47493810999361) false).map Grid.toRows)
private def box12112_23_gram745_left : Option (Grid 12) := box12112_23_gram745_leftRows.map Grid.ofRows
private theorem box12112_23_gram745_left_eq : splitChild? row12112Orientation.signs box12112_23_gram743_right 0 0 2 3 (47493810999361) false = box12112_23_gram745_left := by decide +kernel

private def box12112_23_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram743_right 0 0 2 3 (47493810999361) true).map Grid.toRows)
private def box12112_23_gram745_right : Option (Grid 12) := box12112_23_gram745_rightRows.map Grid.ofRows
private theorem box12112_23_gram745_right_eq : splitChild? row12112Orientation.signs box12112_23_gram743_right 0 0 2 3 (47493810999361) true = box12112_23_gram745_right := by decide +kernel

private def box12112_23_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram745_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b3727285b263b372b362b263b372b263b37275327285b173b2637532b387728572835162b83261322130))).map Grid.toRows)
private def box12112_23_gram746_run0 : Option (Grid 12) := box12112_23_gram746_run0Rows.map Grid.ofRows
private theorem box12112_23_gram746_run0_eq : (box12112_23_gram745_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b3727285b263b372b362b263b372b263b37275327285b173b2637532b387728572835162b83261322130)) = box12112_23_gram746_run0 := by decide +kernel

private theorem box12112_23_gram746_run : box12112_23_gram745_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b3727285b263b372b362b263b372b263b37275327285b173b2637532b387728572835162b83261322130) = box12112_23_gram746_run0 :=
  box12112_23_gram746_run0_eq

private def box12112_23_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram746_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram746_left : Option (Grid 12) := box12112_23_gram746_leftRows.map Grid.ofRows
private theorem box12112_23_gram746_left_eq : splitChild? row12112Orientation.signs box12112_23_gram746_run0 0 0 3 6 (78023174260863) false = box12112_23_gram746_left := by decide +kernel

private def box12112_23_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram746_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram746_right : Option (Grid 12) := box12112_23_gram746_rightRows.map Grid.ofRows
private theorem box12112_23_gram746_right_eq : splitChild? row12112Orientation.signs box12112_23_gram746_run0 0 0 3 6 (78023174260863) true = box12112_23_gram746_right := by decide +kernel

private theorem box12112_23_gram747_run : box12112_23_gram746_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram746_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram746_left

private def box12112_23_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram746_left 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram747_left : Option (Grid 12) := box12112_23_gram747_leftRows.map Grid.ofRows
private theorem box12112_23_gram747_left_eq : splitChild? row12112Orientation.signs box12112_23_gram746_left 0 0 2 8 (-174062497049349) false = box12112_23_gram747_left := by decide +kernel

private def box12112_23_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram746_left 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram747_right : Option (Grid 12) := box12112_23_gram747_rightRows.map Grid.ofRows
private theorem box12112_23_gram747_right_eq : splitChild? row12112Orientation.signs box12112_23_gram746_left 0 0 2 8 (-174062497049349) true = box12112_23_gram747_right := by decide +kernel

private def box12112_23_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram747_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram748_run0 : Option (Grid 12) := box12112_23_gram748_run0Rows.map Grid.ofRows
private theorem box12112_23_gram748_run0_eq : (box12112_23_gram747_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram748_run0 := by decide +kernel

private theorem box12112_23_gram748_run : box12112_23_gram747_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram748_run0 :=
  box12112_23_gram748_run0_eq

def box12112_23_gram748 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram748_checked : box12112_23_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram747_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram748_run (by decide +kernel)

private def box12112_23_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram747_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_23_gram749_run0 : Option (Grid 12) := box12112_23_gram749_run0Rows.map Grid.ofRows
private theorem box12112_23_gram749_run0_eq : (box12112_23_gram747_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_23_gram749_run0 := by decide +kernel

private theorem box12112_23_gram749_run : box12112_23_gram747_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_23_gram749_run0 :=
  box12112_23_gram749_run0_eq

private def box12112_23_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram749_run0 0 0 2 3 (36767817250911) false).map Grid.toRows)
private def box12112_23_gram749_left : Option (Grid 12) := box12112_23_gram749_leftRows.map Grid.ofRows
private theorem box12112_23_gram749_left_eq : splitChild? row12112Orientation.signs box12112_23_gram749_run0 0 0 2 3 (36767817250911) false = box12112_23_gram749_left := by decide +kernel

private def box12112_23_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram749_run0 0 0 2 3 (36767817250911) true).map Grid.toRows)
private def box12112_23_gram749_right : Option (Grid 12) := box12112_23_gram749_rightRows.map Grid.ofRows
private theorem box12112_23_gram749_right_eq : splitChild? row12112Orientation.signs box12112_23_gram749_run0 0 0 2 3 (36767817250911) true = box12112_23_gram749_right := by decide +kernel

private def box12112_23_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram749_left.bind (run row12112Orientation.signs 31 0x51baa165a6b3b583b873b563b372b362a352a152a6326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b263516376b25382b372b36265322130))).map Grid.toRows)
private def box12112_23_gram750_run0 : Option (Grid 12) := box12112_23_gram750_run0Rows.map Grid.ofRows
private theorem box12112_23_gram750_run0_eq : (box12112_23_gram749_left.bind (run row12112Orientation.signs 31 0x51baa165a6b3b583b873b563b372b362a352a152a6326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b263516376b25382b372b36265322130)) = box12112_23_gram750_run0 := by decide +kernel

private theorem box12112_23_gram750_run : box12112_23_gram749_left.bind (run row12112Orientation.signs 31 0x51baa165a6b3b583b873b563b372b362a352a152a6326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b263516376b25382b372b36265322130) = box12112_23_gram750_run0 :=
  box12112_23_gram750_run0_eq

def box12112_23_gram750 : Tree 12 := .close 31 0x51baa165a6b3b583b873b563b372b362a352a152a6326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b263516376b25382b372b36265322130
private theorem box12112_23_gram750_checked : box12112_23_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram749_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram750_run (by decide +kernel)

private def box12112_23_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram749_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram751_run0 : Option (Grid 12) := box12112_23_gram751_run0Rows.map Grid.ofRows
private theorem box12112_23_gram751_run0_eq : (box12112_23_gram749_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram751_run0 := by decide +kernel

private theorem box12112_23_gram751_run : box12112_23_gram749_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram751_run0 :=
  box12112_23_gram751_run0_eq

def box12112_23_gram751 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram751_checked : box12112_23_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram749_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram751_run (by decide +kernel)

def box12112_23_gram749 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (36767817250911) box12112_23_gram750 box12112_23_gram751
private theorem box12112_23_gram749_checked : box12112_23_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram747_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram749_run box12112_23_gram749_left_eq box12112_23_gram749_right_eq box12112_23_gram750_checked box12112_23_gram751_checked

def box12112_23_gram747 : Tree 12 := .split 0 0x0 2 8 (-174062497049349) box12112_23_gram748 box12112_23_gram749
private theorem box12112_23_gram747_checked : box12112_23_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram746_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram747_run box12112_23_gram747_left_eq box12112_23_gram747_right_eq box12112_23_gram748_checked box12112_23_gram749_checked

private def box12112_23_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram746_right.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b36253b8a3b7728576b3b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b372b3626532))).map Grid.toRows)
private def box12112_23_gram752_run0 : Option (Grid 12) := box12112_23_gram752_run0Rows.map Grid.ofRows
private theorem box12112_23_gram752_run0_eq : (box12112_23_gram746_right.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b36253b8a3b7728576b3b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b372b3626532)) = box12112_23_gram752_run0 := by decide +kernel

private def box12112_23_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram752_run0.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b87285))).map Grid.toRows)
private def box12112_23_gram752_run32 : Option (Grid 12) := box12112_23_gram752_run32Rows.map Grid.ofRows
private theorem box12112_23_gram752_run32_eq : (box12112_23_gram752_run0.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b87285)) = box12112_23_gram752_run32 := by decide +kernel

private def box12112_23_gram752_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram752_run32.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b3626532))).map Grid.toRows)
private def box12112_23_gram752_run64 : Option (Grid 12) := box12112_23_gram752_run64Rows.map Grid.ofRows
private theorem box12112_23_gram752_run64_eq : (box12112_23_gram752_run32.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b3626532)) = box12112_23_gram752_run64 := by decide +kernel

private def box12112_23_gram752_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram752_run64.bind (run row12112Orientation.signs 18 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372))).map Grid.toRows)
private def box12112_23_gram752_run96 : Option (Grid 12) := box12112_23_gram752_run96Rows.map Grid.ofRows
private theorem box12112_23_gram752_run96_eq : (box12112_23_gram752_run64.bind (run row12112Orientation.signs 18 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372)) = box12112_23_gram752_run96 := by decide +kernel

private theorem box12112_23_gram752_run : box12112_23_gram746_right.bind (run row12112Orientation.signs 114 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b36253b8a3b7728576b3b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b372b3626532) = box12112_23_gram752_run96 :=
  run_from_eq row12112Orientation.signs 32 82 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b36253b8a3b7728576b3b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b372b3626532 box12112_23_gram752_run0_eq (run_from_eq row12112Orientation.signs 32 50 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b87285 box12112_23_gram752_run32_eq (run_from_eq row12112Orientation.signs 32 18 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b3626532 box12112_23_gram752_run64_eq (box12112_23_gram752_run96_eq)))

private def box12112_23_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram752_run96 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram752_left : Option (Grid 12) := box12112_23_gram752_leftRows.map Grid.ofRows
private theorem box12112_23_gram752_left_eq : splitChild? row12112Orientation.signs box12112_23_gram752_run96 0 0 2 8 (-174062497049349) false = box12112_23_gram752_left := by decide +kernel

private def box12112_23_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram752_run96 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram752_right : Option (Grid 12) := box12112_23_gram752_rightRows.map Grid.ofRows
private theorem box12112_23_gram752_right_eq : splitChild? row12112Orientation.signs box12112_23_gram752_run96 0 0 2 8 (-174062497049349) true = box12112_23_gram752_right := by decide +kernel

private def box12112_23_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram752_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram753_run0 : Option (Grid 12) := box12112_23_gram753_run0Rows.map Grid.ofRows
private theorem box12112_23_gram753_run0_eq : (box12112_23_gram752_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram753_run0 := by decide +kernel

private theorem box12112_23_gram753_run : box12112_23_gram752_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram753_run0 :=
  box12112_23_gram753_run0_eq

def box12112_23_gram753 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram753_checked : box12112_23_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram752_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram753_run (by decide +kernel)

private def box12112_23_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram752_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6a165b583b563b372b3626532b132a13251322130a6b8a3b853b8a2b832b6a8b57285b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b263b372b3626532))).map Grid.toRows)
private def box12112_23_gram754_run0 : Option (Grid 12) := box12112_23_gram754_run0Rows.map Grid.ofRows
private theorem box12112_23_gram754_run0_eq : (box12112_23_gram752_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6a165b583b563b372b3626532b132a13251322130a6b8a3b853b8a2b832b6a8b57285b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b263b372b3626532)) = box12112_23_gram754_run0 := by decide +kernel

private def box12112_23_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram754_run0.bind (run row12112Orientation.signs 14 0x80323251213051ba32b6a165b583b563b372b3626532b132a1325132))).map Grid.toRows)
private def box12112_23_gram754_run32 : Option (Grid 12) := box12112_23_gram754_run32Rows.map Grid.ofRows
private theorem box12112_23_gram754_run32_eq : (box12112_23_gram754_run0.bind (run row12112Orientation.signs 14 0x80323251213051ba32b6a165b583b563b372b3626532b132a1325132)) = box12112_23_gram754_run32 := by decide +kernel

private theorem box12112_23_gram754_run : box12112_23_gram752_right.bind (run row12112Orientation.signs 46 0x80323251213051ba32b6a165b583b563b372b3626532b132a13251322130a6b8a3b853b8a2b832b6a8b57285b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b263b372b3626532) = box12112_23_gram754_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x80323251213051ba32b6a165b583b563b372b3626532b132a13251322130a6b8a3b853b8a2b832b6a8b57285b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b263b372b3626532 box12112_23_gram754_run0_eq (box12112_23_gram754_run32_eq)

def box12112_23_gram754 : Tree 12 := .close 46 0x80323251213051ba32b6a165b583b563b372b3626532b132a13251322130a6b8a3b853b8a2b832b6a8b57285b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b263b372b3626532
private theorem box12112_23_gram754_checked : box12112_23_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram752_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram754_run (by decide +kernel)

def box12112_23_gram752 : Tree 12 := .split 114 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b36253b8a3b7728576b3b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b372b3626532 2 8 (-174062497049349) box12112_23_gram753 box12112_23_gram754
private theorem box12112_23_gram752_checked : box12112_23_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram752_run box12112_23_gram752_left_eq box12112_23_gram752_right_eq box12112_23_gram753_checked box12112_23_gram754_checked

def box12112_23_gram746 : Tree 12 := .split 25 0xb263b372b362b263b3727285b263b372b362b263b372b263b37275327285b173b2637532b387728572835162b83261322130 3 6 (78023174260863) box12112_23_gram747 box12112_23_gram752
private theorem box12112_23_gram746_checked : box12112_23_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram746_run box12112_23_gram746_left_eq box12112_23_gram746_right_eq box12112_23_gram747_checked box12112_23_gram752_checked

private def box12112_23_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram745_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram755_run0 : Option (Grid 12) := box12112_23_gram755_run0Rows.map Grid.ofRows
private theorem box12112_23_gram755_run0_eq : (box12112_23_gram745_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram755_run0 := by decide +kernel

private theorem box12112_23_gram755_run : box12112_23_gram745_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram755_run0 :=
  box12112_23_gram755_run0_eq

def box12112_23_gram755 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram755_checked : box12112_23_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram745_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram755_run (by decide +kernel)

def box12112_23_gram745 : Tree 12 := .split 0 0x0 2 3 (47493810999361) box12112_23_gram746 box12112_23_gram755
private theorem box12112_23_gram745_checked : box12112_23_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram743_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram745_run box12112_23_gram745_left_eq box12112_23_gram745_right_eq box12112_23_gram746_checked box12112_23_gram755_checked

def box12112_23_gram743 : Tree 12 := .split 3 0x756376836532 2 8 (-185448702706802) box12112_23_gram744 box12112_23_gram745
private theorem box12112_23_gram743_checked : box12112_23_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram742_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram743_run box12112_23_gram743_left_eq box12112_23_gram743_right_eq box12112_23_gram744_checked box12112_23_gram745_checked

private theorem box12112_23_gram756_run : box12112_23_gram742_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram742_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram742_right

private def box12112_23_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram742_right 0 0 2 8 (-185448702706802) false).map Grid.toRows)
private def box12112_23_gram756_left : Option (Grid 12) := box12112_23_gram756_leftRows.map Grid.ofRows
private theorem box12112_23_gram756_left_eq : splitChild? row12112Orientation.signs box12112_23_gram742_right 0 0 2 8 (-185448702706802) false = box12112_23_gram756_left := by decide +kernel

private def box12112_23_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram742_right 0 0 2 8 (-185448702706802) true).map Grid.toRows)
private def box12112_23_gram756_right : Option (Grid 12) := box12112_23_gram756_rightRows.map Grid.ofRows
private theorem box12112_23_gram756_right_eq : splitChild? row12112Orientation.signs box12112_23_gram742_right 0 0 2 8 (-185448702706802) true = box12112_23_gram756_right := by decide +kernel

private def box12112_23_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram756_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram757_run0 : Option (Grid 12) := box12112_23_gram757_run0Rows.map Grid.ofRows
private theorem box12112_23_gram757_run0_eq : (box12112_23_gram756_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram757_run0 := by decide +kernel

private theorem box12112_23_gram757_run : box12112_23_gram756_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram757_run0 :=
  box12112_23_gram757_run0_eq

def box12112_23_gram757 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram757_checked : box12112_23_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram756_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram757_run (by decide +kernel)

private def box12112_23_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram756_right.bind (run row12112Orientation.signs 7 0xb387b873b263b387b873b362b263))).map Grid.toRows)
private def box12112_23_gram758_run0 : Option (Grid 12) := box12112_23_gram758_run0Rows.map Grid.ofRows
private theorem box12112_23_gram758_run0_eq : (box12112_23_gram756_right.bind (run row12112Orientation.signs 7 0xb387b873b263b387b873b362b263)) = box12112_23_gram758_run0 := by decide +kernel

private theorem box12112_23_gram758_run : box12112_23_gram756_right.bind (run row12112Orientation.signs 7 0xb387b873b263b387b873b362b263) = box12112_23_gram758_run0 :=
  box12112_23_gram758_run0_eq

private def box12112_23_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram758_run0 0 0 2 3 (47493810999361) false).map Grid.toRows)
private def box12112_23_gram758_left : Option (Grid 12) := box12112_23_gram758_leftRows.map Grid.ofRows
private theorem box12112_23_gram758_left_eq : splitChild? row12112Orientation.signs box12112_23_gram758_run0 0 0 2 3 (47493810999361) false = box12112_23_gram758_left := by decide +kernel

private def box12112_23_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram758_run0 0 0 2 3 (47493810999361) true).map Grid.toRows)
private def box12112_23_gram758_right : Option (Grid 12) := box12112_23_gram758_rightRows.map Grid.ofRows
private theorem box12112_23_gram758_right_eq : splitChild? row12112Orientation.signs box12112_23_gram758_run0 0 0 2 3 (47493810999361) true = box12112_23_gram758_right := by decide +kernel

private def box12112_23_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram758_left.bind (run row12112Orientation.signs 32 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b26376b2b372b362b53272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532))).map Grid.toRows)
private def box12112_23_gram759_run0 : Option (Grid 12) := box12112_23_gram759_run0Rows.map Grid.ofRows
private theorem box12112_23_gram759_run0_eq : (box12112_23_gram758_left.bind (run row12112Orientation.signs 32 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b26376b2b372b362b53272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532)) = box12112_23_gram759_run0 := by decide +kernel

private def box12112_23_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram759_run0.bind (run row12112Orientation.signs 32 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563))).map Grid.toRows)
private def box12112_23_gram759_run32 : Option (Grid 12) := box12112_23_gram759_run32Rows.map Grid.ofRows
private theorem box12112_23_gram759_run32_eq : (box12112_23_gram759_run0.bind (run row12112Orientation.signs 32 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563)) = box12112_23_gram759_run32 := by decide +kernel

private def box12112_23_gram759_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram759_run32.bind (run row12112Orientation.signs 32 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3))).map Grid.toRows)
private def box12112_23_gram759_run64 : Option (Grid 12) := box12112_23_gram759_run64Rows.map Grid.ofRows
private theorem box12112_23_gram759_run64_eq : (box12112_23_gram759_run32.bind (run row12112Orientation.signs 32 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3)) = box12112_23_gram759_run64 := by decide +kernel

private def box12112_23_gram759_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram759_run64.bind (run row12112Orientation.signs 11 0x53b8728572b3b8737563b263b372b362b532653253b8))).map Grid.toRows)
private def box12112_23_gram759_run96 : Option (Grid 12) := box12112_23_gram759_run96Rows.map Grid.ofRows
private theorem box12112_23_gram759_run96_eq : (box12112_23_gram759_run64.bind (run row12112Orientation.signs 11 0x53b8728572b3b8737563b263b372b362b532653253b8)) = box12112_23_gram759_run96 := by decide +kernel

private theorem box12112_23_gram759_run : box12112_23_gram758_left.bind (run row12112Orientation.signs 107 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b26376b2b372b362b53272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532) = box12112_23_gram759_run96 :=
  run_from_eq row12112Orientation.signs 32 75 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b26376b2b372b362b53272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532 box12112_23_gram759_run0_eq (run_from_eq row12112Orientation.signs 32 43 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563 box12112_23_gram759_run32_eq (run_from_eq row12112Orientation.signs 32 11 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3 box12112_23_gram759_run64_eq (box12112_23_gram759_run96_eq)))

private def box12112_23_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram759_run96 0 0 3 6 (101695526944653) false).map Grid.toRows)
private def box12112_23_gram759_left : Option (Grid 12) := box12112_23_gram759_leftRows.map Grid.ofRows
private theorem box12112_23_gram759_left_eq : splitChild? row12112Orientation.signs box12112_23_gram759_run96 0 0 3 6 (101695526944653) false = box12112_23_gram759_left := by decide +kernel

private def box12112_23_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram759_run96 0 0 3 6 (101695526944653) true).map Grid.toRows)
private def box12112_23_gram759_right : Option (Grid 12) := box12112_23_gram759_rightRows.map Grid.ofRows
private theorem box12112_23_gram759_right_eq : splitChild? row12112Orientation.signs box12112_23_gram759_run96 0 0 3 6 (101695526944653) true = box12112_23_gram759_right := by decide +kernel

private def box12112_23_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram759_left.bind (run row12112Orientation.signs 10 0x803232b6b37272857563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_23_gram760_run0 : Option (Grid 12) := box12112_23_gram760_run0Rows.map Grid.ofRows
private theorem box12112_23_gram760_run0_eq : (box12112_23_gram759_left.bind (run row12112Orientation.signs 10 0x803232b6b37272857563b26376b2b372b3626532)) = box12112_23_gram760_run0 := by decide +kernel

private theorem box12112_23_gram760_run : box12112_23_gram759_left.bind (run row12112Orientation.signs 10 0x803232b6b37272857563b26376b2b372b3626532) = box12112_23_gram760_run0 :=
  box12112_23_gram760_run0_eq

def box12112_23_gram760 : Tree 12 := .close 10 0x803232b6b37272857563b26376b2b372b3626532
private theorem box12112_23_gram760_checked : box12112_23_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram760_run (by decide +kernel)

private def box12112_23_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram759_right.bind (run row12112Orientation.signs 6 0x82b5b583b873b263b372b362))).map Grid.toRows)
private def box12112_23_gram761_run0 : Option (Grid 12) := box12112_23_gram761_run0Rows.map Grid.ofRows
private theorem box12112_23_gram761_run0_eq : (box12112_23_gram759_right.bind (run row12112Orientation.signs 6 0x82b5b583b873b263b372b362)) = box12112_23_gram761_run0 := by decide +kernel

private theorem box12112_23_gram761_run : box12112_23_gram759_right.bind (run row12112Orientation.signs 6 0x82b5b583b873b263b372b362) = box12112_23_gram761_run0 :=
  box12112_23_gram761_run0_eq

def box12112_23_gram761 : Tree 12 := .close 6 0x82b5b583b873b263b372b362
private theorem box12112_23_gram761_checked : box12112_23_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram761_run (by decide +kernel)

def box12112_23_gram759 : Tree 12 := .split 107 0x53b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b26376b2b372b362b53272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532 3 6 (101695526944653) box12112_23_gram760 box12112_23_gram761
private theorem box12112_23_gram759_checked : box12112_23_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram758_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram759_run box12112_23_gram759_left_eq box12112_23_gram759_right_eq box12112_23_gram760_checked box12112_23_gram761_checked

private def box12112_23_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram758_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram762_run0 : Option (Grid 12) := box12112_23_gram762_run0Rows.map Grid.ofRows
private theorem box12112_23_gram762_run0_eq : (box12112_23_gram758_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram762_run0 := by decide +kernel

private theorem box12112_23_gram762_run : box12112_23_gram758_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram762_run0 :=
  box12112_23_gram762_run0_eq

def box12112_23_gram762 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram762_checked : box12112_23_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram758_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram762_run (by decide +kernel)

def box12112_23_gram758 : Tree 12 := .split 7 0xb387b873b263b387b873b362b263 2 3 (47493810999361) box12112_23_gram759 box12112_23_gram762
private theorem box12112_23_gram758_checked : box12112_23_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram756_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram758_run box12112_23_gram758_left_eq box12112_23_gram758_right_eq box12112_23_gram759_checked box12112_23_gram762_checked

def box12112_23_gram756 : Tree 12 := .split 0 0x0 2 8 (-185448702706802) box12112_23_gram757 box12112_23_gram758
private theorem box12112_23_gram756_checked : box12112_23_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram742_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram756_run box12112_23_gram756_left_eq box12112_23_gram756_right_eq box12112_23_gram757_checked box12112_23_gram758_checked

def box12112_23_gram742 : Tree 12 := .split 3 0x328565828652 3 6 (89859350602758) box12112_23_gram743 box12112_23_gram756
theorem box12112_23_gram742_checked : box12112_23_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram741_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram742_run box12112_23_gram742_left_eq box12112_23_gram742_right_eq box12112_23_gram743_checked box12112_23_gram756_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
