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
private def box12112_17_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram575_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_17_gram587_run0 : Option (Grid 12) := box12112_17_gram587_run0Rows.map Grid.ofRows
private theorem box12112_17_gram587_run0_eq : (box12112_17_gram575_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_17_gram587_run0 := by decide +kernel

private theorem box12112_17_gram587_run : box12112_17_gram575_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_17_gram587_run0 :=
  box12112_17_gram587_run0_eq

private def box12112_17_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram587_run0 0 0 2 3 (50265621013678) false).map Grid.toRows)
private def box12112_17_gram587_left : Option (Grid 12) := box12112_17_gram587_leftRows.map Grid.ofRows
private theorem box12112_17_gram587_left_eq : splitChild? row12112Orientation.signs box12112_17_gram587_run0 0 0 2 3 (50265621013678) false = box12112_17_gram587_left := by decide +kernel

private def box12112_17_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram587_run0 0 0 2 3 (50265621013678) true).map Grid.toRows)
private def box12112_17_gram587_right : Option (Grid 12) := box12112_17_gram587_rightRows.map Grid.ofRows
private theorem box12112_17_gram587_right_eq : splitChild? row12112Orientation.signs box12112_17_gram587_run0 0 0 2 3 (50265621013678) true = box12112_17_gram587_right := by decide +kernel

private def box12112_17_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram587_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130))).map Grid.toRows)
private def box12112_17_gram588_run0 : Option (Grid 12) := box12112_17_gram588_run0Rows.map Grid.ofRows
private theorem box12112_17_gram588_run0_eq : (box12112_17_gram587_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130)) = box12112_17_gram588_run0 := by decide +kernel

private theorem box12112_17_gram588_run : box12112_17_gram587_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130) = box12112_17_gram588_run0 :=
  box12112_17_gram588_run0_eq

private def box12112_17_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram588_run0 0 0 3 6 (87880863369495) false).map Grid.toRows)
private def box12112_17_gram588_left : Option (Grid 12) := box12112_17_gram588_leftRows.map Grid.ofRows
private theorem box12112_17_gram588_left_eq : splitChild? row12112Orientation.signs box12112_17_gram588_run0 0 0 3 6 (87880863369495) false = box12112_17_gram588_left := by decide +kernel

private def box12112_17_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram588_run0 0 0 3 6 (87880863369495) true).map Grid.toRows)
private def box12112_17_gram588_right : Option (Grid 12) := box12112_17_gram588_rightRows.map Grid.ofRows
private theorem box12112_17_gram588_right_eq : splitChild? row12112Orientation.signs box12112_17_gram588_run0 0 0 3 6 (87880863369495) true = box12112_17_gram588_right := by decide +kernel

private def box12112_17_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram588_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b362b263b372b362b263b372b173b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_17_gram589_run0 : Option (Grid 12) := box12112_17_gram589_run0Rows.map Grid.ofRows
private theorem box12112_17_gram589_run0_eq : (box12112_17_gram588_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b362b263b372b362b263b372b173b263b37272857563b2637263768365326132)) = box12112_17_gram589_run0 := by decide +kernel

private theorem box12112_17_gram589_run : box12112_17_gram588_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b362b263b372b362b263b372b173b263b37272857563b2637263768365326132) = box12112_17_gram589_run0 :=
  box12112_17_gram589_run0_eq

private def box12112_17_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram589_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram589_left : Option (Grid 12) := box12112_17_gram589_leftRows.map Grid.ofRows
private theorem box12112_17_gram589_left_eq : splitChild? row12112Orientation.signs box12112_17_gram589_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram589_left := by decide +kernel

private def box12112_17_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram589_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram589_right : Option (Grid 12) := box12112_17_gram589_rightRows.map Grid.ofRows
private theorem box12112_17_gram589_right_eq : splitChild? row12112Orientation.signs box12112_17_gram589_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram589_right := by decide +kernel

private def box12112_17_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram589_left.bind (run row12112Orientation.signs 9 0x516351b2b132b563b372b263b37272857283))).map Grid.toRows)
private def box12112_17_gram590_run0 : Option (Grid 12) := box12112_17_gram590_run0Rows.map Grid.ofRows
private theorem box12112_17_gram590_run0_eq : (box12112_17_gram589_left.bind (run row12112Orientation.signs 9 0x516351b2b132b563b372b263b37272857283)) = box12112_17_gram590_run0 := by decide +kernel

private theorem box12112_17_gram590_run : box12112_17_gram589_left.bind (run row12112Orientation.signs 9 0x516351b2b132b563b372b263b37272857283) = box12112_17_gram590_run0 :=
  box12112_17_gram590_run0_eq

private def box12112_17_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram590_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram590_left : Option (Grid 12) := box12112_17_gram590_leftRows.map Grid.ofRows
private theorem box12112_17_gram590_left_eq : splitChild? row12112Orientation.signs box12112_17_gram590_run0 0 0 2 3 (36519799600684) false = box12112_17_gram590_left := by decide +kernel

private def box12112_17_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram590_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram590_right : Option (Grid 12) := box12112_17_gram590_rightRows.map Grid.ofRows
private theorem box12112_17_gram590_right_eq : splitChild? row12112Orientation.signs box12112_17_gram590_run0 0 0 2 3 (36519799600684) true = box12112_17_gram590_right := by decide +kernel

private def box12112_17_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram590_left.bind (run row12112Orientation.signs 13 0x32b6b283b873b372b36272b3728372857563b263b372b3626532))).map Grid.toRows)
private def box12112_17_gram591_run0 : Option (Grid 12) := box12112_17_gram591_run0Rows.map Grid.ofRows
private theorem box12112_17_gram591_run0_eq : (box12112_17_gram590_left.bind (run row12112Orientation.signs 13 0x32b6b283b873b372b36272b3728372857563b263b372b3626532)) = box12112_17_gram591_run0 := by decide +kernel

private theorem box12112_17_gram591_run : box12112_17_gram590_left.bind (run row12112Orientation.signs 13 0x32b6b283b873b372b36272b3728372857563b263b372b3626532) = box12112_17_gram591_run0 :=
  box12112_17_gram591_run0_eq

def box12112_17_gram591 : Tree 12 := .close 13 0x32b6b283b873b372b36272b3728372857563b263b372b3626532
private theorem box12112_17_gram591_checked : box12112_17_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram590_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram591_run (by decide +kernel)

private def box12112_17_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram590_right.bind (run row12112Orientation.signs 32 0x325151bab1a5a194b563b3729172a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b362653251322130))).map Grid.toRows)
private def box12112_17_gram592_run0 : Option (Grid 12) := box12112_17_gram592_run0Rows.map Grid.ofRows
private theorem box12112_17_gram592_run0_eq : (box12112_17_gram590_right.bind (run row12112Orientation.signs 32 0x325151bab1a5a194b563b3729172a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b362653251322130)) = box12112_17_gram592_run0 := by decide +kernel

private def box12112_17_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram592_run0.bind (run row12112Orientation.signs 3 0x325151bab1a5))).map Grid.toRows)
private def box12112_17_gram592_run32 : Option (Grid 12) := box12112_17_gram592_run32Rows.map Grid.ofRows
private theorem box12112_17_gram592_run32_eq : (box12112_17_gram592_run0.bind (run row12112Orientation.signs 3 0x325151bab1a5)) = box12112_17_gram592_run32 := by decide +kernel

private theorem box12112_17_gram592_run : box12112_17_gram590_right.bind (run row12112Orientation.signs 35 0x325151bab1a5a194b563b3729172a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b362653251322130) = box12112_17_gram592_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x325151bab1a5a194b563b3729172a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b362653251322130 box12112_17_gram592_run0_eq (box12112_17_gram592_run32_eq)

def box12112_17_gram592 : Tree 12 := .close 35 0x325151bab1a5a194b563b3729172a152b532b1327132a2b8a8b5728572b3b873b563b263b372b3627532728572b3b263b372b3627532728572837563b263b362653251322130
private theorem box12112_17_gram592_checked : box12112_17_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram590_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram592_run (by decide +kernel)

def box12112_17_gram590 : Tree 12 := .split 9 0x516351b2b132b563b372b263b37272857283 2 3 (36519799600684) box12112_17_gram591 box12112_17_gram592
private theorem box12112_17_gram590_checked : box12112_17_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram589_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram590_run box12112_17_gram590_left_eq box12112_17_gram590_right_eq box12112_17_gram591_checked box12112_17_gram592_checked

private def box12112_17_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram589_right.bind (run row12112Orientation.signs 3 0x83b7b362b832))).map Grid.toRows)
private def box12112_17_gram593_run0 : Option (Grid 12) := box12112_17_gram593_run0Rows.map Grid.ofRows
private theorem box12112_17_gram593_run0_eq : (box12112_17_gram589_right.bind (run row12112Orientation.signs 3 0x83b7b362b832)) = box12112_17_gram593_run0 := by decide +kernel

private theorem box12112_17_gram593_run : box12112_17_gram589_right.bind (run row12112Orientation.signs 3 0x83b7b362b832) = box12112_17_gram593_run0 :=
  box12112_17_gram593_run0_eq

def box12112_17_gram593 : Tree 12 := .close 3 0x83b7b362b832
private theorem box12112_17_gram593_checked : box12112_17_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram589_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram593_run (by decide +kernel)

def box12112_17_gram589 : Tree 12 := .split 20 0xb263b372b263b372b362b263b372b362b263b372b173b263b37272857563b2637263768365326132 2 8 (-137985745758452) box12112_17_gram590 box12112_17_gram593
private theorem box12112_17_gram589_checked : box12112_17_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram588_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram589_run box12112_17_gram589_left_eq box12112_17_gram589_right_eq box12112_17_gram590_checked box12112_17_gram593_checked

private def box12112_17_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram588_right.bind (run row12112Orientation.signs 32 0xb273b263b372b36232b6728575b382b3b583b873b563b263b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_17_gram594_run0 : Option (Grid 12) := box12112_17_gram594_run0Rows.map Grid.ofRows
private theorem box12112_17_gram594_run0_eq : (box12112_17_gram588_right.bind (run row12112Orientation.signs 32 0xb273b263b372b36232b6728575b382b3b583b873b563b263b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_17_gram594_run0 := by decide +kernel

private def box12112_17_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram594_run0.bind (run row12112Orientation.signs 1 0xb273))).map Grid.toRows)
private def box12112_17_gram594_run32 : Option (Grid 12) := box12112_17_gram594_run32Rows.map Grid.ofRows
private theorem box12112_17_gram594_run32_eq : (box12112_17_gram594_run0.bind (run row12112Orientation.signs 1 0xb273)) = box12112_17_gram594_run32 := by decide +kernel

private theorem box12112_17_gram594_run : box12112_17_gram588_right.bind (run row12112Orientation.signs 33 0xb273b263b372b36232b6728575b382b3b583b873b563b263b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_17_gram594_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb273b263b372b36232b6728575b382b3b583b873b563b263b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532 box12112_17_gram594_run0_eq (box12112_17_gram594_run32_eq)

def box12112_17_gram594 : Tree 12 := .close 33 0xb273b263b372b36232b6728575b382b3b583b873b563b263b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_17_gram594_checked : box12112_17_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram594_run (by decide +kernel)

def box12112_17_gram588 : Tree 12 := .split 5 0xb387b873b362b2632130 3 6 (87880863369495) box12112_17_gram589 box12112_17_gram594
private theorem box12112_17_gram588_checked : box12112_17_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram587_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram588_run box12112_17_gram588_left_eq box12112_17_gram588_right_eq box12112_17_gram589_checked box12112_17_gram594_checked

private def box12112_17_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram587_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_17_gram595_run0 : Option (Grid 12) := box12112_17_gram595_run0Rows.map Grid.ofRows
private theorem box12112_17_gram595_run0_eq : (box12112_17_gram587_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_17_gram595_run0 := by decide +kernel

private theorem box12112_17_gram595_run : box12112_17_gram587_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_17_gram595_run0 :=
  box12112_17_gram595_run0_eq

private def box12112_17_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram595_run0 0 0 3 6 (87880863369495) false).map Grid.toRows)
private def box12112_17_gram595_left : Option (Grid 12) := box12112_17_gram595_leftRows.map Grid.ofRows
private theorem box12112_17_gram595_left_eq : splitChild? row12112Orientation.signs box12112_17_gram595_run0 0 0 3 6 (87880863369495) false = box12112_17_gram595_left := by decide +kernel

private def box12112_17_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram595_run0 0 0 3 6 (87880863369495) true).map Grid.toRows)
private def box12112_17_gram595_right : Option (Grid 12) := box12112_17_gram595_rightRows.map Grid.ofRows
private theorem box12112_17_gram595_right_eq : splitChild? row12112Orientation.signs box12112_17_gram595_run0 0 0 3 6 (87880863369495) true = box12112_17_gram595_right := by decide +kernel

private def box12112_17_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram595_left.bind (run row12112Orientation.signs 7 0x7263513251207683506365326032))).map Grid.toRows)
private def box12112_17_gram596_run0 : Option (Grid 12) := box12112_17_gram596_run0Rows.map Grid.ofRows
private theorem box12112_17_gram596_run0_eq : (box12112_17_gram595_left.bind (run row12112Orientation.signs 7 0x7263513251207683506365326032)) = box12112_17_gram596_run0 := by decide +kernel

private theorem box12112_17_gram596_run : box12112_17_gram595_left.bind (run row12112Orientation.signs 7 0x7263513251207683506365326032) = box12112_17_gram596_run0 :=
  box12112_17_gram596_run0_eq

private def box12112_17_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram596_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram596_left : Option (Grid 12) := box12112_17_gram596_leftRows.map Grid.ofRows
private theorem box12112_17_gram596_left_eq : splitChild? row12112Orientation.signs box12112_17_gram596_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram596_left := by decide +kernel

private def box12112_17_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram596_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram596_right : Option (Grid 12) := box12112_17_gram596_rightRows.map Grid.ofRows
private theorem box12112_17_gram596_right_eq : splitChild? row12112Orientation.signs box12112_17_gram596_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram596_right := by decide +kernel

private def box12112_17_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram596_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b3727521b1207285b263b063b37275217285b263752172857521a2857283))).map Grid.toRows)
private def box12112_17_gram597_run0 : Option (Grid 12) := box12112_17_gram597_run0Rows.map Grid.ofRows
private theorem box12112_17_gram597_run0_eq : (box12112_17_gram596_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b3727521b1207285b263b063b37275217285b263752172857521a2857283)) = box12112_17_gram597_run0 := by decide +kernel

private theorem box12112_17_gram597_run : box12112_17_gram596_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b3727521b1207285b263b063b37275217285b263752172857521a2857283) = box12112_17_gram597_run0 :=
  box12112_17_gram597_run0_eq

private def box12112_17_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram597_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram597_left : Option (Grid 12) := box12112_17_gram597_leftRows.map Grid.ofRows
private theorem box12112_17_gram597_left_eq : splitChild? row12112Orientation.signs box12112_17_gram597_run0 0 0 2 3 (64011442426672) false = box12112_17_gram597_left := by decide +kernel

private def box12112_17_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram597_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram597_right : Option (Grid 12) := box12112_17_gram597_rightRows.map Grid.ofRows
private theorem box12112_17_gram597_right_eq : splitChild? row12112Orientation.signs box12112_17_gram597_run0 0 0 2 3 (64011442426672) true = box12112_17_gram597_right := by decide +kernel

private def box12112_17_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram597_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1b2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b372b1729172b36271327285b263b372b3627521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_17_gram598_run0 : Option (Grid 12) := box12112_17_gram598_run0Rows.map Grid.ofRows
private theorem box12112_17_gram598_run0_eq : (box12112_17_gram597_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1b2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b372b1729172b36271327285b263b372b3627521728572837183b263b372815275326532813251322130)) = box12112_17_gram598_run0 := by decide +kernel

private def box12112_17_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram598_run0.bind (run row12112Orientation.signs 3 0x51bab1a5a1b2))).map Grid.toRows)
private def box12112_17_gram598_run32 : Option (Grid 12) := box12112_17_gram598_run32Rows.map Grid.ofRows
private theorem box12112_17_gram598_run32_eq : (box12112_17_gram598_run0.bind (run row12112Orientation.signs 3 0x51bab1a5a1b2)) = box12112_17_gram598_run32 := by decide +kernel

private theorem box12112_17_gram598_run : box12112_17_gram597_left.bind (run row12112Orientation.signs 35 0x51bab1a5a1b2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b372b1729172b36271327285b263b372b3627521728572837183b263b372815275326532813251322130) = box12112_17_gram598_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a5a1b2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b372b1729172b36271327285b263b372b3627521728572837183b263b372815275326532813251322130 box12112_17_gram598_run0_eq (box12112_17_gram598_run32_eq)

def box12112_17_gram598 : Tree 12 := .close 35 0x51bab1a5a1b2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b372b1729172b36271327285b263b372b3627521728572837183b263b372815275326532813251322130
private theorem box12112_17_gram598_checked : box12112_17_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram598_run (by decide +kernel)

private def box12112_17_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram597_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285b563b263425353825182b372b172a1724391a2518231a721752142107285a1947283918371835183b263b3825382b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_17_gram599_run0 : Option (Grid 12) := box12112_17_gram599_run0Rows.map Grid.ofRows
private theorem box12112_17_gram599_run0_eq : (box12112_17_gram597_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285b563b263425353825182b372b172a1724391a2518231a721752142107285a1947283918371835183b263b3825382b37293628152753265328132513292712130)) = box12112_17_gram599_run0 := by decide +kernel

private def box12112_17_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram599_run0.bind (run row12112Orientation.signs 15 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285))).map Grid.toRows)
private def box12112_17_gram599_run32 : Option (Grid 12) := box12112_17_gram599_run32Rows.map Grid.ofRows
private theorem box12112_17_gram599_run32_eq : (box12112_17_gram599_run0.bind (run row12112Orientation.signs 15 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285)) = box12112_17_gram599_run32 := by decide +kernel

private theorem box12112_17_gram599_run : box12112_17_gram597_right.bind (run row12112Orientation.signs 47 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285b563b263425353825182b372b172a1724391a2518231a721752142107285a1947283918371835183b263b3825382b37293628152753265328132513292712130) = box12112_17_gram599_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285b563b263425353825182b372b172a1724391a2518231a721752142107285a1947283918371835183b263b3825382b37293628152753265328132513292712130 box12112_17_gram599_run0_eq (box12112_17_gram599_run32_eq)

def box12112_17_gram599 : Tree 12 := .close 47 0x21b7b1a4a194b263b3729172a152b4329271a941432151baa2b7b1a57285b563b263425353825182b372b172a1724391a2518231a721752142107285a1947283918371835183b263b3825382b37293628152753265328132513292712130
private theorem box12112_17_gram599_checked : box12112_17_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram599_run (by decide +kernel)

def box12112_17_gram597 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b3727521b1207285b263b063b37275217285b263752172857521a2857283 2 3 (64011442426672) box12112_17_gram598 box12112_17_gram599
private theorem box12112_17_gram597_checked : box12112_17_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram596_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram597_run box12112_17_gram597_left_eq box12112_17_gram597_right_eq box12112_17_gram598_checked box12112_17_gram599_checked

private def box12112_17_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram596_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_17_gram600_run0 : Option (Grid 12) := box12112_17_gram600_run0Rows.map Grid.ofRows
private theorem box12112_17_gram600_run0_eq : (box12112_17_gram596_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_17_gram600_run0 := by decide +kernel

private theorem box12112_17_gram600_run : box12112_17_gram596_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_17_gram600_run0 :=
  box12112_17_gram600_run0_eq

private def box12112_17_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram600_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram600_left : Option (Grid 12) := box12112_17_gram600_leftRows.map Grid.ofRows
private theorem box12112_17_gram600_left_eq : splitChild? row12112Orientation.signs box12112_17_gram600_run0 0 0 2 3 (64011442426672) false = box12112_17_gram600_left := by decide +kernel

private def box12112_17_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram600_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram600_right : Option (Grid 12) := box12112_17_gram600_rightRows.map Grid.ofRows
private theorem box12112_17_gram600_right_eq : splitChild? row12112Orientation.signs box12112_17_gram600_run0 0 0 2 3 (64011442426672) true = box12112_17_gram600_right := by decide +kernel

private def box12112_17_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram600_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b263b372b263b372b26392717285b165756372636532613251322130))).map Grid.toRows)
private def box12112_17_gram601_run0 : Option (Grid 12) := box12112_17_gram601_run0Rows.map Grid.ofRows
private theorem box12112_17_gram601_run0_eq : (box12112_17_gram600_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b263b372b263b372b26392717285b165756372636532613251322130)) = box12112_17_gram601_run0 := by decide +kernel

private theorem box12112_17_gram601_run : box12112_17_gram600_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b263b372b263b372b26392717285b165756372636532613251322130) = box12112_17_gram601_run0 :=
  box12112_17_gram601_run0_eq

private def box12112_17_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram601_run0 0 0 3 6 (75957669076354) false).map Grid.toRows)
private def box12112_17_gram601_left : Option (Grid 12) := box12112_17_gram601_leftRows.map Grid.ofRows
private theorem box12112_17_gram601_left_eq : splitChild? row12112Orientation.signs box12112_17_gram601_run0 0 0 3 6 (75957669076354) false = box12112_17_gram601_left := by decide +kernel

private def box12112_17_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram601_run0 0 0 3 6 (75957669076354) true).map Grid.toRows)
private def box12112_17_gram601_right : Option (Grid 12) := box12112_17_gram601_rightRows.map Grid.ofRows
private theorem box12112_17_gram601_right_eq : splitChild? row12112Orientation.signs box12112_17_gram601_run0 0 0 3 6 (75957669076354) true = box12112_17_gram601_right := by decide +kernel

private def box12112_17_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram601_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b5637563b2637263b372a152b132a2b1b321b1a57285a1947683b5637563b263726391626532b1326132))).map Grid.toRows)
private def box12112_17_gram602_run0 : Option (Grid 12) := box12112_17_gram602_run0Rows.map Grid.ofRows
private theorem box12112_17_gram602_run0_eq : (box12112_17_gram601_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b5637563b2637263b372a152b132a2b1b321b1a57285a1947683b5637563b263726391626532b1326132)) = box12112_17_gram602_run0 := by decide +kernel

private theorem box12112_17_gram602_run : box12112_17_gram601_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b5637563b2637263b372a152b132a2b1b321b1a57285a1947683b5637563b263726391626532b1326132) = box12112_17_gram602_run0 :=
  box12112_17_gram602_run0_eq

def box12112_17_gram602 : Tree 12 := .close 31 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b5637563b2637263b372a152b132a2b1b321b1a57285a1947683b5637563b263726391626532b1326132
private theorem box12112_17_gram602_checked : box12112_17_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram601_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram602_run (by decide +kernel)

private def box12112_17_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram601_right.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b2637263b372b36291626532b1326132))).map Grid.toRows)
private def box12112_17_gram603_run0 : Option (Grid 12) := box12112_17_gram603_run0Rows.map Grid.ofRows
private theorem box12112_17_gram603_run0_eq : (box12112_17_gram601_right.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b2637263b372b36291626532b1326132)) = box12112_17_gram603_run0 := by decide +kernel

private theorem box12112_17_gram603_run : box12112_17_gram601_right.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b2637263b372b36291626532b1326132) = box12112_17_gram603_run0 :=
  box12112_17_gram603_run0_eq

def box12112_17_gram603 : Tree 12 := .close 20 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b2637263b372b36291626532b1326132
private theorem box12112_17_gram603_checked : box12112_17_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram601_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram603_run (by decide +kernel)

def box12112_17_gram601 : Tree 12 := .split 21 0xb263b372b362b263b372b263b372b263b372b263b372b26392717285b165756372636532613251322130 3 6 (75957669076354) box12112_17_gram602 box12112_17_gram603
private theorem box12112_17_gram601_checked : box12112_17_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram600_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram601_run box12112_17_gram601_left_eq box12112_17_gram601_right_eq box12112_17_gram602_checked box12112_17_gram603_checked

private def box12112_17_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram600_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031728543917521b1607285728371837563b263b06393629162815281326132513292712130))).map Grid.toRows)
private def box12112_17_gram604_run0 : Option (Grid 12) := box12112_17_gram604_run0Rows.map Grid.ofRows
private theorem box12112_17_gram604_run0_eq : (box12112_17_gram600_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031728543917521b1607285728371837563b263b06393629162815281326132513292712130)) = box12112_17_gram604_run0 := by decide +kernel

private theorem box12112_17_gram604_run : box12112_17_gram600_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031728543917521b1607285728371837563b263b06393629162815281326132513292712130) = box12112_17_gram604_run0 :=
  box12112_17_gram604_run0_eq

private def box12112_17_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram604_run0 0 0 3 6 (75957669076354) false).map Grid.toRows)
private def box12112_17_gram604_left : Option (Grid 12) := box12112_17_gram604_leftRows.map Grid.ofRows
private theorem box12112_17_gram604_left_eq : splitChild? row12112Orientation.signs box12112_17_gram604_run0 0 0 3 6 (75957669076354) false = box12112_17_gram604_left := by decide +kernel

private def box12112_17_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram604_run0 0 0 3 6 (75957669076354) true).map Grid.toRows)
private def box12112_17_gram604_right : Option (Grid 12) := box12112_17_gram604_rightRows.map Grid.ofRows
private theorem box12112_17_gram604_right_eq : splitChild? row12112Orientation.signs box12112_17_gram604_run0 0 0 3 6 (75957669076354) true = box12112_17_gram604_right := by decide +kernel

private def box12112_17_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram604_left.bind (run row12112Orientation.signs 31 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b263b372b172b321b1a5a1947683b563b263b172916265326132))).map Grid.toRows)
private def box12112_17_gram605_run0 : Option (Grid 12) := box12112_17_gram605_run0Rows.map Grid.ofRows
private theorem box12112_17_gram605_run0_eq : (box12112_17_gram604_left.bind (run row12112Orientation.signs 31 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b263b372b172b321b1a5a1947683b563b263b172916265326132)) = box12112_17_gram605_run0 := by decide +kernel

private theorem box12112_17_gram605_run : box12112_17_gram604_left.bind (run row12112Orientation.signs 31 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b263b372b172b321b1a5a1947683b563b263b172916265326132) = box12112_17_gram605_run0 :=
  box12112_17_gram605_run0_eq

def box12112_17_gram605 : Tree 12 := .close 31 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a57285b5637563b263b372b172b321b1a5a1947683b563b263b172916265326132
private theorem box12112_17_gram605_checked : box12112_17_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram605_run (by decide +kernel)

private def box12112_17_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram604_right.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2b172a152b432a2b14391a2514251a941b32151bab1a57285b5637563b2637263b372b172b3629362a152a2b19271b1a57285a19476837183b5637563b2638163b372b172b362916265326132))).map Grid.toRows)
private def box12112_17_gram606_run0 : Option (Grid 12) := box12112_17_gram606_run0Rows.map Grid.ofRows
private theorem box12112_17_gram606_run0_eq : (box12112_17_gram604_right.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2b172a152b432a2b14391a2514251a941b32151bab1a57285b5637563b2637263b372b172b3629362a152a2b19271b1a57285a19476837183b5637563b2638163b372b172b362916265326132)) = box12112_17_gram606_run0 := by decide +kernel

private def box12112_17_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram606_run0.bind (run row12112Orientation.signs 9 0xb1a4a194a1b2b172a152b432a2b14391a251))).map Grid.toRows)
private def box12112_17_gram606_run32 : Option (Grid 12) := box12112_17_gram606_run32Rows.map Grid.ofRows
private theorem box12112_17_gram606_run32_eq : (box12112_17_gram606_run0.bind (run row12112Orientation.signs 9 0xb1a4a194a1b2b172a152b432a2b14391a251)) = box12112_17_gram606_run32 := by decide +kernel

private theorem box12112_17_gram606_run : box12112_17_gram604_right.bind (run row12112Orientation.signs 41 0xb1a4a194a1b2b172a152b432a2b14391a2514251a941b32151bab1a57285b5637563b2637263b372b172b3629362a152a2b19271b1a57285a19476837183b5637563b2638163b372b172b362916265326132) = box12112_17_gram606_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a4a194a1b2b172a152b432a2b14391a2514251a941b32151bab1a57285b5637563b2637263b372b172b3629362a152a2b19271b1a57285a19476837183b5637563b2638163b372b172b362916265326132 box12112_17_gram606_run0_eq (box12112_17_gram606_run32_eq)

def box12112_17_gram606 : Tree 12 := .close 41 0xb1a4a194a1b2b172a152b432a2b14391a2514251a941b32151bab1a57285b5637563b2637263b372b172b3629362a152a2b19271b1a57285a19476837183b5637563b2638163b372b172b362916265326132
private theorem box12112_17_gram606_checked : box12112_17_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram606_run (by decide +kernel)

def box12112_17_gram604 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031728543917521b1607285728371837563b263b06393629162815281326132513292712130 3 6 (75957669076354) box12112_17_gram605 box12112_17_gram606
private theorem box12112_17_gram604_checked : box12112_17_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram600_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram604_run box12112_17_gram604_left_eq box12112_17_gram604_right_eq box12112_17_gram605_checked box12112_17_gram606_checked

def box12112_17_gram600 : Tree 12 := .split 1 0x7285 2 3 (64011442426672) box12112_17_gram601 box12112_17_gram604
private theorem box12112_17_gram600_checked : box12112_17_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram600_run box12112_17_gram600_left_eq box12112_17_gram600_right_eq box12112_17_gram601_checked box12112_17_gram604_checked

def box12112_17_gram596 : Tree 12 := .split 7 0x7263513251207683506365326032 2 8 (-137985745758452) box12112_17_gram597 box12112_17_gram600
private theorem box12112_17_gram596_checked : box12112_17_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram596_run box12112_17_gram596_left_eq box12112_17_gram596_right_eq box12112_17_gram597_checked box12112_17_gram600_checked

private def box12112_17_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram595_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_17_gram607_run0 : Option (Grid 12) := box12112_17_gram607_run0Rows.map Grid.ofRows
private theorem box12112_17_gram607_run0_eq : (box12112_17_gram595_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_17_gram607_run0 := by decide +kernel

private theorem box12112_17_gram607_run : box12112_17_gram595_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_17_gram607_run0 :=
  box12112_17_gram607_run0_eq

private def box12112_17_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram607_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram607_left : Option (Grid 12) := box12112_17_gram607_leftRows.map Grid.ofRows
private theorem box12112_17_gram607_left_eq : splitChild? row12112Orientation.signs box12112_17_gram607_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram607_left := by decide +kernel

private def box12112_17_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram607_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram607_right : Option (Grid 12) := box12112_17_gram607_rightRows.map Grid.ofRows
private theorem box12112_17_gram607_right_eq : splitChild? row12112Orientation.signs box12112_17_gram607_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram607_right := by decide +kernel

private def box12112_17_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram607_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b36272857283b263))).map Grid.toRows)
private def box12112_17_gram608_run0 : Option (Grid 12) := box12112_17_gram608_run0Rows.map Grid.ofRows
private theorem box12112_17_gram608_run0_eq : (box12112_17_gram607_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b36272857283b263)) = box12112_17_gram608_run0 := by decide +kernel

private theorem box12112_17_gram608_run : box12112_17_gram607_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b36272857283b263) = box12112_17_gram608_run0 :=
  box12112_17_gram608_run0_eq

private def box12112_17_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram608_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram608_left : Option (Grid 12) := box12112_17_gram608_leftRows.map Grid.ofRows
private theorem box12112_17_gram608_left_eq : splitChild? row12112Orientation.signs box12112_17_gram608_run0 0 0 2 3 (64011442426672) false = box12112_17_gram608_left := by decide +kernel

private def box12112_17_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram608_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram608_right : Option (Grid 12) := box12112_17_gram608_rightRows.map Grid.ofRows
private theorem box12112_17_gram608_right_eq : splitChild? row12112Orientation.signs box12112_17_gram608_run0 0 0 2 3 (64011442426672) true = box12112_17_gram608_right := by decide +kernel

private def box12112_17_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram608_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8a3b7a8b5728572b3b583b873b5637563b26376b2b372b362a152a251a7b8a2b8a8b57285a19472b3b873b563b263b372b3629162753265326132513292712130))).map Grid.toRows)
private def box12112_17_gram609_run0 : Option (Grid 12) := box12112_17_gram609_run0Rows.map Grid.ofRows
private theorem box12112_17_gram609_run0_eq : (box12112_17_gram608_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8a3b7a8b5728572b3b583b873b5637563b26376b2b372b362a152a251a7b8a2b8a8b57285a19472b3b873b563b263b372b3629162753265326132513292712130)) = box12112_17_gram609_run0 := by decide +kernel

private def box12112_17_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram609_run0.bind (run row12112Orientation.signs 13 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8))).map Grid.toRows)
private def box12112_17_gram609_run32 : Option (Grid 12) := box12112_17_gram609_run32Rows.map Grid.ofRows
private theorem box12112_17_gram609_run32_eq : (box12112_17_gram609_run0.bind (run row12112Orientation.signs 13 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8)) = box12112_17_gram609_run32 := by decide +kernel

private theorem box12112_17_gram609_run : box12112_17_gram608_left.bind (run row12112Orientation.signs 45 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8a3b7a8b5728572b3b583b873b5637563b26376b2b372b362a152a251a7b8a2b8a8b57285a19472b3b873b563b263b372b3629162753265326132513292712130) = box12112_17_gram609_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8a3b7a8b5728572b3b583b873b5637563b26376b2b372b362a152a251a7b8a2b8a8b57285a19472b3b873b563b263b372b3629162753265326132513292712130 box12112_17_gram609_run0_eq (box12112_17_gram609_run32_eq)

def box12112_17_gram609 : Tree 12 := .close 45 0xb1a5a194b5a3b372b1729172b53271325132a321a3b853b8a2b8a3b7a8b5728572b3b583b873b5637563b26376b2b372b362a152a251a7b8a2b8a8b57285a19472b3b873b563b263b372b3629162753265326132513292712130
private theorem box12112_17_gram609_checked : box12112_17_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram608_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram609_run (by decide +kernel)

private def box12112_17_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram608_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172b432a94143217285b26342535382b372a1724391a251823142107285a19475837283718351837563b2635382936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_17_gram610_run0 : Option (Grid 12) := box12112_17_gram610_run0Rows.map Grid.ofRows
private theorem box12112_17_gram610_run0_eq : (box12112_17_gram608_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172b432a94143217285b26342535382b372a1724391a251823142107285a19475837283718351837563b2635382936291628152653281326132513292712130)) = box12112_17_gram610_run0 := by decide +kernel

private def box12112_17_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram610_run0.bind (run row12112Orientation.signs 3 0xb1a4a194b172))).map Grid.toRows)
private def box12112_17_gram610_run32 : Option (Grid 12) := box12112_17_gram610_run32Rows.map Grid.ofRows
private theorem box12112_17_gram610_run32_eq : (box12112_17_gram610_run0.bind (run row12112Orientation.signs 3 0xb1a4a194b172)) = box12112_17_gram610_run32 := by decide +kernel

private theorem box12112_17_gram610_run : box12112_17_gram608_right.bind (run row12112Orientation.signs 35 0xb1a4a194b1729172b432a94143217285b26342535382b372a1724391a251823142107285a19475837283718351837563b2635382936291628152653281326132513292712130) = box12112_17_gram610_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a194b1729172b432a94143217285b26342535382b372a1724391a251823142107285a19475837283718351837563b2635382936291628152653281326132513292712130 box12112_17_gram610_run0_eq (box12112_17_gram610_run32_eq)

def box12112_17_gram610 : Tree 12 := .close 35 0xb1a4a194b1729172b432a94143217285b26342535382b372a1724391a251823142107285a19475837283718351837563b2635382936291628152653281326132513292712130
private theorem box12112_17_gram610_checked : box12112_17_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram610_run (by decide +kernel)

def box12112_17_gram608 : Tree 12 := .split 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b36272857283b263 2 3 (64011442426672) box12112_17_gram609 box12112_17_gram610
private theorem box12112_17_gram608_checked : box12112_17_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram607_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram608_run box12112_17_gram608_left_eq box12112_17_gram608_right_eq box12112_17_gram609_checked box12112_17_gram610_checked

private def box12112_17_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram607_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_17_gram611_run0 : Option (Grid 12) := box12112_17_gram611_run0Rows.map Grid.ofRows
private theorem box12112_17_gram611_run0_eq : (box12112_17_gram607_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b3727285b263)) = box12112_17_gram611_run0 := by decide +kernel

private theorem box12112_17_gram611_run : box12112_17_gram607_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b3727285b263) = box12112_17_gram611_run0 :=
  box12112_17_gram611_run0_eq

private def box12112_17_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram611_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram611_left : Option (Grid 12) := box12112_17_gram611_leftRows.map Grid.ofRows
private theorem box12112_17_gram611_left_eq : splitChild? row12112Orientation.signs box12112_17_gram611_run0 0 0 2 3 (64011442426672) false = box12112_17_gram611_left := by decide +kernel

private def box12112_17_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram611_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram611_right : Option (Grid 12) := box12112_17_gram611_rightRows.map Grid.ofRows
private theorem box12112_17_gram611_right_eq : splitChild? row12112Orientation.signs box12112_17_gram611_run0 0 0 2 3 (64011442426672) true = box12112_17_gram611_right := by decide +kernel

private def box12112_17_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram611_left.bind (run row12112Orientation.signs 22 0x51bab1a5a194b583b873b372b1729172b362a152b53271325132a2b8a8b572b3b873b563b263b372b3622130))).map Grid.toRows)
private def box12112_17_gram612_run0 : Option (Grid 12) := box12112_17_gram612_run0Rows.map Grid.ofRows
private theorem box12112_17_gram612_run0_eq : (box12112_17_gram611_left.bind (run row12112Orientation.signs 22 0x51bab1a5a194b583b873b372b1729172b362a152b53271325132a2b8a8b572b3b873b563b263b372b3622130)) = box12112_17_gram612_run0 := by decide +kernel

private theorem box12112_17_gram612_run : box12112_17_gram611_left.bind (run row12112Orientation.signs 22 0x51bab1a5a194b583b873b372b1729172b362a152b53271325132a2b8a8b572b3b873b563b263b372b3622130) = box12112_17_gram612_run0 :=
  box12112_17_gram612_run0_eq

def box12112_17_gram612 : Tree 12 := .close 22 0x51bab1a5a194b583b873b372b1729172b362a152b53271325132a2b8a8b572b3b873b563b263b372b3622130
private theorem box12112_17_gram612_checked : box12112_17_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram612_run (by decide +kernel)

private def box12112_17_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram611_right.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1a721728572b3b263b372b172b362b1327521728572b3b263b372b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130))).map Grid.toRows)
private def box12112_17_gram613_run0 : Option (Grid 12) := box12112_17_gram613_run0Rows.map Grid.ofRows
private theorem box12112_17_gram613_run0_eq : (box12112_17_gram611_right.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1a721728572b3b263b372b172b362b1327521728572b3b263b372b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130)) = box12112_17_gram613_run0 := by decide +kernel

private def box12112_17_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram613_run0.bind (run row12112Orientation.signs 17 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1))).map Grid.toRows)
private def box12112_17_gram613_run32 : Option (Grid 12) := box12112_17_gram613_run32Rows.map Grid.ofRows
private theorem box12112_17_gram613_run32_eq : (box12112_17_gram613_run0.bind (run row12112Orientation.signs 17 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1)) = box12112_17_gram613_run32 := by decide +kernel

private theorem box12112_17_gram613_run : box12112_17_gram611_right.bind (run row12112Orientation.signs 49 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1a721728572b3b263b372b172b362b1327521728572b3b263b372b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130) = box12112_17_gram613_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1a721728572b3b263b372b172b362b1327521728572b3b263b372b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130 box12112_17_gram613_run0_eq (box12112_17_gram613_run32_eq)

def box12112_17_gram613 : Tree 12 := .close 49 0x32b6b285b5a3b372a321a3b8a2b8a3b7a8b572b3b873b563b263b372b362a152a2b1a721728572b3b263b372b172b362b1327521728572b3b263b372b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130
private theorem box12112_17_gram613_checked : box12112_17_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram613_run (by decide +kernel)

def box12112_17_gram611 : Tree 12 := .split 9 0xb263b372b263b372b362b263b3727285b263 2 3 (64011442426672) box12112_17_gram612 box12112_17_gram613
private theorem box12112_17_gram611_checked : box12112_17_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram607_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram611_run box12112_17_gram611_left_eq box12112_17_gram611_right_eq box12112_17_gram612_checked box12112_17_gram613_checked

def box12112_17_gram607 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-137985745758452) box12112_17_gram608 box12112_17_gram611
private theorem box12112_17_gram607_checked : box12112_17_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram607_run box12112_17_gram607_left_eq box12112_17_gram607_right_eq box12112_17_gram608_checked box12112_17_gram611_checked

def box12112_17_gram595 : Tree 12 := .split 1 0x2130 3 6 (87880863369495) box12112_17_gram596 box12112_17_gram607
private theorem box12112_17_gram595_checked : box12112_17_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram587_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram595_run box12112_17_gram595_left_eq box12112_17_gram595_right_eq box12112_17_gram596_checked box12112_17_gram607_checked

def box12112_17_gram587 : Tree 12 := .split 1 0x6582 2 3 (50265621013678) box12112_17_gram588 box12112_17_gram595
theorem box12112_17_gram587_checked : box12112_17_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram575_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram587_run box12112_17_gram587_left_eq box12112_17_gram587_right_eq box12112_17_gram588_checked box12112_17_gram595_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
