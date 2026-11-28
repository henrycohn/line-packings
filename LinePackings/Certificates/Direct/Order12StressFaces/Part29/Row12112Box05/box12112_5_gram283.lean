module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram282_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_5_gram283_run0 : Option (Grid 12) := box12112_5_gram283_run0Rows.map Grid.ofRows
private theorem box12112_5_gram283_run0_eq : (box12112_5_gram282_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_5_gram283_run0 := by decide +kernel

private theorem box12112_5_gram283_run : box12112_5_gram282_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_5_gram283_run0 :=
  box12112_5_gram283_run0_eq

private def box12112_5_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram283_run0 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram283_left : Option (Grid 12) := box12112_5_gram283_leftRows.map Grid.ofRows
private theorem box12112_5_gram283_left_eq : splitChild? row12112Orientation.signs box12112_5_gram283_run0 0 0 2 3 (46871255693952) false = box12112_5_gram283_left := by decide +kernel

private def box12112_5_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram283_run0 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram283_right : Option (Grid 12) := box12112_5_gram283_rightRows.map Grid.ofRows
private theorem box12112_5_gram283_right_eq : splitChild? row12112Orientation.signs box12112_5_gram283_run0 0 0 2 3 (46871255693952) true = box12112_5_gram283_right := by decide +kernel

private def box12112_5_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram283_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_5_gram284_run0 : Option (Grid 12) := box12112_5_gram284_run0Rows.map Grid.ofRows
private theorem box12112_5_gram284_run0_eq : (box12112_5_gram283_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_5_gram284_run0 := by decide +kernel

private theorem box12112_5_gram284_run : box12112_5_gram283_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_5_gram284_run0 :=
  box12112_5_gram284_run0_eq

private def box12112_5_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram284_run0 0 0 3 6 (35635783033026) false).map Grid.toRows)
private def box12112_5_gram284_left : Option (Grid 12) := box12112_5_gram284_leftRows.map Grid.ofRows
private theorem box12112_5_gram284_left_eq : splitChild? row12112Orientation.signs box12112_5_gram284_run0 0 0 3 6 (35635783033026) false = box12112_5_gram284_left := by decide +kernel

private def box12112_5_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram284_run0 0 0 3 6 (35635783033026) true).map Grid.toRows)
private def box12112_5_gram284_right : Option (Grid 12) := box12112_5_gram284_rightRows.map Grid.ofRows
private theorem box12112_5_gram284_right_eq : splitChild? row12112Orientation.signs box12112_5_gram284_run0 0 0 3 6 (35635783033026) true = box12112_5_gram284_right := by decide +kernel

private def box12112_5_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram284_left.bind (run row12112Orientation.signs 4 0xb263516265326132))).map Grid.toRows)
private def box12112_5_gram285_run0 : Option (Grid 12) := box12112_5_gram285_run0Rows.map Grid.ofRows
private theorem box12112_5_gram285_run0_eq : (box12112_5_gram284_left.bind (run row12112Orientation.signs 4 0xb263516265326132)) = box12112_5_gram285_run0 := by decide +kernel

private theorem box12112_5_gram285_run : box12112_5_gram284_left.bind (run row12112Orientation.signs 4 0xb263516265326132) = box12112_5_gram285_run0 :=
  box12112_5_gram285_run0_eq

private def box12112_5_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram285_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram285_left : Option (Grid 12) := box12112_5_gram285_leftRows.map Grid.ofRows
private theorem box12112_5_gram285_left_eq : splitChild? row12112Orientation.signs box12112_5_gram285_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram285_left := by decide +kernel

private def box12112_5_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram285_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram285_right : Option (Grid 12) := box12112_5_gram285_rightRows.map Grid.ofRows
private theorem box12112_5_gram285_right_eq : splitChild? row12112Orientation.signs box12112_5_gram285_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram285_right := by decide +kernel

private def box12112_5_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram285_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram286_run0 : Option (Grid 12) := box12112_5_gram286_run0Rows.map Grid.ofRows
private theorem box12112_5_gram286_run0_eq : (box12112_5_gram285_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram286_run0 := by decide +kernel

private theorem box12112_5_gram286_run : box12112_5_gram285_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram286_run0 :=
  box12112_5_gram286_run0_eq

def box12112_5_gram286 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram286_checked : box12112_5_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram286_run (by decide +kernel)

private def box12112_5_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram285_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_5_gram287_run0 : Option (Grid 12) := box12112_5_gram287_run0Rows.map Grid.ofRows
private theorem box12112_5_gram287_run0_eq : (box12112_5_gram285_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_5_gram287_run0 := by decide +kernel

private theorem box12112_5_gram287_run : box12112_5_gram285_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_5_gram287_run0 :=
  box12112_5_gram287_run0_eq

private def box12112_5_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram287_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram287_left : Option (Grid 12) := box12112_5_gram287_leftRows.map Grid.ofRows
private theorem box12112_5_gram287_left_eq : splitChild? row12112Orientation.signs box12112_5_gram287_run0 0 0 2 3 (31580955395950) false = box12112_5_gram287_left := by decide +kernel

private def box12112_5_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram287_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram287_right : Option (Grid 12) := box12112_5_gram287_rightRows.map Grid.ofRows
private theorem box12112_5_gram287_right_eq : splitChild? row12112Orientation.signs box12112_5_gram287_run0 0 0 2 3 (31580955395950) true = box12112_5_gram287_right := by decide +kernel

private def box12112_5_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram287_left.bind (run row12112Orientation.signs 28 0xb263b3727532a8b5b873b563b263b3727285b263b372b263b37275327285b165b563b263b3727532421072857283b2635163753265322130))).map Grid.toRows)
private def box12112_5_gram288_run0 : Option (Grid 12) := box12112_5_gram288_run0Rows.map Grid.ofRows
private theorem box12112_5_gram288_run0_eq : (box12112_5_gram287_left.bind (run row12112Orientation.signs 28 0xb263b3727532a8b5b873b563b263b3727285b263b372b263b37275327285b165b563b263b3727532421072857283b2635163753265322130)) = box12112_5_gram288_run0 := by decide +kernel

private theorem box12112_5_gram288_run : box12112_5_gram287_left.bind (run row12112Orientation.signs 28 0xb263b3727532a8b5b873b563b263b3727285b263b372b263b37275327285b165b563b263b3727532421072857283b2635163753265322130) = box12112_5_gram288_run0 :=
  box12112_5_gram288_run0_eq

private def box12112_5_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram288_run0 0 0 3 6 (23545753902577) false).map Grid.toRows)
private def box12112_5_gram288_left : Option (Grid 12) := box12112_5_gram288_leftRows.map Grid.ofRows
private theorem box12112_5_gram288_left_eq : splitChild? row12112Orientation.signs box12112_5_gram288_run0 0 0 3 6 (23545753902577) false = box12112_5_gram288_left := by decide +kernel

private def box12112_5_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram288_run0 0 0 3 6 (23545753902577) true).map Grid.toRows)
private def box12112_5_gram288_right : Option (Grid 12) := box12112_5_gram288_rightRows.map Grid.ofRows
private theorem box12112_5_gram288_right_eq : splitChild? row12112Orientation.signs box12112_5_gram288_run0 0 0 3 6 (23545753902577) true = box12112_5_gram288_right := by decide +kernel

private def box12112_5_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram288_left.bind (run row12112Orientation.signs 17 0xb1a4a154b45354bab4324310b132403143b2b372425154bab563b263516365326132))).map Grid.toRows)
private def box12112_5_gram289_run0 : Option (Grid 12) := box12112_5_gram289_run0Rows.map Grid.ofRows
private theorem box12112_5_gram289_run0_eq : (box12112_5_gram288_left.bind (run row12112Orientation.signs 17 0xb1a4a154b45354bab4324310b132403143b2b372425154bab563b263516365326132)) = box12112_5_gram289_run0 := by decide +kernel

private theorem box12112_5_gram289_run : box12112_5_gram288_left.bind (run row12112Orientation.signs 17 0xb1a4a154b45354bab4324310b132403143b2b372425154bab563b263516365326132) = box12112_5_gram289_run0 :=
  box12112_5_gram289_run0_eq

def box12112_5_gram289 : Tree 12 := .close 17 0xb1a4a154b45354bab4324310b132403143b2b372425154bab563b263516365326132
private theorem box12112_5_gram289_checked : box12112_5_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram289_run (by decide +kernel)

private def box12112_5_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram288_right.bind (run row12112Orientation.signs 29 0x51baa1b2a132a341b1a5a253a3b243b2b372a172b132425154baa3b5a285b563b263a7b2b372a3b7a8b5a7b5a285b563b2635163b37265326132))).map Grid.toRows)
private def box12112_5_gram290_run0 : Option (Grid 12) := box12112_5_gram290_run0Rows.map Grid.ofRows
private theorem box12112_5_gram290_run0_eq : (box12112_5_gram288_right.bind (run row12112Orientation.signs 29 0x51baa1b2a132a341b1a5a253a3b243b2b372a172b132425154baa3b5a285b563b263a7b2b372a3b7a8b5a7b5a285b563b2635163b37265326132)) = box12112_5_gram290_run0 := by decide +kernel

private theorem box12112_5_gram290_run : box12112_5_gram288_right.bind (run row12112Orientation.signs 29 0x51baa1b2a132a341b1a5a253a3b243b2b372a172b132425154baa3b5a285b563b263a7b2b372a3b7a8b5a7b5a285b563b2635163b37265326132) = box12112_5_gram290_run0 :=
  box12112_5_gram290_run0_eq

def box12112_5_gram290 : Tree 12 := .close 29 0x51baa1b2a132a341b1a5a253a3b243b2b372a172b132425154baa3b5a285b563b263a7b2b372a3b7a8b5a7b5a285b563b2635163b37265326132
private theorem box12112_5_gram290_checked : box12112_5_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram290_run (by decide +kernel)

def box12112_5_gram288 : Tree 12 := .split 28 0xb263b3727532a8b5b873b563b263b3727285b263b372b263b37275327285b165b563b263b3727532421072857283b2635163753265322130 3 6 (23545753902577) box12112_5_gram289 box12112_5_gram290
private theorem box12112_5_gram288_checked : box12112_5_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram288_run box12112_5_gram288_left_eq box12112_5_gram288_right_eq box12112_5_gram289_checked box12112_5_gram290_checked

private def box12112_5_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram287_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b172a1527132a2b1a941b321b1a57285b563b263b372b172a172a251b263b372a1727532713272857532a2517285a194728391837563b2639362b1627632653281326132513292712130))).map Grid.toRows)
private def box12112_5_gram291_run0 : Option (Grid 12) := box12112_5_gram291_run0Rows.map Grid.ofRows
private theorem box12112_5_gram291_run0_eq : (box12112_5_gram287_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b172a1527132a2b1a941b321b1a57285b563b263b372b172a172a251b263b372a1727532713272857532a2517285a194728391837563b2639362b1627632653281326132513292712130)) = box12112_5_gram291_run0 := by decide +kernel

private def box12112_5_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram291_run0.bind (run row12112Orientation.signs 11 0xb1a5a194b583b873b563b372b172a1527132a2b1a941))).map Grid.toRows)
private def box12112_5_gram291_run32 : Option (Grid 12) := box12112_5_gram291_run32Rows.map Grid.ofRows
private theorem box12112_5_gram291_run32_eq : (box12112_5_gram291_run0.bind (run row12112Orientation.signs 11 0xb1a5a194b583b873b563b372b172a1527132a2b1a941)) = box12112_5_gram291_run32 := by decide +kernel

private theorem box12112_5_gram291_run : box12112_5_gram287_right.bind (run row12112Orientation.signs 43 0xb1a5a194b583b873b563b372b172a1527132a2b1a941b321b1a57285b563b263b372b172a172a251b263b372a1727532713272857532a2517285a194728391837563b2639362b1627632653281326132513292712130) = box12112_5_gram291_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a5a194b583b873b563b372b172a1527132a2b1a941b321b1a57285b563b263b372b172a172a251b263b372a1727532713272857532a2517285a194728391837563b2639362b1627632653281326132513292712130 box12112_5_gram291_run0_eq (box12112_5_gram291_run32_eq)

def box12112_5_gram291 : Tree 12 := .close 43 0xb1a5a194b583b873b563b372b172a1527132a2b1a941b321b1a57285b563b263b372b172a172a251b263b372a1727532713272857532a2517285a194728391837563b2639362b1627632653281326132513292712130
private theorem box12112_5_gram291_checked : box12112_5_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram291_run (by decide +kernel)

def box12112_5_gram287 : Tree 12 := .split 4 0x7285756376838632 2 3 (31580955395950) box12112_5_gram288 box12112_5_gram291
private theorem box12112_5_gram287_checked : box12112_5_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram287_run box12112_5_gram287_left_eq box12112_5_gram287_right_eq box12112_5_gram288_checked box12112_5_gram291_checked

def box12112_5_gram285 : Tree 12 := .split 4 0xb263516265326132 2 8 (-181320498889142) box12112_5_gram286 box12112_5_gram287
private theorem box12112_5_gram285_checked : box12112_5_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram285_run box12112_5_gram285_left_eq box12112_5_gram285_right_eq box12112_5_gram286_checked box12112_5_gram287_checked

private def box12112_5_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram284_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_5_gram292_run0 : Option (Grid 12) := box12112_5_gram292_run0Rows.map Grid.ofRows
private theorem box12112_5_gram292_run0_eq : (box12112_5_gram284_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_5_gram292_run0 := by decide +kernel

private theorem box12112_5_gram292_run : box12112_5_gram284_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_5_gram292_run0 :=
  box12112_5_gram292_run0_eq

private def box12112_5_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram292_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram292_left : Option (Grid 12) := box12112_5_gram292_leftRows.map Grid.ofRows
private theorem box12112_5_gram292_left_eq : splitChild? row12112Orientation.signs box12112_5_gram292_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram292_left := by decide +kernel

private def box12112_5_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram292_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram292_right : Option (Grid 12) := box12112_5_gram292_rightRows.map Grid.ofRows
private theorem box12112_5_gram292_right_eq : splitChild? row12112Orientation.signs box12112_5_gram292_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram292_right := by decide +kernel

private def box12112_5_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram292_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram293_run0 : Option (Grid 12) := box12112_5_gram293_run0Rows.map Grid.ofRows
private theorem box12112_5_gram293_run0_eq : (box12112_5_gram292_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram293_run0 := by decide +kernel

private theorem box12112_5_gram293_run : box12112_5_gram292_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram293_run0 :=
  box12112_5_gram293_run0_eq

def box12112_5_gram293 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram293_checked : box12112_5_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram293_run (by decide +kernel)

private def box12112_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram292_right.bind (run row12112Orientation.signs 21 0x7285b263b3727532b263b372b263b3727285b263b37275327285b173b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_5_gram294_run0 : Option (Grid 12) := box12112_5_gram294_run0Rows.map Grid.ofRows
private theorem box12112_5_gram294_run0_eq : (box12112_5_gram292_right.bind (run row12112Orientation.signs 21 0x7285b263b3727532b263b372b263b3727285b263b37275327285b173b263b37275327285b26375327285)) = box12112_5_gram294_run0 := by decide +kernel

private theorem box12112_5_gram294_run : box12112_5_gram292_right.bind (run row12112Orientation.signs 21 0x7285b263b3727532b263b372b263b3727285b263b37275327285b173b263b37275327285b26375327285) = box12112_5_gram294_run0 :=
  box12112_5_gram294_run0_eq

private def box12112_5_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram294_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram294_left : Option (Grid 12) := box12112_5_gram294_leftRows.map Grid.ofRows
private theorem box12112_5_gram294_left_eq : splitChild? row12112Orientation.signs box12112_5_gram294_run0 0 0 2 3 (31580955395950) false = box12112_5_gram294_left := by decide +kernel

private def box12112_5_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram294_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram294_right : Option (Grid 12) := box12112_5_gram294_rightRows.map Grid.ofRows
private theorem box12112_5_gram294_right_eq : splitChild? row12112Orientation.signs box12112_5_gram294_run0 0 0 2 3 (31580955395950) true = box12112_5_gram294_right := by decide +kernel

private def box12112_5_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram294_left.bind (run row12112Orientation.signs 30 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263b3727532421072857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_5_gram295_run0 : Option (Grid 12) := box12112_5_gram295_run0Rows.map Grid.ofRows
private theorem box12112_5_gram295_run0_eq : (box12112_5_gram294_left.bind (run row12112Orientation.signs 30 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263b3727532421072857283b263b3727532653251322130)) = box12112_5_gram295_run0 := by decide +kernel

private theorem box12112_5_gram295_run : box12112_5_gram294_left.bind (run row12112Orientation.signs 30 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263b3727532421072857283b263b3727532653251322130) = box12112_5_gram295_run0 :=
  box12112_5_gram295_run0_eq

private def box12112_5_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram295_run0 0 0 3 6 (47725812163475) false).map Grid.toRows)
private def box12112_5_gram295_left : Option (Grid 12) := box12112_5_gram295_leftRows.map Grid.ofRows
private theorem box12112_5_gram295_left_eq : splitChild? row12112Orientation.signs box12112_5_gram295_run0 0 0 3 6 (47725812163475) false = box12112_5_gram295_left := by decide +kernel

private def box12112_5_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram295_run0 0 0 3 6 (47725812163475) true).map Grid.toRows)
private def box12112_5_gram295_right : Option (Grid 12) := box12112_5_gram295_rightRows.map Grid.ofRows
private theorem box12112_5_gram295_right_eq : splitChild? row12112Orientation.signs box12112_5_gram295_run0 0 0 3 6 (47725812163475) true = box12112_5_gram295_right := by decide +kernel

private def box12112_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram295_left.bind (run row12112Orientation.signs 32 0x41bab1a4a1b2b432b132a132a2314310b1a5b563b263a3b2b372a1724031a28572857563b263a253a7b276b2a3b243b2b372425154baa3b7a8b5a7b57285a365b5637563b2635163b37265326132a721))).map Grid.toRows)
private def box12112_5_gram296_run0 : Option (Grid 12) := box12112_5_gram296_run0Rows.map Grid.ofRows
private theorem box12112_5_gram296_run0_eq : (box12112_5_gram295_left.bind (run row12112Orientation.signs 32 0x41bab1a4a1b2b432b132a132a2314310b1a5b563b263a3b2b372a1724031a28572857563b263a253a7b276b2a3b243b2b372425154baa3b7a8b5a7b57285a365b5637563b2635163b37265326132a721)) = box12112_5_gram296_run0 := by decide +kernel

private def box12112_5_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram296_run0.bind (run row12112Orientation.signs 8 0x41bab1a4a1b2b432b132a132a2314310))).map Grid.toRows)
private def box12112_5_gram296_run32 : Option (Grid 12) := box12112_5_gram296_run32Rows.map Grid.ofRows
private theorem box12112_5_gram296_run32_eq : (box12112_5_gram296_run0.bind (run row12112Orientation.signs 8 0x41bab1a4a1b2b432b132a132a2314310)) = box12112_5_gram296_run32 := by decide +kernel

private theorem box12112_5_gram296_run : box12112_5_gram295_left.bind (run row12112Orientation.signs 40 0x41bab1a4a1b2b432b132a132a2314310b1a5b563b263a3b2b372a1724031a28572857563b263a253a7b276b2a3b243b2b372425154baa3b7a8b5a7b57285a365b5637563b2635163b37265326132a721) = box12112_5_gram296_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x41bab1a4a1b2b432b132a132a2314310b1a5b563b263a3b2b372a1724031a28572857563b263a253a7b276b2a3b243b2b372425154baa3b7a8b5a7b57285a365b5637563b2635163b37265326132a721 box12112_5_gram296_run0_eq (box12112_5_gram296_run32_eq)

def box12112_5_gram296 : Tree 12 := .close 40 0x41bab1a4a1b2b432b132a132a2314310b1a5b563b263a3b2b372a1724031a28572857563b263a253a7b276b2a3b243b2b372425154baa3b7a8b5a7b57285a365b5637563b2635163b37265326132a721
private theorem box12112_5_gram296_checked : box12112_5_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram296_run (by decide +kernel)

private def box12112_5_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram295_right.bind (run row12112Orientation.signs 27 0x51bab1a5b5635163b132a132a120a3b8a2b8a0b85386a8b5a08586b380b3b873b563b263b06350638653b372b362b062653261326032))).map Grid.toRows)
private def box12112_5_gram297_run0 : Option (Grid 12) := box12112_5_gram297_run0Rows.map Grid.ofRows
private theorem box12112_5_gram297_run0_eq : (box12112_5_gram295_right.bind (run row12112Orientation.signs 27 0x51bab1a5b5635163b132a132a120a3b8a2b8a0b85386a8b5a08586b380b3b873b563b263b06350638653b372b362b062653261326032)) = box12112_5_gram297_run0 := by decide +kernel

private theorem box12112_5_gram297_run : box12112_5_gram295_right.bind (run row12112Orientation.signs 27 0x51bab1a5b5635163b132a132a120a3b8a2b8a0b85386a8b5a08586b380b3b873b563b263b06350638653b372b362b062653261326032) = box12112_5_gram297_run0 :=
  box12112_5_gram297_run0_eq

def box12112_5_gram297 : Tree 12 := .close 27 0x51bab1a5b5635163b132a132a120a3b8a2b8a0b85386a8b5a08586b380b3b873b563b263b06350638653b372b362b062653261326032
private theorem box12112_5_gram297_checked : box12112_5_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram297_run (by decide +kernel)

def box12112_5_gram295 : Tree 12 := .split 30 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263b3727532421072857283b263b3727532653251322130 3 6 (47725812163475) box12112_5_gram296 box12112_5_gram297
private theorem box12112_5_gram295_checked : box12112_5_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram295_run box12112_5_gram295_left_eq box12112_5_gram295_right_eq box12112_5_gram296_checked box12112_5_gram297_checked

private def box12112_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram294_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_5_gram298_run0 : Option (Grid 12) := box12112_5_gram298_run0Rows.map Grid.ofRows
private theorem box12112_5_gram298_run0_eq : (box12112_5_gram294_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130)) = box12112_5_gram298_run0 := by decide +kernel

private def box12112_5_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram298_run0.bind (run row12112Orientation.signs 5 0x51bab1a5a194b563b372))).map Grid.toRows)
private def box12112_5_gram298_run32 : Option (Grid 12) := box12112_5_gram298_run32Rows.map Grid.ofRows
private theorem box12112_5_gram298_run32_eq : (box12112_5_gram298_run0.bind (run row12112Orientation.signs 5 0x51bab1a5a194b563b372)) = box12112_5_gram298_run32 := by decide +kernel

private theorem box12112_5_gram298_run : box12112_5_gram294_right.bind (run row12112Orientation.signs 37 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130) = box12112_5_gram298_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130 box12112_5_gram298_run0_eq (box12112_5_gram298_run32_eq)

def box12112_5_gram298 : Tree 12 := .close 37 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130
private theorem box12112_5_gram298_checked : box12112_5_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram298_run (by decide +kernel)

def box12112_5_gram294 : Tree 12 := .split 21 0x7285b263b3727532b263b372b263b3727285b263b37275327285b173b263b37275327285b26375327285 2 3 (31580955395950) box12112_5_gram295 box12112_5_gram298
private theorem box12112_5_gram294_checked : box12112_5_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram294_run box12112_5_gram294_left_eq box12112_5_gram294_right_eq box12112_5_gram295_checked box12112_5_gram298_checked

def box12112_5_gram292 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181320498889142) box12112_5_gram293 box12112_5_gram294
private theorem box12112_5_gram292_checked : box12112_5_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram292_run box12112_5_gram292_left_eq box12112_5_gram292_right_eq box12112_5_gram293_checked box12112_5_gram294_checked

def box12112_5_gram284 : Tree 12 := .split 2 0x72832130 3 6 (35635783033026) box12112_5_gram285 box12112_5_gram292
private theorem box12112_5_gram284_checked : box12112_5_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram283_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram284_run box12112_5_gram284_left_eq box12112_5_gram284_right_eq box12112_5_gram285_checked box12112_5_gram292_checked

private def box12112_5_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram283_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram299_run0 : Option (Grid 12) := box12112_5_gram299_run0Rows.map Grid.ofRows
private theorem box12112_5_gram299_run0_eq : (box12112_5_gram283_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram299_run0 := by decide +kernel

private theorem box12112_5_gram299_run : box12112_5_gram283_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram299_run0 :=
  box12112_5_gram299_run0_eq

def box12112_5_gram299 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram299_checked : box12112_5_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram299_run (by decide +kernel)

def box12112_5_gram283 : Tree 12 := .split 1 0x8652 2 3 (46871255693952) box12112_5_gram284 box12112_5_gram299
theorem box12112_5_gram283_checked : box12112_5_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram283_run box12112_5_gram283_left_eq box12112_5_gram283_right_eq box12112_5_gram284_checked box12112_5_gram299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
