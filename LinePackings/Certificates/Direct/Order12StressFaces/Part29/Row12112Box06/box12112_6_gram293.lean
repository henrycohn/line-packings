module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram292_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_6_gram293_run0 : Option (Grid 12) := box12112_6_gram293_run0Rows.map Grid.ofRows
private theorem box12112_6_gram293_run0_eq : (box12112_6_gram292_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_6_gram293_run0 := by decide +kernel

private theorem box12112_6_gram293_run : box12112_6_gram292_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_6_gram293_run0 :=
  box12112_6_gram293_run0_eq

private def box12112_6_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram293_run0 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram293_left : Option (Grid 12) := box12112_6_gram293_leftRows.map Grid.ofRows
private theorem box12112_6_gram293_left_eq : splitChild? row12112Orientation.signs box12112_6_gram293_run0 0 0 2 3 (47158011418269) false = box12112_6_gram293_left := by decide +kernel

private def box12112_6_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram293_run0 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram293_right : Option (Grid 12) := box12112_6_gram293_rightRows.map Grid.ofRows
private theorem box12112_6_gram293_right_eq : splitChild? row12112Orientation.signs box12112_6_gram293_run0 0 0 2 3 (47158011418269) true = box12112_6_gram293_right := by decide +kernel

private def box12112_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram293_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_6_gram294_run0 : Option (Grid 12) := box12112_6_gram294_run0Rows.map Grid.ofRows
private theorem box12112_6_gram294_run0_eq : (box12112_6_gram293_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_6_gram294_run0 := by decide +kernel

private theorem box12112_6_gram294_run : box12112_6_gram293_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_6_gram294_run0 :=
  box12112_6_gram294_run0_eq

private def box12112_6_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram294_run0 0 0 3 6 (36010033564924) false).map Grid.toRows)
private def box12112_6_gram294_left : Option (Grid 12) := box12112_6_gram294_leftRows.map Grid.ofRows
private theorem box12112_6_gram294_left_eq : splitChild? row12112Orientation.signs box12112_6_gram294_run0 0 0 3 6 (36010033564924) false = box12112_6_gram294_left := by decide +kernel

private def box12112_6_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram294_run0 0 0 3 6 (36010033564924) true).map Grid.toRows)
private def box12112_6_gram294_right : Option (Grid 12) := box12112_6_gram294_rightRows.map Grid.ofRows
private theorem box12112_6_gram294_right_eq : splitChild? row12112Orientation.signs box12112_6_gram294_run0 0 0 3 6 (36010033564924) true = box12112_6_gram294_right := by decide +kernel

private def box12112_6_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram294_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_6_gram295_run0 : Option (Grid 12) := box12112_6_gram295_run0Rows.map Grid.ofRows
private theorem box12112_6_gram295_run0_eq : (box12112_6_gram294_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_6_gram295_run0 := by decide +kernel

private theorem box12112_6_gram295_run : box12112_6_gram294_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_6_gram295_run0 :=
  box12112_6_gram295_run0_eq

private def box12112_6_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram295_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram295_left : Option (Grid 12) := box12112_6_gram295_leftRows.map Grid.ofRows
private theorem box12112_6_gram295_left_eq : splitChild? row12112Orientation.signs box12112_6_gram295_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram295_left := by decide +kernel

private def box12112_6_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram295_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram295_right : Option (Grid 12) := box12112_6_gram295_rightRows.map Grid.ofRows
private theorem box12112_6_gram295_right_eq : splitChild? row12112Orientation.signs box12112_6_gram295_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram295_right := by decide +kernel

private def box12112_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram295_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram296_run0 : Option (Grid 12) := box12112_6_gram296_run0Rows.map Grid.ofRows
private theorem box12112_6_gram296_run0_eq : (box12112_6_gram295_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram296_run0 := by decide +kernel

private theorem box12112_6_gram296_run : box12112_6_gram295_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram296_run0 :=
  box12112_6_gram296_run0_eq

def box12112_6_gram296 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram296_checked : box12112_6_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram296_run (by decide +kernel)

private def box12112_6_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram295_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_6_gram297_run0 : Option (Grid 12) := box12112_6_gram297_run0Rows.map Grid.ofRows
private theorem box12112_6_gram297_run0_eq : (box12112_6_gram295_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_6_gram297_run0 := by decide +kernel

private theorem box12112_6_gram297_run : box12112_6_gram295_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_6_gram297_run0 :=
  box12112_6_gram297_run0_eq

private def box12112_6_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram297_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram297_left : Option (Grid 12) := box12112_6_gram297_leftRows.map Grid.ofRows
private theorem box12112_6_gram297_left_eq : splitChild? row12112Orientation.signs box12112_6_gram297_run0 0 0 2 3 (31993138287455) false = box12112_6_gram297_left := by decide +kernel

private def box12112_6_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram297_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram297_right : Option (Grid 12) := box12112_6_gram297_rightRows.map Grid.ofRows
private theorem box12112_6_gram297_right_eq : splitChild? row12112Orientation.signs box12112_6_gram297_run0 0 0 2 3 (31993138287455) true = box12112_6_gram297_right := by decide +kernel

private def box12112_6_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram297_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727532b263b37272857532421072857283753251322130))).map Grid.toRows)
private def box12112_6_gram298_run0 : Option (Grid 12) := box12112_6_gram298_run0Rows.map Grid.ofRows
private theorem box12112_6_gram298_run0_eq : (box12112_6_gram297_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727532b263b37272857532421072857283753251322130)) = box12112_6_gram298_run0 := by decide +kernel

private theorem box12112_6_gram298_run : box12112_6_gram297_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727532b263b37272857532421072857283753251322130) = box12112_6_gram298_run0 :=
  box12112_6_gram298_run0_eq

private def box12112_6_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram298_run0 0 0 3 6 (23933542475792) false).map Grid.toRows)
private def box12112_6_gram298_left : Option (Grid 12) := box12112_6_gram298_leftRows.map Grid.ofRows
private theorem box12112_6_gram298_left_eq : splitChild? row12112Orientation.signs box12112_6_gram298_run0 0 0 3 6 (23933542475792) false = box12112_6_gram298_left := by decide +kernel

private def box12112_6_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram298_run0 0 0 3 6 (23933542475792) true).map Grid.toRows)
private def box12112_6_gram298_right : Option (Grid 12) := box12112_6_gram298_rightRows.map Grid.ofRows
private theorem box12112_6_gram298_right_eq : splitChild? row12112Orientation.signs box12112_6_gram298_run0 0 0 3 6 (23933542475792) true = box12112_6_gram298_right := by decide +kernel

private def box12112_6_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram298_left.bind (run row12112Orientation.signs 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132))).map Grid.toRows)
private def box12112_6_gram299_run0 : Option (Grid 12) := box12112_6_gram299_run0Rows.map Grid.ofRows
private theorem box12112_6_gram299_run0_eq : (box12112_6_gram298_left.bind (run row12112Orientation.signs 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132)) = box12112_6_gram299_run0 := by decide +kernel

private theorem box12112_6_gram299_run : box12112_6_gram298_left.bind (run row12112Orientation.signs 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132) = box12112_6_gram299_run0 :=
  box12112_6_gram299_run0_eq

def box12112_6_gram299 : Tree 12 := .close 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132
private theorem box12112_6_gram299_checked : box12112_6_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram299_run (by decide +kernel)

private def box12112_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram298_right.bind (run row12112Orientation.signs 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132))).map Grid.toRows)
private def box12112_6_gram300_run0 : Option (Grid 12) := box12112_6_gram300_run0Rows.map Grid.ofRows
private theorem box12112_6_gram300_run0_eq : (box12112_6_gram298_right.bind (run row12112Orientation.signs 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132)) = box12112_6_gram300_run0 := by decide +kernel

private theorem box12112_6_gram300_run : box12112_6_gram298_right.bind (run row12112Orientation.signs 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132) = box12112_6_gram300_run0 :=
  box12112_6_gram300_run0_eq

def box12112_6_gram300 : Tree 12 := .close 16 0x3041436554bab4324310403143b2b372425154bab563b2635163b37265326132
private theorem box12112_6_gram300_checked : box12112_6_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram300_run (by decide +kernel)

def box12112_6_gram298 : Tree 12 := .split 16 0xb263b3727285b263b3727532b263b37272857532421072857283753251322130 3 6 (23933542475792) box12112_6_gram299 box12112_6_gram300
private theorem box12112_6_gram298_checked : box12112_6_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram298_run box12112_6_gram298_left_eq box12112_6_gram298_right_eq box12112_6_gram299_checked box12112_6_gram300_checked

private def box12112_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram297_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563b263b372b172a172936271329271a2517285b263b372a17275327132a2517285b26375327521b387a194728391839362b162b832653281326132513292712130))).map Grid.toRows)
private def box12112_6_gram301_run0 : Option (Grid 12) := box12112_6_gram301_run0Rows.map Grid.ofRows
private theorem box12112_6_gram301_run0_eq : (box12112_6_gram297_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563b263b372b172a172936271329271a2517285b263b372a17275327132a2517285b26375327521b387a194728391839362b162b832653281326132513292712130)) = box12112_6_gram301_run0 := by decide +kernel

private def box12112_6_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram301_run0.bind (run row12112Orientation.signs 14 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563))).map Grid.toRows)
private def box12112_6_gram301_run32 : Option (Grid 12) := box12112_6_gram301_run32Rows.map Grid.ofRows
private theorem box12112_6_gram301_run32_eq : (box12112_6_gram301_run0.bind (run row12112Orientation.signs 14 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563)) = box12112_6_gram301_run32 := by decide +kernel

private theorem box12112_6_gram301_run : box12112_6_gram297_right.bind (run row12112Orientation.signs 46 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563b263b372b172a172936271329271a2517285b263b372a17275327132a2517285b26375327521b387a194728391839362b162b832653281326132513292712130) = box12112_6_gram301_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563b263b372b172a172936271329271a2517285b263b372a17275327132a2517285b26375327521b387a194728391839362b162b832653281326132513292712130 box12112_6_gram301_run0_eq (box12112_6_gram301_run32_eq)

def box12112_6_gram301 : Tree 12 := .close 46 0xb1a5a194b583b873b563b372b172a152a2b1a941b321b1a59183b563b263b372b172a172936271329271a2517285b263b372a17275327132a2517285b26375327521b387a194728391839362b162b832653281326132513292712130
private theorem box12112_6_gram301_checked : box12112_6_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram301_run (by decide +kernel)

def box12112_6_gram297 : Tree 12 := .split 4 0x7285756376838632 2 3 (31993138287455) box12112_6_gram298 box12112_6_gram301
private theorem box12112_6_gram297_checked : box12112_6_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram297_run box12112_6_gram297_left_eq box12112_6_gram297_right_eq box12112_6_gram298_checked box12112_6_gram301_checked

def box12112_6_gram295 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-181549328355761) box12112_6_gram296 box12112_6_gram297
private theorem box12112_6_gram295_checked : box12112_6_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram295_run box12112_6_gram295_left_eq box12112_6_gram295_right_eq box12112_6_gram296_checked box12112_6_gram297_checked

private def box12112_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram294_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_6_gram302_run0 : Option (Grid 12) := box12112_6_gram302_run0Rows.map Grid.ofRows
private theorem box12112_6_gram302_run0_eq : (box12112_6_gram294_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_6_gram302_run0 := by decide +kernel

private theorem box12112_6_gram302_run : box12112_6_gram294_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_6_gram302_run0 :=
  box12112_6_gram302_run0_eq

private def box12112_6_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram302_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram302_left : Option (Grid 12) := box12112_6_gram302_leftRows.map Grid.ofRows
private theorem box12112_6_gram302_left_eq : splitChild? row12112Orientation.signs box12112_6_gram302_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram302_left := by decide +kernel

private def box12112_6_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram302_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram302_right : Option (Grid 12) := box12112_6_gram302_rightRows.map Grid.ofRows
private theorem box12112_6_gram302_right_eq : splitChild? row12112Orientation.signs box12112_6_gram302_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram302_right := by decide +kernel

private def box12112_6_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram302_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram303_run0 : Option (Grid 12) := box12112_6_gram303_run0Rows.map Grid.ofRows
private theorem box12112_6_gram303_run0_eq : (box12112_6_gram302_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram303_run0 := by decide +kernel

private theorem box12112_6_gram303_run : box12112_6_gram302_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram303_run0 :=
  box12112_6_gram303_run0_eq

def box12112_6_gram303 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram303_checked : box12112_6_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram303_run (by decide +kernel)

private def box12112_6_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram302_right.bind (run row12112Orientation.signs 29 0xb263b372b263b3727285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b173b263b3727285b26375327285))).map Grid.toRows)
private def box12112_6_gram304_run0 : Option (Grid 12) := box12112_6_gram304_run0Rows.map Grid.ofRows
private theorem box12112_6_gram304_run0_eq : (box12112_6_gram302_right.bind (run row12112Orientation.signs 29 0xb263b372b263b3727285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b173b263b3727285b26375327285)) = box12112_6_gram304_run0 := by decide +kernel

private theorem box12112_6_gram304_run : box12112_6_gram302_right.bind (run row12112Orientation.signs 29 0xb263b372b263b3727285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b173b263b3727285b26375327285) = box12112_6_gram304_run0 :=
  box12112_6_gram304_run0_eq

private def box12112_6_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram304_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram304_left : Option (Grid 12) := box12112_6_gram304_leftRows.map Grid.ofRows
private theorem box12112_6_gram304_left_eq : splitChild? row12112Orientation.signs box12112_6_gram304_run0 0 0 2 3 (31993138287455) false = box12112_6_gram304_left := by decide +kernel

private def box12112_6_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram304_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram304_right : Option (Grid 12) := box12112_6_gram304_rightRows.map Grid.ofRows
private theorem box12112_6_gram304_right_eq : splitChild? row12112Orientation.signs box12112_6_gram304_run0 0 0 2 3 (31993138287455) true = box12112_6_gram304_right := by decide +kernel

private def box12112_6_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram304_left.bind (run row12112Orientation.signs 25 0xa72176b2b372b362a2857285b263b3727532a8b57285b873b563b263b3727532421072857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_6_gram305_run0 : Option (Grid 12) := box12112_6_gram305_run0Rows.map Grid.ofRows
private theorem box12112_6_gram305_run0_eq : (box12112_6_gram304_left.bind (run row12112Orientation.signs 25 0xa72176b2b372b362a2857285b263b3727532a8b57285b873b563b263b3727532421072857283b263b3727532653251322130)) = box12112_6_gram305_run0 := by decide +kernel

private theorem box12112_6_gram305_run : box12112_6_gram304_left.bind (run row12112Orientation.signs 25 0xa72176b2b372b362a2857285b263b3727532a8b57285b873b563b263b3727532421072857283b263b3727532653251322130) = box12112_6_gram305_run0 :=
  box12112_6_gram305_run0_eq

private def box12112_6_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram305_run0 0 0 3 6 (48086524654056) false).map Grid.toRows)
private def box12112_6_gram305_left : Option (Grid 12) := box12112_6_gram305_leftRows.map Grid.ofRows
private theorem box12112_6_gram305_left_eq : splitChild? row12112Orientation.signs box12112_6_gram305_run0 0 0 3 6 (48086524654056) false = box12112_6_gram305_left := by decide +kernel

private def box12112_6_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram305_run0 0 0 3 6 (48086524654056) true).map Grid.toRows)
private def box12112_6_gram305_right : Option (Grid 12) := box12112_6_gram305_rightRows.map Grid.ofRows
private theorem box12112_6_gram305_right_eq : splitChild? row12112Orientation.signs box12112_6_gram305_run0 0 0 3 6 (48086524654056) true = box12112_6_gram305_right := by decide +kernel

private def box12112_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram305_left.bind (run row12112Orientation.signs 32 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310a285a253a7b2a3b2b3724031a8b5a7b5a3b5a2857285b873b5637563b26376b243b2b372b362425154baa3b7a8b5a7b57285a365b5637563b263516365326132))).map Grid.toRows)
private def box12112_6_gram306_run0 : Option (Grid 12) := box12112_6_gram306_run0Rows.map Grid.ofRows
private theorem box12112_6_gram306_run0_eq : (box12112_6_gram305_left.bind (run row12112Orientation.signs 32 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310a285a253a7b2a3b2b3724031a8b5a7b5a3b5a2857285b873b5637563b26376b243b2b372b362425154baa3b7a8b5a7b57285a365b5637563b263516365326132)) = box12112_6_gram306_run0 := by decide +kernel

private def box12112_6_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram306_run0.bind (run row12112Orientation.signs 14 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310))).map Grid.toRows)
private def box12112_6_gram306_run32 : Option (Grid 12) := box12112_6_gram306_run32Rows.map Grid.ofRows
private theorem box12112_6_gram306_run32_eq : (box12112_6_gram306_run0.bind (run row12112Orientation.signs 14 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310)) = box12112_6_gram306_run32 := by decide +kernel

private theorem box12112_6_gram306_run : box12112_6_gram305_left.bind (run row12112Orientation.signs 46 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310a285a253a7b2a3b2b3724031a8b5a7b5a3b5a2857285b873b5637563b26376b243b2b372b362425154baa3b7a8b5a7b57285a365b5637563b263516365326132) = box12112_6_gram306_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310a285a253a7b2a3b2b3724031a8b5a7b5a3b5a2857285b873b5637563b26376b243b2b372b362425154baa3b7a8b5a7b57285a365b5637563b263516365326132 box12112_6_gram306_run0_eq (box12112_6_gram306_run32_eq)

def box12112_6_gram306 : Tree 12 := .close 46 0xa052a0515041a231503154ba51bab1a4b563a172b432b13271324310a285a253a7b2a3b2b3724031a8b5a7b5a3b5a2857285b873b5637563b26376b243b2b372b362425154baa3b7a8b5a7b57285a365b5637563b263516365326132
private theorem box12112_6_gram306_checked : box12112_6_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram306_run (by decide +kernel)

private def box12112_6_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram305_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563a1635163a6b2a3b2b372a152b132a3b8a2b8a3b65386a8b586b3b873b563b2635163b36265326132))).map Grid.toRows)
private def box12112_6_gram307_run0 : Option (Grid 12) := box12112_6_gram307_run0Rows.map Grid.ofRows
private theorem box12112_6_gram307_run0_eq : (box12112_6_gram305_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563a1635163a6b2a3b2b372a152b132a3b8a2b8a3b65386a8b586b3b873b563b2635163b36265326132)) = box12112_6_gram307_run0 := by decide +kernel

private theorem box12112_6_gram307_run : box12112_6_gram305_right.bind (run row12112Orientation.signs 23 0x51bab1a5b563a1635163a6b2a3b2b372a152b132a3b8a2b8a3b65386a8b586b3b873b563b2635163b36265326132) = box12112_6_gram307_run0 :=
  box12112_6_gram307_run0_eq

def box12112_6_gram307 : Tree 12 := .close 23 0x51bab1a5b563a1635163a6b2a3b2b372a152b132a3b8a2b8a3b65386a8b586b3b873b563b2635163b36265326132
private theorem box12112_6_gram307_checked : box12112_6_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram307_run (by decide +kernel)

def box12112_6_gram305 : Tree 12 := .split 25 0xa72176b2b372b362a2857285b263b3727532a8b57285b873b563b263b3727532421072857283b263b3727532653251322130 3 6 (48086524654056) box12112_6_gram306 box12112_6_gram307
private theorem box12112_6_gram305_checked : box12112_6_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram305_run box12112_6_gram305_left_eq box12112_6_gram305_right_eq box12112_6_gram306_checked box12112_6_gram307_checked

private def box12112_6_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram304_right.bind (run row12112Orientation.signs 32 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_6_gram308_run0 : Option (Grid 12) := box12112_6_gram308_run0Rows.map Grid.ofRows
private theorem box12112_6_gram308_run0_eq : (box12112_6_gram304_right.bind (run row12112Orientation.signs 32 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130)) = box12112_6_gram308_run0 := by decide +kernel

private def box12112_6_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram308_run0.bind (run row12112Orientation.signs 13 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372))).map Grid.toRows)
private def box12112_6_gram308_run32 : Option (Grid 12) := box12112_6_gram308_run32Rows.map Grid.ofRows
private theorem box12112_6_gram308_run32_eq : (box12112_6_gram308_run0.bind (run row12112Orientation.signs 13 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372)) = box12112_6_gram308_run32 := by decide +kernel

private theorem box12112_6_gram308_run : box12112_6_gram304_right.bind (run row12112Orientation.signs 45 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130) = box12112_6_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130 box12112_6_gram308_run0_eq (box12112_6_gram308_run32_eq)

def box12112_6_gram308 : Tree 12 := .close 45 0x91a49183817371b2a1527132a2b172b1b1a5a194b563b263b372b1729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b13292717285728391837183b263b37293628152753265328132513292712130
private theorem box12112_6_gram308_checked : box12112_6_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram308_run (by decide +kernel)

def box12112_6_gram304 : Tree 12 := .split 29 0xb263b372b263b3727285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b173b263b3727285b26375327285 2 3 (31993138287455) box12112_6_gram305 box12112_6_gram308
private theorem box12112_6_gram304_checked : box12112_6_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram304_run box12112_6_gram304_left_eq box12112_6_gram304_right_eq box12112_6_gram305_checked box12112_6_gram308_checked

def box12112_6_gram302 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181549328355761) box12112_6_gram303 box12112_6_gram304
private theorem box12112_6_gram302_checked : box12112_6_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram302_run box12112_6_gram302_left_eq box12112_6_gram302_right_eq box12112_6_gram303_checked box12112_6_gram304_checked

def box12112_6_gram294 : Tree 12 := .split 2 0x72832130 3 6 (36010033564924) box12112_6_gram295 box12112_6_gram302
private theorem box12112_6_gram294_checked : box12112_6_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram293_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram294_run box12112_6_gram294_left_eq box12112_6_gram294_right_eq box12112_6_gram295_checked box12112_6_gram302_checked

private def box12112_6_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram293_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram309_run0 : Option (Grid 12) := box12112_6_gram309_run0Rows.map Grid.ofRows
private theorem box12112_6_gram309_run0_eq : (box12112_6_gram293_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram309_run0 := by decide +kernel

private theorem box12112_6_gram309_run : box12112_6_gram293_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram309_run0 :=
  box12112_6_gram309_run0_eq

def box12112_6_gram309 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram309_checked : box12112_6_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram309_run (by decide +kernel)

def box12112_6_gram293 : Tree 12 := .split 1 0x8652 2 3 (47158011418269) box12112_6_gram294 box12112_6_gram309
theorem box12112_6_gram293_checked : box12112_6_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram293_run box12112_6_gram293_left_eq box12112_6_gram293_right_eq box12112_6_gram294_checked box12112_6_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
