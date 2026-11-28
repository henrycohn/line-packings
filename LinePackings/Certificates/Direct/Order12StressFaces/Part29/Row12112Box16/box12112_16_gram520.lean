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
private def box12112_16_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram496_right.bind (run row12112Orientation.signs 3 0x75637683b263))).map Grid.toRows)
private def box12112_16_gram520_run0 : Option (Grid 12) := box12112_16_gram520_run0Rows.map Grid.ofRows
private theorem box12112_16_gram520_run0_eq : (box12112_16_gram496_right.bind (run row12112Orientation.signs 3 0x75637683b263)) = box12112_16_gram520_run0 := by decide +kernel

private theorem box12112_16_gram520_run : box12112_16_gram496_right.bind (run row12112Orientation.signs 3 0x75637683b263) = box12112_16_gram520_run0 :=
  box12112_16_gram520_run0_eq

private def box12112_16_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram520_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram520_left : Option (Grid 12) := box12112_16_gram520_leftRows.map Grid.ofRows
private theorem box12112_16_gram520_left_eq : splitChild? row12112Orientation.signs box12112_16_gram520_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram520_left := by decide +kernel

private def box12112_16_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram520_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram520_right : Option (Grid 12) := box12112_16_gram520_rightRows.map Grid.ofRows
private theorem box12112_16_gram520_right_eq : splitChild? row12112Orientation.signs box12112_16_gram520_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram520_right := by decide +kernel

private def box12112_16_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram520_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_16_gram521_run0 : Option (Grid 12) := box12112_16_gram521_run0Rows.map Grid.ofRows
private theorem box12112_16_gram521_run0_eq : (box12112_16_gram520_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_16_gram521_run0 := by decide +kernel

private theorem box12112_16_gram521_run : box12112_16_gram520_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_16_gram521_run0 :=
  box12112_16_gram521_run0_eq

private def box12112_16_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram521_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram521_left : Option (Grid 12) := box12112_16_gram521_leftRows.map Grid.ofRows
private theorem box12112_16_gram521_left_eq : splitChild? row12112Orientation.signs box12112_16_gram521_run0 0 0 2 3 (63865195054313) false = box12112_16_gram521_left := by decide +kernel

private def box12112_16_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram521_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram521_right : Option (Grid 12) := box12112_16_gram521_rightRows.map Grid.ofRows
private theorem box12112_16_gram521_right_eq : splitChild? row12112Orientation.signs box12112_16_gram521_run0 0 0 2 3 (63865195054313) true = box12112_16_gram521_right := by decide +kernel

private def box12112_16_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram521_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b172b263b3729172713275217285b263b3727521728572837183b263b372b162815275326532813251322130))).map Grid.toRows)
private def box12112_16_gram522_run0 : Option (Grid 12) := box12112_16_gram522_run0Rows.map Grid.ofRows
private theorem box12112_16_gram522_run0_eq : (box12112_16_gram521_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b172b263b3729172713275217285b263b3727521728572837183b263b372b162815275326532813251322130)) = box12112_16_gram522_run0 := by decide +kernel

private def box12112_16_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram522_run0.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152))).map Grid.toRows)
private def box12112_16_gram522_run32 : Option (Grid 12) := box12112_16_gram522_run32Rows.map Grid.ofRows
private theorem box12112_16_gram522_run32_eq : (box12112_16_gram522_run0.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152)) = box12112_16_gram522_run32 := by decide +kernel

private theorem box12112_16_gram522_run : box12112_16_gram521_left.bind (run row12112Orientation.signs 44 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b172b263b3729172713275217285b263b3727521728572837183b263b372b162815275326532813251322130) = box12112_16_gram522_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b172b263b3729172713275217285b263b3727521728572837183b263b372b162815275326532813251322130 box12112_16_gram522_run0_eq (box12112_16_gram522_run32_eq)

def box12112_16_gram522 : Tree 12 := .close 44 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b172b263b3729172713275217285b263b3727521728572837183b263b372b162815275326532813251322130
private theorem box12112_16_gram522_checked : box12112_16_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram522_run (by decide +kernel)

private def box12112_16_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram521_right.bind (run row12112Orientation.signs 29 0x31988196918393628132927186909286728586329071823170317521728391837183867393628152763281326132513280327032603292712130))).map Grid.toRows)
private def box12112_16_gram523_run0 : Option (Grid 12) := box12112_16_gram523_run0Rows.map Grid.ofRows
private theorem box12112_16_gram523_run0_eq : (box12112_16_gram521_right.bind (run row12112Orientation.signs 29 0x31988196918393628132927186909286728586329071823170317521728391837183867393628152763281326132513280327032603292712130)) = box12112_16_gram523_run0 := by decide +kernel

private theorem box12112_16_gram523_run : box12112_16_gram521_right.bind (run row12112Orientation.signs 29 0x31988196918393628132927186909286728586329071823170317521728391837183867393628152763281326132513280327032603292712130) = box12112_16_gram523_run0 :=
  box12112_16_gram523_run0_eq

def box12112_16_gram523 : Tree 12 := .close 29 0x31988196918393628132927186909286728586329071823170317521728391837183867393628152763281326132513280327032603292712130
private theorem box12112_16_gram523_checked : box12112_16_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram523_run (by decide +kernel)

def box12112_16_gram521 : Tree 12 := .split 5 0x72857521728575217283 2 3 (63865195054313) box12112_16_gram522 box12112_16_gram523
private theorem box12112_16_gram521_checked : box12112_16_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram521_run box12112_16_gram521_left_eq box12112_16_gram521_right_eq box12112_16_gram522_checked box12112_16_gram523_checked

private def box12112_16_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram520_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_16_gram524_run0 : Option (Grid 12) := box12112_16_gram524_run0Rows.map Grid.ofRows
private theorem box12112_16_gram524_run0_eq : (box12112_16_gram520_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_16_gram524_run0 := by decide +kernel

private theorem box12112_16_gram524_run : box12112_16_gram520_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_16_gram524_run0 :=
  box12112_16_gram524_run0_eq

private def box12112_16_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram524_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram524_left : Option (Grid 12) := box12112_16_gram524_leftRows.map Grid.ofRows
private theorem box12112_16_gram524_left_eq : splitChild? row12112Orientation.signs box12112_16_gram524_run0 0 0 2 3 (63865195054313) false = box12112_16_gram524_left := by decide +kernel

private def box12112_16_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram524_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram524_right : Option (Grid 12) := box12112_16_gram524_rightRows.map Grid.ofRows
private theorem box12112_16_gram524_right_eq : splitChild? row12112Orientation.signs box12112_16_gram524_run0 0 0 2 3 (63865195054313) true = box12112_16_gram524_right := by decide +kernel

private def box12112_16_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram524_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b16281526532513292712130))).map Grid.toRows)
private def box12112_16_gram525_run0 : Option (Grid 12) := box12112_16_gram525_run0Rows.map Grid.ofRows
private theorem box12112_16_gram525_run0_eq : (box12112_16_gram524_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b16281526532513292712130)) = box12112_16_gram525_run0 := by decide +kernel

private theorem box12112_16_gram525_run : box12112_16_gram524_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b16281526532513292712130) = box12112_16_gram525_run0 :=
  box12112_16_gram525_run0_eq

private def box12112_16_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram525_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram525_left : Option (Grid 12) := box12112_16_gram525_leftRows.map Grid.ofRows
private theorem box12112_16_gram525_left_eq : splitChild? row12112Orientation.signs box12112_16_gram525_run0 0 0 3 6 (51741067376034) false = box12112_16_gram525_left := by decide +kernel

private def box12112_16_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram525_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram525_right : Option (Grid 12) := box12112_16_gram525_rightRows.map Grid.ofRows
private theorem box12112_16_gram525_right_eq : splitChild? row12112Orientation.signs box12112_16_gram525_run0 0 0 3 6 (51741067376034) true = box12112_16_gram525_right := by decide +kernel

private def box12112_16_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram525_left.bind (run row12112Orientation.signs 16 0xb263b372b263b37272857563b263b3727285a194768375638163916265326132))).map Grid.toRows)
private def box12112_16_gram526_run0 : Option (Grid 12) := box12112_16_gram526_run0Rows.map Grid.ofRows
private theorem box12112_16_gram526_run0_eq : (box12112_16_gram525_left.bind (run row12112Orientation.signs 16 0xb263b372b263b37272857563b263b3727285a194768375638163916265326132)) = box12112_16_gram526_run0 := by decide +kernel

private theorem box12112_16_gram526_run : box12112_16_gram525_left.bind (run row12112Orientation.signs 16 0xb263b372b263b37272857563b263b3727285a194768375638163916265326132) = box12112_16_gram526_run0 :=
  box12112_16_gram526_run0_eq

private def box12112_16_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram526_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram526_left : Option (Grid 12) := box12112_16_gram526_leftRows.map Grid.ofRows
private theorem box12112_16_gram526_left_eq : splitChild? row12112Orientation.signs box12112_16_gram526_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram526_left := by decide +kernel

private def box12112_16_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram526_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram526_right : Option (Grid 12) := box12112_16_gram526_rightRows.map Grid.ofRows
private theorem box12112_16_gram526_right_eq : splitChild? row12112Orientation.signs box12112_16_gram526_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram526_right := by decide +kernel

private def box12112_16_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram526_left.bind (run row12112Orientation.signs 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172713272837285))).map Grid.toRows)
private def box12112_16_gram527_run0 : Option (Grid 12) := box12112_16_gram527_run0Rows.map Grid.ofRows
private theorem box12112_16_gram527_run0_eq : (box12112_16_gram526_left.bind (run row12112Orientation.signs 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172713272837285)) = box12112_16_gram527_run0 := by decide +kernel

private theorem box12112_16_gram527_run : box12112_16_gram526_left.bind (run row12112Orientation.signs 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172713272837285) = box12112_16_gram527_run0 :=
  box12112_16_gram527_run0_eq

def box12112_16_gram527 : Tree 12 := .close 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172713272837285
private theorem box12112_16_gram527_checked : box12112_16_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram526_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram527_run (by decide +kernel)

private def box12112_16_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram526_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b563b263538291825182b3728132))).map Grid.toRows)
private def box12112_16_gram528_run0 : Option (Grid 12) := box12112_16_gram528_run0Rows.map Grid.ofRows
private theorem box12112_16_gram528_run0_eq : (box12112_16_gram526_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b563b263538291825182b3728132)) = box12112_16_gram528_run0 := by decide +kernel

private theorem box12112_16_gram528_run : box12112_16_gram526_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b563b263538291825182b3728132) = box12112_16_gram528_run0 :=
  box12112_16_gram528_run0_eq

def box12112_16_gram528 : Tree 12 := .close 12 0x21b7b1a5a19472837183b563b263538291825182b3728132
private theorem box12112_16_gram528_checked : box12112_16_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram526_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram528_run (by decide +kernel)

def box12112_16_gram526 : Tree 12 := .split 16 0xb263b372b263b37272857563b263b3727285a194768375638163916265326132 2 8 (-126123127244602) box12112_16_gram527 box12112_16_gram528
private theorem box12112_16_gram526_checked : box12112_16_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram525_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram526_run box12112_16_gram526_left_eq box12112_16_gram526_right_eq box12112_16_gram527_checked box12112_16_gram528_checked

private def box12112_16_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram525_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab563b372a152b132a2b1b1a5b563b263b372b172713272857563b2637263b3727285a19476837563b263b372916265326132))).map Grid.toRows)
private def box12112_16_gram529_run0 : Option (Grid 12) := box12112_16_gram529_run0Rows.map Grid.ofRows
private theorem box12112_16_gram529_run0_eq : (box12112_16_gram525_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab563b372a152b132a2b1b1a5b563b263b372b172713272857563b2637263b3727285a19476837563b263b372916265326132)) = box12112_16_gram529_run0 := by decide +kernel

private theorem box12112_16_gram529_run : box12112_16_gram525_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab563b372a152b132a2b1b1a5b563b263b372b172713272857563b2637263b3727285a19476837563b263b372916265326132) = box12112_16_gram529_run0 :=
  box12112_16_gram529_run0_eq

def box12112_16_gram529 : Tree 12 := .close 32 0x51a4a1b2a152a2b15461a25151bab563b372a152b132a2b1b1a5b563b263b372b172713272857563b2637263b3727285a19476837563b263b372916265326132
private theorem box12112_16_gram529_checked : box12112_16_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram529_run (by decide +kernel)

def box12112_16_gram525 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b16281526532513292712130 3 6 (51741067376034) box12112_16_gram526 box12112_16_gram529
private theorem box12112_16_gram525_checked : box12112_16_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram525_run box12112_16_gram525_left_eq box12112_16_gram525_right_eq box12112_16_gram526_checked box12112_16_gram529_checked

private def box12112_16_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram524_right.bind (run row12112Orientation.signs 14 0x72859271752172857283718375634253b16281526532813251322130))).map Grid.toRows)
private def box12112_16_gram530_run0 : Option (Grid 12) := box12112_16_gram530_run0Rows.map Grid.ofRows
private theorem box12112_16_gram530_run0_eq : (box12112_16_gram524_right.bind (run row12112Orientation.signs 14 0x72859271752172857283718375634253b16281526532813251322130)) = box12112_16_gram530_run0 := by decide +kernel

private theorem box12112_16_gram530_run : box12112_16_gram524_right.bind (run row12112Orientation.signs 14 0x72859271752172857283718375634253b16281526532813251322130) = box12112_16_gram530_run0 :=
  box12112_16_gram530_run0_eq

private def box12112_16_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram530_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram530_left : Option (Grid 12) := box12112_16_gram530_leftRows.map Grid.ofRows
private theorem box12112_16_gram530_left_eq : splitChild? row12112Orientation.signs box12112_16_gram530_run0 0 0 3 6 (51741067376034) false = box12112_16_gram530_left := by decide +kernel

private def box12112_16_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram530_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram530_right : Option (Grid 12) := box12112_16_gram530_rightRows.map Grid.ofRows
private theorem box12112_16_gram530_right_eq : splitChild? row12112Orientation.signs box12112_16_gram530_run0 0 0 3 6 (51741067376034) true = box12112_16_gram530_right := by decide +kernel

private def box12112_16_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram530_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3724210b263b3724031b263b372439191839362653261326032))).map Grid.toRows)
private def box12112_16_gram531_run0 : Option (Grid 12) := box12112_16_gram531_run0Rows.map Grid.ofRows
private theorem box12112_16_gram531_run0_eq : (box12112_16_gram530_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3724210b263b3724031b263b372439191839362653261326032)) = box12112_16_gram531_run0 := by decide +kernel

private theorem box12112_16_gram531_run : box12112_16_gram530_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3724210b263b3724031b263b372439191839362653261326032) = box12112_16_gram531_run0 :=
  box12112_16_gram531_run0_eq

private def box12112_16_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram531_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram531_left : Option (Grid 12) := box12112_16_gram531_leftRows.map Grid.ofRows
private theorem box12112_16_gram531_left_eq : splitChild? row12112Orientation.signs box12112_16_gram531_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram531_left := by decide +kernel

private def box12112_16_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram531_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram531_right : Option (Grid 12) := box12112_16_gram531_rightRows.map Grid.ofRows
private theorem box12112_16_gram531_right_eq : splitChild? row12112Orientation.signs box12112_16_gram531_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram531_right := by decide +kernel

private def box12112_16_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram531_left.bind (run row12112Orientation.signs 32 0xb142b43242b14351425154ba51bab1a4b563b372b172a152b432a2b143915461b3216430b1a572859183b563b263b372b17293624391927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_16_gram532_run0 : Option (Grid 12) := box12112_16_gram532_run0Rows.map Grid.ofRows
private theorem box12112_16_gram532_run0_eq : (box12112_16_gram531_left.bind (run row12112Orientation.signs 32 0xb142b43242b14351425154ba51bab1a4b563b372b172a152b432a2b143915461b3216430b1a572859183b563b263b372b17293624391927175217285a194728391837183b263b37281528132)) = box12112_16_gram532_run0 := by decide +kernel

private def box12112_16_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram532_run0.bind (run row12112Orientation.signs 6 0xb142b43242b14351425154ba))).map Grid.toRows)
private def box12112_16_gram532_run32 : Option (Grid 12) := box12112_16_gram532_run32Rows.map Grid.ofRows
private theorem box12112_16_gram532_run32_eq : (box12112_16_gram532_run0.bind (run row12112Orientation.signs 6 0xb142b43242b14351425154ba)) = box12112_16_gram532_run32 := by decide +kernel

private theorem box12112_16_gram532_run : box12112_16_gram531_left.bind (run row12112Orientation.signs 38 0xb142b43242b14351425154ba51bab1a4b563b372b172a152b432a2b143915461b3216430b1a572859183b563b263b372b17293624391927175217285a194728391837183b263b37281528132) = box12112_16_gram532_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb142b43242b14351425154ba51bab1a4b563b372b172a152b432a2b143915461b3216430b1a572859183b563b263b372b17293624391927175217285a194728391837183b263b37281528132 box12112_16_gram532_run0_eq (box12112_16_gram532_run32_eq)

def box12112_16_gram532 : Tree 12 := .close 38 0xb142b43242b14351425154ba51bab1a4b563b372b172a152b432a2b143915461b3216430b1a572859183b563b263b372b17293624391927175217285a194728391837183b263b37281528132
private theorem box12112_16_gram532_checked : box12112_16_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram532_run (by decide +kernel)

private def box12112_16_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram531_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_16_gram533_run0 : Option (Grid 12) := box12112_16_gram533_run0Rows.map Grid.ofRows
private theorem box12112_16_gram533_run0_eq : (box12112_16_gram531_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_16_gram533_run0 := by decide +kernel

private theorem box12112_16_gram533_run : box12112_16_gram531_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_16_gram533_run0 :=
  box12112_16_gram533_run0_eq

private def box12112_16_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram533_run0 0 0 2 3 (70804221830350) false).map Grid.toRows)
private def box12112_16_gram533_left : Option (Grid 12) := box12112_16_gram533_leftRows.map Grid.ofRows
private theorem box12112_16_gram533_left_eq : splitChild? row12112Orientation.signs box12112_16_gram533_run0 0 0 2 3 (70804221830350) false = box12112_16_gram533_left := by decide +kernel

private def box12112_16_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram533_run0 0 0 2 3 (70804221830350) true).map Grid.toRows)
private def box12112_16_gram533_right : Option (Grid 12) := box12112_16_gram533_rightRows.map Grid.ofRows
private theorem box12112_16_gram533_right_eq : splitChild? row12112Orientation.signs box12112_16_gram533_run0 0 0 2 3 (70804221830350) true = box12112_16_gram533_right := by decide +kernel

private def box12112_16_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram533_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132))).map Grid.toRows)
private def box12112_16_gram534_run0 : Option (Grid 12) := box12112_16_gram534_run0Rows.map Grid.ofRows
private theorem box12112_16_gram534_run0_eq : (box12112_16_gram533_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132)) = box12112_16_gram534_run0 := by decide +kernel

private theorem box12112_16_gram534_run : box12112_16_gram533_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132) = box12112_16_gram534_run0 :=
  box12112_16_gram534_run0_eq

def box12112_16_gram534 : Tree 12 := .close 14 0x21b7b1a5a194728391837183b563b2635382b3729362815265325132
private theorem box12112_16_gram534_checked : box12112_16_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram533_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram534_run (by decide +kernel)

private def box12112_16_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram533_right.bind (run row12112Orientation.signs 29 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372b1729362815265328132513292712130))).map Grid.toRows)
private def box12112_16_gram535_run0 : Option (Grid 12) := box12112_16_gram535_run0Rows.map Grid.ofRows
private theorem box12112_16_gram535_run0_eq : (box12112_16_gram533_right.bind (run row12112Orientation.signs 29 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372b1729362815265328132513292712130)) = box12112_16_gram535_run0 := by decide +kernel

private theorem box12112_16_gram535_run : box12112_16_gram533_right.bind (run row12112Orientation.signs 29 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372b1729362815265328132513292712130) = box12112_16_gram535_run0 :=
  box12112_16_gram535_run0_eq

def box12112_16_gram535 : Tree 12 := .close 29 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372b1729362815265328132513292712130
private theorem box12112_16_gram535_checked : box12112_16_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram533_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram535_run (by decide +kernel)

def box12112_16_gram533 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (70804221830350) box12112_16_gram534 box12112_16_gram535
private theorem box12112_16_gram533_checked : box12112_16_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram531_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram533_run box12112_16_gram533_left_eq box12112_16_gram533_right_eq box12112_16_gram534_checked box12112_16_gram535_checked

def box12112_16_gram531 : Tree 12 := .split 18 0xb263b372b263b372b263b3724210b263b3724031b263b372439191839362653261326032 2 8 (-126123127244602) box12112_16_gram532 box12112_16_gram533
private theorem box12112_16_gram531_checked : box12112_16_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram531_run box12112_16_gram531_left_eq box12112_16_gram531_right_eq box12112_16_gram532_checked box12112_16_gram533_checked

private def box12112_16_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram530_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b37293625461a194b263b372916265326132))).map Grid.toRows)
private def box12112_16_gram536_run0 : Option (Grid 12) := box12112_16_gram536_run0Rows.map Grid.ofRows
private theorem box12112_16_gram536_run0_eq : (box12112_16_gram530_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b37293625461a194b263b372916265326132)) = box12112_16_gram536_run0 := by decide +kernel

private theorem box12112_16_gram536_run : box12112_16_gram530_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b37293625461a194b263b372916265326132) = box12112_16_gram536_run0 :=
  box12112_16_gram536_run0_eq

private def box12112_16_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram536_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram536_left : Option (Grid 12) := box12112_16_gram536_leftRows.map Grid.ofRows
private theorem box12112_16_gram536_left_eq : splitChild? row12112Orientation.signs box12112_16_gram536_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram536_left := by decide +kernel

private def box12112_16_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram536_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram536_right : Option (Grid 12) := box12112_16_gram536_rightRows.map Grid.ofRows
private theorem box12112_16_gram536_right_eq : splitChild? row12112Orientation.signs box12112_16_gram536_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram536_right := by decide +kernel

private def box12112_16_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram536_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b1728132))).map Grid.toRows)
private def box12112_16_gram537_run0 : Option (Grid 12) := box12112_16_gram537_run0Rows.map Grid.ofRows
private theorem box12112_16_gram537_run0_eq : (box12112_16_gram536_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b1728132)) = box12112_16_gram537_run0 := by decide +kernel

private theorem box12112_16_gram537_run : box12112_16_gram536_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b1728132) = box12112_16_gram537_run0 :=
  box12112_16_gram537_run0_eq

def box12112_16_gram537 : Tree 12 := .close 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b1728132
private theorem box12112_16_gram537_checked : box12112_16_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram536_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram537_run (by decide +kernel)

private def box12112_16_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram536_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b1432151ba42a5b1a5b563b372a152b132a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b17243917285b263b372752172857183b263b37281528132))).map Grid.toRows)
private def box12112_16_gram538_run0 : Option (Grid 12) := box12112_16_gram538_run0Rows.map Grid.ofRows
private theorem box12112_16_gram538_run0_eq : (box12112_16_gram536_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b1432151ba42a5b1a5b563b372a152b132a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b17243917285b263b372752172857183b263b37281528132)) = box12112_16_gram538_run0 := by decide +kernel

private def box12112_16_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram538_run0.bind (run row12112Orientation.signs 7 0xb1a4a152b432b132a2b1432151ba))).map Grid.toRows)
private def box12112_16_gram538_run32 : Option (Grid 12) := box12112_16_gram538_run32Rows.map Grid.ofRows
private theorem box12112_16_gram538_run32_eq : (box12112_16_gram538_run0.bind (run row12112Orientation.signs 7 0xb1a4a152b432b132a2b1432151ba)) = box12112_16_gram538_run32 := by decide +kernel

private theorem box12112_16_gram538_run : box12112_16_gram536_right.bind (run row12112Orientation.signs 39 0xb1a4a152b432b132a2b1432151ba42a5b1a5b563b372a152b132a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b17243917285b263b372752172857183b263b37281528132) = box12112_16_gram538_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a152b432b132a2b1432151ba42a5b1a5b563b372a152b132a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b17243917285b263b372752172857183b263b37281528132 box12112_16_gram538_run0_eq (box12112_16_gram538_run32_eq)

def box12112_16_gram538 : Tree 12 := .close 39 0xb1a4a152b432b132a2b1432151ba42a5b1a5b563b372a152b132a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b17243917285b263b372752172857183b263b37281528132
private theorem box12112_16_gram538_checked : box12112_16_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram538_run (by decide +kernel)

def box12112_16_gram536 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b37293625461a194b263b372916265326132 2 8 (-126123127244602) box12112_16_gram537 box12112_16_gram538
private theorem box12112_16_gram536_checked : box12112_16_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram536_run box12112_16_gram536_left_eq box12112_16_gram536_right_eq box12112_16_gram537_checked box12112_16_gram538_checked

def box12112_16_gram530 : Tree 12 := .split 14 0x72859271752172857283718375634253b16281526532813251322130 3 6 (51741067376034) box12112_16_gram531 box12112_16_gram536
private theorem box12112_16_gram530_checked : box12112_16_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram530_run box12112_16_gram530_left_eq box12112_16_gram530_right_eq box12112_16_gram531_checked box12112_16_gram536_checked

def box12112_16_gram524 : Tree 12 := .split 2 0x91727285 2 3 (63865195054313) box12112_16_gram525 box12112_16_gram530
private theorem box12112_16_gram524_checked : box12112_16_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram520_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram524_run box12112_16_gram524_left_eq box12112_16_gram524_right_eq box12112_16_gram525_checked box12112_16_gram530_checked

def box12112_16_gram520 : Tree 12 := .split 3 0x75637683b263 2 8 (-137666693116436) box12112_16_gram521 box12112_16_gram524
theorem box12112_16_gram520_checked : box12112_16_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram520_run box12112_16_gram520_left_eq box12112_16_gram520_right_eq box12112_16_gram521_checked box12112_16_gram524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
