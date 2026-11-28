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
private theorem box12112_14_gram86_run : box12112_14_gram68_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram68_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram68_right

private def box12112_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram68_right 0 0 2 3 (49427529113072) false).map Grid.toRows)
private def box12112_14_gram86_left : Option (Grid 12) := box12112_14_gram86_leftRows.map Grid.ofRows
private theorem box12112_14_gram86_left_eq : splitChild? row12112Orientation.signs box12112_14_gram68_right 0 0 2 3 (49427529113072) false = box12112_14_gram86_left := by decide +kernel

private def box12112_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram68_right 0 0 2 3 (49427529113072) true).map Grid.toRows)
private def box12112_14_gram86_right : Option (Grid 12) := box12112_14_gram86_rightRows.map Grid.ofRows
private theorem box12112_14_gram86_right_eq : splitChild? row12112Orientation.signs box12112_14_gram68_right 0 0 2 3 (49427529113072) true = box12112_14_gram86_right := by decide +kernel

private def box12112_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram86_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_14_gram87_run0 : Option (Grid 12) := box12112_14_gram87_run0Rows.map Grid.ofRows
private theorem box12112_14_gram87_run0_eq : (box12112_14_gram86_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_14_gram87_run0 := by decide +kernel

private theorem box12112_14_gram87_run : box12112_14_gram86_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_14_gram87_run0 :=
  box12112_14_gram87_run0_eq

private def box12112_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram87_run0 0 0 3 6 (-56688963394325) false).map Grid.toRows)
private def box12112_14_gram87_left : Option (Grid 12) := box12112_14_gram87_leftRows.map Grid.ofRows
private theorem box12112_14_gram87_left_eq : splitChild? row12112Orientation.signs box12112_14_gram87_run0 0 0 3 6 (-56688963394325) false = box12112_14_gram87_left := by decide +kernel

private def box12112_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram87_run0 0 0 3 6 (-56688963394325) true).map Grid.toRows)
private def box12112_14_gram87_right : Option (Grid 12) := box12112_14_gram87_rightRows.map Grid.ofRows
private theorem box12112_14_gram87_right_eq : splitChild? row12112Orientation.signs box12112_14_gram87_run0 0 0 3 6 (-56688963394325) true = box12112_14_gram87_right := by decide +kernel

private def box12112_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram87_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_14_gram88_run0 : Option (Grid 12) := box12112_14_gram88_run0Rows.map Grid.ofRows
private theorem box12112_14_gram88_run0_eq : (box12112_14_gram87_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_14_gram88_run0 := by decide +kernel

private theorem box12112_14_gram88_run : box12112_14_gram87_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_14_gram88_run0 :=
  box12112_14_gram88_run0_eq

private def box12112_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram88_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram88_left : Option (Grid 12) := box12112_14_gram88_leftRows.map Grid.ofRows
private theorem box12112_14_gram88_left_eq : splitChild? row12112Orientation.signs box12112_14_gram88_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram88_left := by decide +kernel

private def box12112_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram88_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram88_right : Option (Grid 12) := box12112_14_gram88_rightRows.map Grid.ofRows
private theorem box12112_14_gram88_right_eq : splitChild? row12112Orientation.signs box12112_14_gram88_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram88_right := by decide +kernel

private def box12112_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram88_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram89_run0 : Option (Grid 12) := box12112_14_gram89_run0Rows.map Grid.ofRows
private theorem box12112_14_gram89_run0_eq : (box12112_14_gram88_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram89_run0 := by decide +kernel

private theorem box12112_14_gram89_run : box12112_14_gram88_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram89_run0 :=
  box12112_14_gram89_run0_eq

private def box12112_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram89_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram89_left : Option (Grid 12) := box12112_14_gram89_leftRows.map Grid.ofRows
private theorem box12112_14_gram89_left_eq : splitChild? row12112Orientation.signs box12112_14_gram89_run0 0 0 2 3 (35287065292926) false = box12112_14_gram89_left := by decide +kernel

private def box12112_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram89_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram89_right : Option (Grid 12) := box12112_14_gram89_rightRows.map Grid.ofRows
private theorem box12112_14_gram89_right_eq : splitChild? row12112Orientation.signs box12112_14_gram89_run0 0 0 2 3 (35287065292926) true = box12112_14_gram89_right := by decide +kernel

private def box12112_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram89_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_14_gram90_run0 : Option (Grid 12) := box12112_14_gram90_run0Rows.map Grid.ofRows
private theorem box12112_14_gram90_run0_eq : (box12112_14_gram89_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_14_gram90_run0 := by decide +kernel

private theorem box12112_14_gram90_run : box12112_14_gram89_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_14_gram90_run0 :=
  box12112_14_gram90_run0_eq

private def box12112_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram90_run0 0 0 3 6 (-68654764114090) false).map Grid.toRows)
private def box12112_14_gram90_left : Option (Grid 12) := box12112_14_gram90_leftRows.map Grid.ofRows
private theorem box12112_14_gram90_left_eq : splitChild? row12112Orientation.signs box12112_14_gram90_run0 0 0 3 6 (-68654764114090) false = box12112_14_gram90_left := by decide +kernel

private def box12112_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram90_run0 0 0 3 6 (-68654764114090) true).map Grid.toRows)
private def box12112_14_gram90_right : Option (Grid 12) := box12112_14_gram90_rightRows.map Grid.ofRows
private theorem box12112_14_gram90_right_eq : splitChild? row12112Orientation.signs box12112_14_gram90_run0 0 0 3 6 (-68654764114090) true = box12112_14_gram90_right := by decide +kernel

private def box12112_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram90_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532))).map Grid.toRows)
private def box12112_14_gram91_run0 : Option (Grid 12) := box12112_14_gram91_run0Rows.map Grid.ofRows
private theorem box12112_14_gram91_run0_eq : (box12112_14_gram90_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532)) = box12112_14_gram91_run0 := by decide +kernel

private theorem box12112_14_gram91_run : box12112_14_gram90_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532) = box12112_14_gram91_run0 :=
  box12112_14_gram91_run0_eq

def box12112_14_gram91 : Tree 12 := .close 7 0x9286869592859563936286326532
private theorem box12112_14_gram91_checked : box12112_14_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram91_run (by decide +kernel)

private def box12112_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram90_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_14_gram92_run0 : Option (Grid 12) := box12112_14_gram92_run0Rows.map Grid.ofRows
private theorem box12112_14_gram92_run0_eq : (box12112_14_gram90_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_14_gram92_run0 := by decide +kernel

private theorem box12112_14_gram92_run : box12112_14_gram90_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_14_gram92_run0 :=
  box12112_14_gram92_run0_eq

private def box12112_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram92_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram92_left : Option (Grid 12) := box12112_14_gram92_leftRows.map Grid.ofRows
private theorem box12112_14_gram92_left_eq : splitChild? row12112Orientation.signs box12112_14_gram92_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram92_left := by decide +kernel

private def box12112_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram92_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram92_right : Option (Grid 12) := box12112_14_gram92_rightRows.map Grid.ofRows
private theorem box12112_14_gram92_right_eq : splitChild? row12112Orientation.signs box12112_14_gram92_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram92_right := by decide +kernel

private def box12112_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram92_left.bind (run row12112Orientation.signs 8 0x65939563958293629271928672838632))).map Grid.toRows)
private def box12112_14_gram93_run0 : Option (Grid 12) := box12112_14_gram93_run0Rows.map Grid.ofRows
private theorem box12112_14_gram93_run0_eq : (box12112_14_gram92_left.bind (run row12112Orientation.signs 8 0x65939563958293629271928672838632)) = box12112_14_gram93_run0 := by decide +kernel

private theorem box12112_14_gram93_run : box12112_14_gram92_left.bind (run row12112Orientation.signs 8 0x65939563958293629271928672838632) = box12112_14_gram93_run0 :=
  box12112_14_gram93_run0_eq

def box12112_14_gram93 : Tree 12 := .close 8 0x65939563958293629271928672838632
private theorem box12112_14_gram93_checked : box12112_14_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram93_run (by decide +kernel)

private def box12112_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram92_right.bind (run row12112Orientation.signs 5 0x92869285956353828632))).map Grid.toRows)
private def box12112_14_gram94_run0 : Option (Grid 12) := box12112_14_gram94_run0Rows.map Grid.ofRows
private theorem box12112_14_gram94_run0_eq : (box12112_14_gram92_right.bind (run row12112Orientation.signs 5 0x92869285956353828632)) = box12112_14_gram94_run0 := by decide +kernel

private theorem box12112_14_gram94_run : box12112_14_gram92_right.bind (run row12112Orientation.signs 5 0x92869285956353828632) = box12112_14_gram94_run0 :=
  box12112_14_gram94_run0_eq

def box12112_14_gram94 : Tree 12 := .close 5 0x92869285956353828632
private theorem box12112_14_gram94_checked : box12112_14_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram94_run (by decide +kernel)

def box12112_14_gram92 : Tree 12 := .split 2 0x86526532 2 8 (-148617386513094) box12112_14_gram93 box12112_14_gram94
private theorem box12112_14_gram92_checked : box12112_14_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram92_run box12112_14_gram92_left_eq box12112_14_gram92_right_eq box12112_14_gram93_checked box12112_14_gram94_checked

def box12112_14_gram90 : Tree 12 := .split 3 0x958292712130 3 6 (-68654764114090) box12112_14_gram91 box12112_14_gram92
private theorem box12112_14_gram90_checked : box12112_14_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram90_run box12112_14_gram90_left_eq box12112_14_gram90_right_eq box12112_14_gram91_checked box12112_14_gram92_checked

private def box12112_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_14_gram95_run0 : Option (Grid 12) := box12112_14_gram95_run0Rows.map Grid.ofRows
private theorem box12112_14_gram95_run0_eq : (box12112_14_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_14_gram95_run0 := by decide +kernel

private theorem box12112_14_gram95_run : box12112_14_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_14_gram95_run0 :=
  box12112_14_gram95_run0_eq

def box12112_14_gram95 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_14_gram95_checked : box12112_14_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram95_run (by decide +kernel)

def box12112_14_gram89 : Tree 12 := .split 1 0x7283 2 3 (35287065292926) box12112_14_gram90 box12112_14_gram95
private theorem box12112_14_gram89_checked : box12112_14_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram89_run box12112_14_gram89_left_eq box12112_14_gram89_right_eq box12112_14_gram90_checked box12112_14_gram95_checked

private def box12112_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram88_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram96_run0 : Option (Grid 12) := box12112_14_gram96_run0Rows.map Grid.ofRows
private theorem box12112_14_gram96_run0_eq : (box12112_14_gram88_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram96_run0 := by decide +kernel

private theorem box12112_14_gram96_run : box12112_14_gram88_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram96_run0 :=
  box12112_14_gram96_run0_eq

private def box12112_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram96_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram96_left : Option (Grid 12) := box12112_14_gram96_leftRows.map Grid.ofRows
private theorem box12112_14_gram96_left_eq : splitChild? row12112Orientation.signs box12112_14_gram96_run0 0 0 2 3 (35287065292926) false = box12112_14_gram96_left := by decide +kernel

private def box12112_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram96_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram96_right : Option (Grid 12) := box12112_14_gram96_rightRows.map Grid.ofRows
private theorem box12112_14_gram96_right_eq : splitChild? row12112Orientation.signs box12112_14_gram96_run0 0 0 2 3 (35287065292926) true = box12112_14_gram96_right := by decide +kernel

private def box12112_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram96_left.bind (run row12112Orientation.signs 3 0x538292712130))).map Grid.toRows)
private def box12112_14_gram97_run0 : Option (Grid 12) := box12112_14_gram97_run0Rows.map Grid.ofRows
private theorem box12112_14_gram97_run0_eq : (box12112_14_gram96_left.bind (run row12112Orientation.signs 3 0x538292712130)) = box12112_14_gram97_run0 := by decide +kernel

private theorem box12112_14_gram97_run : box12112_14_gram96_left.bind (run row12112Orientation.signs 3 0x538292712130) = box12112_14_gram97_run0 :=
  box12112_14_gram97_run0_eq

private def box12112_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram97_run0 0 0 3 6 (-68654764114090) false).map Grid.toRows)
private def box12112_14_gram97_left : Option (Grid 12) := box12112_14_gram97_leftRows.map Grid.ofRows
private theorem box12112_14_gram97_left_eq : splitChild? row12112Orientation.signs box12112_14_gram97_run0 0 0 3 6 (-68654764114090) false = box12112_14_gram97_left := by decide +kernel

private def box12112_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram97_run0 0 0 3 6 (-68654764114090) true).map Grid.toRows)
private def box12112_14_gram97_right : Option (Grid 12) := box12112_14_gram97_rightRows.map Grid.ofRows
private theorem box12112_14_gram97_right_eq : splitChild? row12112Orientation.signs box12112_14_gram97_run0 0 0 3 6 (-68654764114090) true = box12112_14_gram97_right := by decide +kernel

private def box12112_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_14_gram98_run0 : Option (Grid 12) := box12112_14_gram98_run0Rows.map Grid.ofRows
private theorem box12112_14_gram98_run0_eq : (box12112_14_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_14_gram98_run0 := by decide +kernel

private theorem box12112_14_gram98_run : box12112_14_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_14_gram98_run0 :=
  box12112_14_gram98_run0_eq

def box12112_14_gram98 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_14_gram98_checked : box12112_14_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram98_run (by decide +kernel)

private def box12112_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram97_right.bind (run row12112Orientation.signs 13 0x8296928692859563936286526598958692859563936286326532))).map Grid.toRows)
private def box12112_14_gram99_run0 : Option (Grid 12) := box12112_14_gram99_run0Rows.map Grid.ofRows
private theorem box12112_14_gram99_run0_eq : (box12112_14_gram97_right.bind (run row12112Orientation.signs 13 0x8296928692859563936286526598958692859563936286326532)) = box12112_14_gram99_run0 := by decide +kernel

private theorem box12112_14_gram99_run : box12112_14_gram97_right.bind (run row12112Orientation.signs 13 0x8296928692859563936286526598958692859563936286326532) = box12112_14_gram99_run0 :=
  box12112_14_gram99_run0_eq

def box12112_14_gram99 : Tree 12 := .close 13 0x8296928692859563936286526598958692859563936286326532
private theorem box12112_14_gram99_checked : box12112_14_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram99_run (by decide +kernel)

def box12112_14_gram97 : Tree 12 := .split 3 0x538292712130 3 6 (-68654764114090) box12112_14_gram98 box12112_14_gram99
private theorem box12112_14_gram97_checked : box12112_14_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram97_run box12112_14_gram97_left_eq box12112_14_gram97_right_eq box12112_14_gram98_checked box12112_14_gram99_checked

private def box12112_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram96_right.bind (run row12112Orientation.signs 16 0x9862865286326598829692859563956292639362865265329271728371322130))).map Grid.toRows)
private def box12112_14_gram100_run0 : Option (Grid 12) := box12112_14_gram100_run0Rows.map Grid.ofRows
private theorem box12112_14_gram100_run0_eq : (box12112_14_gram96_right.bind (run row12112Orientation.signs 16 0x9862865286326598829692859563956292639362865265329271728371322130)) = box12112_14_gram100_run0 := by decide +kernel

private theorem box12112_14_gram100_run : box12112_14_gram96_right.bind (run row12112Orientation.signs 16 0x9862865286326598829692859563956292639362865265329271728371322130) = box12112_14_gram100_run0 :=
  box12112_14_gram100_run0_eq

def box12112_14_gram100 : Tree 12 := .close 16 0x9862865286326598829692859563956292639362865265329271728371322130
private theorem box12112_14_gram100_checked : box12112_14_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram100_run (by decide +kernel)

def box12112_14_gram96 : Tree 12 := .split 1 0x7283 2 3 (35287065292926) box12112_14_gram97 box12112_14_gram100
private theorem box12112_14_gram96_checked : box12112_14_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram96_run box12112_14_gram96_left_eq box12112_14_gram96_right_eq box12112_14_gram97_checked box12112_14_gram100_checked

def box12112_14_gram88 : Tree 12 := .split 2 0x86737263 2 8 (-137029133327611) box12112_14_gram89 box12112_14_gram96
private theorem box12112_14_gram88_checked : box12112_14_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram88_run box12112_14_gram88_left_eq box12112_14_gram88_right_eq box12112_14_gram89_checked box12112_14_gram96_checked

private def box12112_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_14_gram101_run0 : Option (Grid 12) := box12112_14_gram101_run0Rows.map Grid.ofRows
private theorem box12112_14_gram101_run0_eq : (box12112_14_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_14_gram101_run0 := by decide +kernel

private theorem box12112_14_gram101_run : box12112_14_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_14_gram101_run0 :=
  box12112_14_gram101_run0_eq

private def box12112_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram101_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram101_left : Option (Grid 12) := box12112_14_gram101_leftRows.map Grid.ofRows
private theorem box12112_14_gram101_left_eq : splitChild? row12112Orientation.signs box12112_14_gram101_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram101_left := by decide +kernel

private def box12112_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram101_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram101_right : Option (Grid 12) := box12112_14_gram101_rightRows.map Grid.ofRows
private theorem box12112_14_gram101_right_eq : splitChild? row12112Orientation.signs box12112_14_gram101_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram101_right := by decide +kernel

private def box12112_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram101_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram102_run0 : Option (Grid 12) := box12112_14_gram102_run0Rows.map Grid.ofRows
private theorem box12112_14_gram102_run0_eq : (box12112_14_gram101_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram102_run0 := by decide +kernel

private theorem box12112_14_gram102_run : box12112_14_gram101_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram102_run0 :=
  box12112_14_gram102_run0_eq

private def box12112_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram102_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram102_left : Option (Grid 12) := box12112_14_gram102_leftRows.map Grid.ofRows
private theorem box12112_14_gram102_left_eq : splitChild? row12112Orientation.signs box12112_14_gram102_run0 0 0 2 3 (35287065292926) false = box12112_14_gram102_left := by decide +kernel

private def box12112_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram102_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram102_right : Option (Grid 12) := box12112_14_gram102_rightRows.map Grid.ofRows
private theorem box12112_14_gram102_right_eq : splitChild? row12112Orientation.signs box12112_14_gram102_run0 0 0 2 3 (35287065292926) true = box12112_14_gram102_right := by decide +kernel

private def box12112_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram102_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_14_gram103_run0 : Option (Grid 12) := box12112_14_gram103_run0Rows.map Grid.ofRows
private theorem box12112_14_gram103_run0_eq : (box12112_14_gram102_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_14_gram103_run0 := by decide +kernel

private theorem box12112_14_gram103_run : box12112_14_gram102_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_14_gram103_run0 :=
  box12112_14_gram103_run0_eq

private def box12112_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram103_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram103_left : Option (Grid 12) := box12112_14_gram103_leftRows.map Grid.ofRows
private theorem box12112_14_gram103_left_eq : splitChild? row12112Orientation.signs box12112_14_gram103_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram103_left := by decide +kernel

private def box12112_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram103_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram103_right : Option (Grid 12) := box12112_14_gram103_rightRows.map Grid.ofRows
private theorem box12112_14_gram103_right_eq : splitChild? row12112Orientation.signs box12112_14_gram103_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram103_right := by decide +kernel

private def box12112_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram103_left.bind (run row12112Orientation.signs 4 0x9362927191726532))).map Grid.toRows)
private def box12112_14_gram104_run0 : Option (Grid 12) := box12112_14_gram104_run0Rows.map Grid.ofRows
private theorem box12112_14_gram104_run0_eq : (box12112_14_gram103_left.bind (run row12112Orientation.signs 4 0x9362927191726532)) = box12112_14_gram104_run0 := by decide +kernel

private theorem box12112_14_gram104_run : box12112_14_gram103_left.bind (run row12112Orientation.signs 4 0x9362927191726532) = box12112_14_gram104_run0 :=
  box12112_14_gram104_run0_eq

private def box12112_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram104_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram104_left : Option (Grid 12) := box12112_14_gram104_leftRows.map Grid.ofRows
private theorem box12112_14_gram104_left_eq : splitChild? row12112Orientation.signs box12112_14_gram104_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram104_left := by decide +kernel

private def box12112_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram104_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram104_right : Option (Grid 12) := box12112_14_gram104_rightRows.map Grid.ofRows
private theorem box12112_14_gram104_right_eq : splitChild? row12112Orientation.signs box12112_14_gram104_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram104_right := by decide +kernel

private def box12112_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram104_left.bind (run row12112Orientation.signs 7 0x9172927671329286768372838632))).map Grid.toRows)
private def box12112_14_gram105_run0 : Option (Grid 12) := box12112_14_gram105_run0Rows.map Grid.ofRows
private theorem box12112_14_gram105_run0_eq : (box12112_14_gram104_left.bind (run row12112Orientation.signs 7 0x9172927671329286768372838632)) = box12112_14_gram105_run0 := by decide +kernel

private theorem box12112_14_gram105_run : box12112_14_gram104_left.bind (run row12112Orientation.signs 7 0x9172927671329286768372838632) = box12112_14_gram105_run0 :=
  box12112_14_gram105_run0_eq

private def box12112_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram105_run0 0 0 2 3 (28216833382853) false).map Grid.toRows)
private def box12112_14_gram105_left : Option (Grid 12) := box12112_14_gram105_leftRows.map Grid.ofRows
private theorem box12112_14_gram105_left_eq : splitChild? row12112Orientation.signs box12112_14_gram105_run0 0 0 2 3 (28216833382853) false = box12112_14_gram105_left := by decide +kernel

private def box12112_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram105_run0 0 0 2 3 (28216833382853) true).map Grid.toRows)
private def box12112_14_gram105_right : Option (Grid 12) := box12112_14_gram105_rightRows.map Grid.ofRows
private theorem box12112_14_gram105_right_eq : splitChild? row12112Orientation.signs box12112_14_gram105_run0 0 0 2 3 (28216833382853) true = box12112_14_gram105_right := by decide +kernel

private def box12112_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram105_left.bind (run row12112Orientation.signs 4 0x9285956353826532))).map Grid.toRows)
private def box12112_14_gram106_run0 : Option (Grid 12) := box12112_14_gram106_run0Rows.map Grid.ofRows
private theorem box12112_14_gram106_run0_eq : (box12112_14_gram105_left.bind (run row12112Orientation.signs 4 0x9285956353826532)) = box12112_14_gram106_run0 := by decide +kernel

private theorem box12112_14_gram106_run : box12112_14_gram105_left.bind (run row12112Orientation.signs 4 0x9285956353826532) = box12112_14_gram106_run0 :=
  box12112_14_gram106_run0_eq

def box12112_14_gram106 : Tree 12 := .close 4 0x9285956353826532
private theorem box12112_14_gram106_checked : box12112_14_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram106_run (by decide +kernel)

private def box12112_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram105_right.bind (run row12112Orientation.signs 6 0x986386929362863292712130))).map Grid.toRows)
private def box12112_14_gram107_run0 : Option (Grid 12) := box12112_14_gram107_run0Rows.map Grid.ofRows
private theorem box12112_14_gram107_run0_eq : (box12112_14_gram105_right.bind (run row12112Orientation.signs 6 0x986386929362863292712130)) = box12112_14_gram107_run0 := by decide +kernel

private theorem box12112_14_gram107_run : box12112_14_gram105_right.bind (run row12112Orientation.signs 6 0x986386929362863292712130) = box12112_14_gram107_run0 :=
  box12112_14_gram107_run0_eq

def box12112_14_gram107 : Tree 12 := .close 6 0x986386929362863292712130
private theorem box12112_14_gram107_checked : box12112_14_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram107_run (by decide +kernel)

def box12112_14_gram105 : Tree 12 := .split 7 0x9172927671329286768372838632 2 3 (28216833382853) box12112_14_gram106 box12112_14_gram107
private theorem box12112_14_gram105_checked : box12112_14_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram105_run box12112_14_gram105_left_eq box12112_14_gram105_right_eq box12112_14_gram106_checked box12112_14_gram107_checked

private def box12112_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram104_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_14_gram108_run0 : Option (Grid 12) := box12112_14_gram108_run0Rows.map Grid.ofRows
private theorem box12112_14_gram108_run0_eq : (box12112_14_gram104_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_14_gram108_run0 := by decide +kernel

private theorem box12112_14_gram108_run : box12112_14_gram104_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_14_gram108_run0 :=
  box12112_14_gram108_run0_eq

def box12112_14_gram108 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_14_gram108_checked : box12112_14_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram108_run (by decide +kernel)

def box12112_14_gram104 : Tree 12 := .split 4 0x9362927191726532 2 8 (-148617386513094) box12112_14_gram105 box12112_14_gram108
private theorem box12112_14_gram104_checked : box12112_14_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram104_run box12112_14_gram104_left_eq box12112_14_gram104_right_eq box12112_14_gram105_checked box12112_14_gram108_checked

private def box12112_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram103_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_14_gram109_run0 : Option (Grid 12) := box12112_14_gram109_run0Rows.map Grid.ofRows
private theorem box12112_14_gram109_run0_eq : (box12112_14_gram103_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_14_gram109_run0 := by decide +kernel

private theorem box12112_14_gram109_run : box12112_14_gram103_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_14_gram109_run0 :=
  box12112_14_gram109_run0_eq

private def box12112_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram109_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram109_left : Option (Grid 12) := box12112_14_gram109_leftRows.map Grid.ofRows
private theorem box12112_14_gram109_left_eq : splitChild? row12112Orientation.signs box12112_14_gram109_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram109_left := by decide +kernel

private def box12112_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram109_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram109_right : Option (Grid 12) := box12112_14_gram109_rightRows.map Grid.ofRows
private theorem box12112_14_gram109_right_eq : splitChild? row12112Orientation.signs box12112_14_gram109_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram109_right := by decide +kernel

private def box12112_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram109_left.bind (run row12112Orientation.signs 6 0x936595829271928672838632))).map Grid.toRows)
private def box12112_14_gram110_run0 : Option (Grid 12) := box12112_14_gram110_run0Rows.map Grid.ofRows
private theorem box12112_14_gram110_run0_eq : (box12112_14_gram109_left.bind (run row12112Orientation.signs 6 0x936595829271928672838632)) = box12112_14_gram110_run0 := by decide +kernel

private theorem box12112_14_gram110_run : box12112_14_gram109_left.bind (run row12112Orientation.signs 6 0x936595829271928672838632) = box12112_14_gram110_run0 :=
  box12112_14_gram110_run0_eq

private def box12112_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram110_run0 0 0 2 3 (28216833382853) false).map Grid.toRows)
private def box12112_14_gram110_left : Option (Grid 12) := box12112_14_gram110_leftRows.map Grid.ofRows
private theorem box12112_14_gram110_left_eq : splitChild? row12112Orientation.signs box12112_14_gram110_run0 0 0 2 3 (28216833382853) false = box12112_14_gram110_left := by decide +kernel

private def box12112_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram110_run0 0 0 2 3 (28216833382853) true).map Grid.toRows)
private def box12112_14_gram110_right : Option (Grid 12) := box12112_14_gram110_rightRows.map Grid.ofRows
private theorem box12112_14_gram110_right_eq : splitChild? row12112Orientation.signs box12112_14_gram110_run0 0 0 2 3 (28216833382853) true = box12112_14_gram110_right := by decide +kernel

private def box12112_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram110_left.bind (run row12112Orientation.signs 6 0x986286328296926393629283))).map Grid.toRows)
private def box12112_14_gram111_run0 : Option (Grid 12) := box12112_14_gram111_run0Rows.map Grid.ofRows
private theorem box12112_14_gram111_run0_eq : (box12112_14_gram110_left.bind (run row12112Orientation.signs 6 0x986286328296926393629283)) = box12112_14_gram111_run0 := by decide +kernel

private theorem box12112_14_gram111_run : box12112_14_gram110_left.bind (run row12112Orientation.signs 6 0x986286328296926393629283) = box12112_14_gram111_run0 :=
  box12112_14_gram111_run0_eq

def box12112_14_gram111 : Tree 12 := .close 6 0x986286328296926393629283
private theorem box12112_14_gram111_checked : box12112_14_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram111_run (by decide +kernel)

private def box12112_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram110_right.bind (run row12112Orientation.signs 5 0x82969263863292712130))).map Grid.toRows)
private def box12112_14_gram112_run0 : Option (Grid 12) := box12112_14_gram112_run0Rows.map Grid.ofRows
private theorem box12112_14_gram112_run0_eq : (box12112_14_gram110_right.bind (run row12112Orientation.signs 5 0x82969263863292712130)) = box12112_14_gram112_run0 := by decide +kernel

private theorem box12112_14_gram112_run : box12112_14_gram110_right.bind (run row12112Orientation.signs 5 0x82969263863292712130) = box12112_14_gram112_run0 :=
  box12112_14_gram112_run0_eq

def box12112_14_gram112 : Tree 12 := .close 5 0x82969263863292712130
private theorem box12112_14_gram112_checked : box12112_14_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram112_run (by decide +kernel)

def box12112_14_gram110 : Tree 12 := .split 6 0x936595829271928672838632 2 3 (28216833382853) box12112_14_gram111 box12112_14_gram112
private theorem box12112_14_gram110_checked : box12112_14_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram110_run box12112_14_gram110_left_eq box12112_14_gram110_right_eq box12112_14_gram111_checked box12112_14_gram112_checked

private def box12112_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram109_right.bind (run row12112Orientation.signs 30 0xb194b963b972b3729172b962b1327296928576b39563b2639582b372b26392639283b3729365b263b1639582b37265329286b2767683728353828632))).map Grid.toRows)
private def box12112_14_gram113_run0 : Option (Grid 12) := box12112_14_gram113_run0Rows.map Grid.ofRows
private theorem box12112_14_gram113_run0_eq : (box12112_14_gram109_right.bind (run row12112Orientation.signs 30 0xb194b963b972b3729172b962b1327296928576b39563b2639582b372b26392639283b3729365b263b1639582b37265329286b2767683728353828632)) = box12112_14_gram113_run0 := by decide +kernel

private theorem box12112_14_gram113_run : box12112_14_gram109_right.bind (run row12112Orientation.signs 30 0xb194b963b972b3729172b962b1327296928576b39563b2639582b372b26392639283b3729365b263b1639582b37265329286b2767683728353828632) = box12112_14_gram113_run0 :=
  box12112_14_gram113_run0_eq

def box12112_14_gram113 : Tree 12 := .close 30 0xb194b963b972b3729172b962b1327296928576b39563b2639582b372b26392639283b3729365b263b1639582b37265329286b2767683728353828632
private theorem box12112_14_gram113_checked : box12112_14_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram113_run (by decide +kernel)

def box12112_14_gram109 : Tree 12 := .split 3 0x865265326132 2 8 (-148617386513094) box12112_14_gram110 box12112_14_gram113
private theorem box12112_14_gram109_checked : box12112_14_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram109_run box12112_14_gram109_left_eq box12112_14_gram109_right_eq box12112_14_gram110_checked box12112_14_gram113_checked

def box12112_14_gram103 : Tree 12 := .split 3 0x865265322130 3 6 (-44723162674560) box12112_14_gram104 box12112_14_gram109
private theorem box12112_14_gram103_checked : box12112_14_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram103_run box12112_14_gram103_left_eq box12112_14_gram103_right_eq box12112_14_gram104_checked box12112_14_gram109_checked

private def box12112_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram102_right.bind (run row12112Orientation.signs 24 0x713270327285958275327285926375329271728575327132752172839183726393625162863281326132513292712130))).map Grid.toRows)
private def box12112_14_gram114_run0 : Option (Grid 12) := box12112_14_gram114_run0Rows.map Grid.ofRows
private theorem box12112_14_gram114_run0_eq : (box12112_14_gram102_right.bind (run row12112Orientation.signs 24 0x713270327285958275327285926375329271728575327132752172839183726393625162863281326132513292712130)) = box12112_14_gram114_run0 := by decide +kernel

private theorem box12112_14_gram114_run : box12112_14_gram102_right.bind (run row12112Orientation.signs 24 0x713270327285958275327285926375329271728575327132752172839183726393625162863281326132513292712130) = box12112_14_gram114_run0 :=
  box12112_14_gram114_run0_eq

private def box12112_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram114_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram114_left : Option (Grid 12) := box12112_14_gram114_leftRows.map Grid.ofRows
private theorem box12112_14_gram114_left_eq : splitChild? row12112Orientation.signs box12112_14_gram114_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram114_left := by decide +kernel

private def box12112_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram114_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram114_right : Option (Grid 12) := box12112_14_gram114_rightRows.map Grid.ofRows
private theorem box12112_14_gram114_right_eq : splitChild? row12112Orientation.signs box12112_14_gram114_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram114_right := by decide +kernel

private def box12112_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram114_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532))).map Grid.toRows)
private def box12112_14_gram115_run0 : Option (Grid 12) := box12112_14_gram115_run0Rows.map Grid.ofRows
private theorem box12112_14_gram115_run0_eq : (box12112_14_gram114_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532)) = box12112_14_gram115_run0 := by decide +kernel

private theorem box12112_14_gram115_run : box12112_14_gram114_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532) = box12112_14_gram115_run0 :=
  box12112_14_gram115_run0_eq

def box12112_14_gram115 : Tree 12 := .close 7 0x9286869592859563956286326532
private theorem box12112_14_gram115_checked : box12112_14_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram115_run (by decide +kernel)

private def box12112_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram114_right.bind (run row12112Orientation.signs 8 0x50328673926350639362906265326032))).map Grid.toRows)
private def box12112_14_gram116_run0 : Option (Grid 12) := box12112_14_gram116_run0Rows.map Grid.ofRows
private theorem box12112_14_gram116_run0_eq : (box12112_14_gram114_right.bind (run row12112Orientation.signs 8 0x50328673926350639362906265326032)) = box12112_14_gram116_run0 := by decide +kernel

private theorem box12112_14_gram116_run : box12112_14_gram114_right.bind (run row12112Orientation.signs 8 0x50328673926350639362906265326032) = box12112_14_gram116_run0 :=
  box12112_14_gram116_run0_eq

private def box12112_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram116_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram116_left : Option (Grid 12) := box12112_14_gram116_leftRows.map Grid.ofRows
private theorem box12112_14_gram116_left_eq : splitChild? row12112Orientation.signs box12112_14_gram116_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram116_left := by decide +kernel

private def box12112_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram116_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram116_right : Option (Grid 12) := box12112_14_gram116_rightRows.map Grid.ofRows
private theorem box12112_14_gram116_right_eq : splitChild? row12112Orientation.signs box12112_14_gram116_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram116_right := by decide +kernel

private def box12112_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram116_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_14_gram117_run0 : Option (Grid 12) := box12112_14_gram117_run0Rows.map Grid.ofRows
private theorem box12112_14_gram117_run0_eq : (box12112_14_gram116_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_14_gram117_run0 := by decide +kernel

private theorem box12112_14_gram117_run : box12112_14_gram116_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_14_gram117_run0 :=
  box12112_14_gram117_run0_eq

def box12112_14_gram117 : Tree 12 := .close 2 0x82968632
private theorem box12112_14_gram117_checked : box12112_14_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram117_run (by decide +kernel)

private def box12112_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram116_right.bind (run row12112Orientation.signs 22 0x9286928595638692658295629362863286908296928690658692958295629071928691835082865280528132))).map Grid.toRows)
private def box12112_14_gram118_run0 : Option (Grid 12) := box12112_14_gram118_run0Rows.map Grid.ofRows
private theorem box12112_14_gram118_run0_eq : (box12112_14_gram116_right.bind (run row12112Orientation.signs 22 0x9286928595638692658295629362863286908296928690658692958295629071928691835082865280528132)) = box12112_14_gram118_run0 := by decide +kernel

private theorem box12112_14_gram118_run : box12112_14_gram116_right.bind (run row12112Orientation.signs 22 0x9286928595638692658295629362863286908296928690658692958295629071928691835082865280528132) = box12112_14_gram118_run0 :=
  box12112_14_gram118_run0_eq

def box12112_14_gram118 : Tree 12 := .close 22 0x9286928595638692658295629362863286908296928690658692958295629071928691835082865280528132
private theorem box12112_14_gram118_checked : box12112_14_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram118_run (by decide +kernel)

def box12112_14_gram116 : Tree 12 := .split 8 0x50328673926350639362906265326032 2 8 (-148617386513094) box12112_14_gram117 box12112_14_gram118
private theorem box12112_14_gram116_checked : box12112_14_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram116_run box12112_14_gram116_left_eq box12112_14_gram116_right_eq box12112_14_gram117_checked box12112_14_gram118_checked

def box12112_14_gram114 : Tree 12 := .split 24 0x713270327285958275327285926375329271728575327132752172839183726393625162863281326132513292712130 3 6 (-44723162674560) box12112_14_gram115 box12112_14_gram116
private theorem box12112_14_gram114_checked : box12112_14_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram114_run box12112_14_gram114_left_eq box12112_14_gram114_right_eq box12112_14_gram115_checked box12112_14_gram116_checked

def box12112_14_gram102 : Tree 12 := .split 1 0x7283 2 3 (35287065292926) box12112_14_gram103 box12112_14_gram114
private theorem box12112_14_gram102_checked : box12112_14_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram102_run box12112_14_gram102_left_eq box12112_14_gram102_right_eq box12112_14_gram103_checked box12112_14_gram114_checked

private def box12112_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram101_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_14_gram119_run0 : Option (Grid 12) := box12112_14_gram119_run0Rows.map Grid.ofRows
private theorem box12112_14_gram119_run0_eq : (box12112_14_gram101_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_14_gram119_run0 := by decide +kernel

private theorem box12112_14_gram119_run : box12112_14_gram101_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_14_gram119_run0 :=
  box12112_14_gram119_run0_eq

private def box12112_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram119_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram119_left : Option (Grid 12) := box12112_14_gram119_leftRows.map Grid.ofRows
private theorem box12112_14_gram119_left_eq : splitChild? row12112Orientation.signs box12112_14_gram119_run0 0 0 2 3 (35287065292926) false = box12112_14_gram119_left := by decide +kernel

private def box12112_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram119_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram119_right : Option (Grid 12) := box12112_14_gram119_rightRows.map Grid.ofRows
private theorem box12112_14_gram119_right_eq : splitChild? row12112Orientation.signs box12112_14_gram119_run0 0 0 2 3 (35287065292926) true = box12112_14_gram119_right := by decide +kernel

private def box12112_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram119_left.bind (run row12112Orientation.signs 32 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b83240314310b263b37240314298b2639263b372936243819283b2635163b372936265328132513242109286b276b165768372838163516353825162863261322130))).map Grid.toRows)
private def box12112_14_gram120_run0 : Option (Grid 12) := box12112_14_gram120_run0Rows.map Grid.ofRows
private theorem box12112_14_gram120_run0_eq : (box12112_14_gram119_left.bind (run row12112Orientation.signs 32 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b83240314310b263b37240314298b2639263b372936243819283b2635163b372936265328132513242109286b276b165768372838163516353825162863261322130)) = box12112_14_gram120_run0 := by decide +kernel

private def box12112_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram120_run0.bind (run row12112Orientation.signs 32 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b832))).map Grid.toRows)
private def box12112_14_gram120_run32 : Option (Grid 12) := box12112_14_gram120_run32Rows.map Grid.ofRows
private theorem box12112_14_gram120_run32_eq : (box12112_14_gram120_run0.bind (run row12112Orientation.signs 32 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b832)) = box12112_14_gram120_run32 := by decide +kernel

private def box12112_14_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram120_run32.bind (run row12112Orientation.signs 30 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263))).map Grid.toRows)
private def box12112_14_gram120_run64 : Option (Grid 12) := box12112_14_gram120_run64Rows.map Grid.ofRows
private theorem box12112_14_gram120_run64_eq : (box12112_14_gram120_run32.bind (run row12112Orientation.signs 30 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263)) = box12112_14_gram120_run64 := by decide +kernel

private theorem box12112_14_gram120_run : box12112_14_gram119_left.bind (run row12112Orientation.signs 94 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b83240314310b263b37240314298b2639263b372936243819283b2635163b372936265328132513242109286b276b165768372838163516353825162863261322130) = box12112_14_gram120_run64 :=
  run_from_eq row12112Orientation.signs 32 62 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b83240314310b263b37240314298b2639263b372936243819283b2635163b372936265328132513242109286b276b165768372838163516353825162863261322130 box12112_14_gram120_run0_eq (run_from_eq row12112Orientation.signs 32 30 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b832 box12112_14_gram120_run32_eq (box12112_14_gram120_run64_eq))

private def box12112_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram120_run64 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram120_left : Option (Grid 12) := box12112_14_gram120_leftRows.map Grid.ofRows
private theorem box12112_14_gram120_left_eq : splitChild? row12112Orientation.signs box12112_14_gram120_run64 0 0 3 6 (-44723162674560) false = box12112_14_gram120_left := by decide +kernel

private def box12112_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram120_run64 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram120_right : Option (Grid 12) := box12112_14_gram120_rightRows.map Grid.ofRows
private theorem box12112_14_gram120_right_eq : splitChild? row12112Orientation.signs box12112_14_gram120_run64 0 0 3 6 (-44723162674560) true = box12112_14_gram120_right := by decide +kernel

private def box12112_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram120_left.bind (run row12112Orientation.signs 8 0x92869276768386738692927676b39263))).map Grid.toRows)
private def box12112_14_gram121_run0 : Option (Grid 12) := box12112_14_gram121_run0Rows.map Grid.ofRows
private theorem box12112_14_gram121_run0_eq : (box12112_14_gram120_left.bind (run row12112Orientation.signs 8 0x92869276768386738692927676b39263)) = box12112_14_gram121_run0 := by decide +kernel

private theorem box12112_14_gram121_run : box12112_14_gram120_left.bind (run row12112Orientation.signs 8 0x92869276768386738692927676b39263) = box12112_14_gram121_run0 :=
  box12112_14_gram121_run0_eq

def box12112_14_gram121 : Tree 12 := .close 8 0x92869276768386738692927676b39263
private theorem box12112_14_gram121_checked : box12112_14_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram121_run (by decide +kernel)

private def box12112_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram120_right.bind (run row12112Orientation.signs 30 0xb1a4a154b4635463645343b2b3726532b432b13251324231431054bab3874296538692868673b863b563b2637263b453645343b28632653242514031))).map Grid.toRows)
private def box12112_14_gram122_run0 : Option (Grid 12) := box12112_14_gram122_run0Rows.map Grid.ofRows
private theorem box12112_14_gram122_run0_eq : (box12112_14_gram120_right.bind (run row12112Orientation.signs 30 0xb1a4a154b4635463645343b2b3726532b432b13251324231431054bab3874296538692868673b863b563b2637263b453645343b28632653242514031)) = box12112_14_gram122_run0 := by decide +kernel

private theorem box12112_14_gram122_run : box12112_14_gram120_right.bind (run row12112Orientation.signs 30 0xb1a4a154b4635463645343b2b3726532b432b13251324231431054bab3874296538692868673b863b563b2637263b453645343b28632653242514031) = box12112_14_gram122_run0 :=
  box12112_14_gram122_run0_eq

def box12112_14_gram122 : Tree 12 := .close 30 0xb1a4a154b4635463645343b2b3726532b432b13251324231431054bab3874296538692868673b863b563b2637263b453645343b28632653242514031
private theorem box12112_14_gram122_checked : box12112_14_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram122_run (by decide +kernel)

def box12112_14_gram120 : Tree 12 := .split 94 0x54bab38776b3b873b45343b2b832b532425154bab387b873b263b832b532b432425154bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b83240314310b387b873b263b83240314310b387b873b263b372b83240314310b263b37240314298b2639263b372936243819283b2635163b372936265328132513242109286b276b165768372838163516353825162863261322130 3 6 (-44723162674560) box12112_14_gram121 box12112_14_gram122
private theorem box12112_14_gram120_checked : box12112_14_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram120_run box12112_14_gram120_left_eq box12112_14_gram120_right_eq box12112_14_gram121_checked box12112_14_gram122_checked

private def box12112_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram119_right.bind (run row12112Orientation.signs 9 0x927172838163538251628632613251322130))).map Grid.toRows)
private def box12112_14_gram123_run0 : Option (Grid 12) := box12112_14_gram123_run0Rows.map Grid.ofRows
private theorem box12112_14_gram123_run0_eq : (box12112_14_gram119_right.bind (run row12112Orientation.signs 9 0x927172838163538251628632613251322130)) = box12112_14_gram123_run0 := by decide +kernel

private theorem box12112_14_gram123_run : box12112_14_gram119_right.bind (run row12112Orientation.signs 9 0x927172838163538251628632613251322130) = box12112_14_gram123_run0 :=
  box12112_14_gram123_run0_eq

private def box12112_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram123_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram123_left : Option (Grid 12) := box12112_14_gram123_leftRows.map Grid.ofRows
private theorem box12112_14_gram123_left_eq : splitChild? row12112Orientation.signs box12112_14_gram123_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram123_left := by decide +kernel

private def box12112_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram123_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram123_right : Option (Grid 12) := box12112_14_gram123_rightRows.map Grid.ofRows
private theorem box12112_14_gram123_right_eq : splitChild? row12112Orientation.signs box12112_14_gram123_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram123_right := by decide +kernel

private def box12112_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram123_left.bind (run row12112Orientation.signs 24 0x865286906598829692869285956386529052503265985398928595639582956293629286926350639362863265326032))).map Grid.toRows)
private def box12112_14_gram124_run0 : Option (Grid 12) := box12112_14_gram124_run0Rows.map Grid.ofRows
private theorem box12112_14_gram124_run0_eq : (box12112_14_gram123_left.bind (run row12112Orientation.signs 24 0x865286906598829692869285956386529052503265985398928595639582956293629286926350639362863265326032)) = box12112_14_gram124_run0 := by decide +kernel

private theorem box12112_14_gram124_run : box12112_14_gram123_left.bind (run row12112Orientation.signs 24 0x865286906598829692869285956386529052503265985398928595639582956293629286926350639362863265326032) = box12112_14_gram124_run0 :=
  box12112_14_gram124_run0_eq

def box12112_14_gram124 : Tree 12 := .close 24 0x865286906598829692869285956386529052503265985398928595639582956293629286926350639362863265326032
private theorem box12112_14_gram124_checked : box12112_14_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram124_run (by decide +kernel)

private def box12112_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram123_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_14_gram125_run0 : Option (Grid 12) := box12112_14_gram125_run0Rows.map Grid.ofRows
private theorem box12112_14_gram125_run0_eq : (box12112_14_gram123_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276b16576838632)) = box12112_14_gram125_run0 := by decide +kernel

private theorem box12112_14_gram125_run : box12112_14_gram123_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276b16576838632) = box12112_14_gram125_run0 :=
  box12112_14_gram125_run0_eq

private def box12112_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram125_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram125_left : Option (Grid 12) := box12112_14_gram125_leftRows.map Grid.ofRows
private theorem box12112_14_gram125_left_eq : splitChild? row12112Orientation.signs box12112_14_gram125_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram125_left := by decide +kernel

private def box12112_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram125_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram125_right : Option (Grid 12) := box12112_14_gram125_rightRows.map Grid.ofRows
private theorem box12112_14_gram125_right_eq : splitChild? row12112Orientation.signs box12112_14_gram125_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram125_right := by decide +kernel

private def box12112_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram125_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632))).map Grid.toRows)
private def box12112_14_gram126_run0 : Option (Grid 12) := box12112_14_gram126_run0Rows.map Grid.ofRows
private theorem box12112_14_gram126_run0_eq : (box12112_14_gram125_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632)) = box12112_14_gram126_run0 := by decide +kernel

private theorem box12112_14_gram126_run : box12112_14_gram125_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632) = box12112_14_gram126_run0 :=
  box12112_14_gram126_run0_eq

def box12112_14_gram126 : Tree 12 := .close 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632
private theorem box12112_14_gram126_checked : box12112_14_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram126_run (by decide +kernel)

private def box12112_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram125_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563a1829182b3726532b1325132a251b3879286a8b57283b873b563b263658253825182b372b8328632b5328132))).map Grid.toRows)
private def box12112_14_gram127_run0 : Option (Grid 12) := box12112_14_gram127_run0Rows.map Grid.ofRows
private theorem box12112_14_gram127_run0_eq : (box12112_14_gram125_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563a1829182b3726532b1325132a251b3879286a8b57283b873b563b263658253825182b372b8328632b5328132)) = box12112_14_gram127_run0 := by decide +kernel

private theorem box12112_14_gram127_run : box12112_14_gram125_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563a1829182b3726532b1325132a251b3879286a8b57283b873b563b263658253825182b372b8328632b5328132) = box12112_14_gram127_run0 :=
  box12112_14_gram127_run0_eq

def box12112_14_gram127 : Tree 12 := .close 25 0xb1a5a194b563a1829182b3726532b1325132a251b3879286a8b57283b873b563b263658253825182b372b8328632b5328132
private theorem box12112_14_gram127_checked : box12112_14_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram127_run (by decide +kernel)

def box12112_14_gram125 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b276b16576838632 2 8 (-125440880142128) box12112_14_gram126 box12112_14_gram127
private theorem box12112_14_gram125_checked : box12112_14_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram125_run box12112_14_gram125_left_eq box12112_14_gram125_right_eq box12112_14_gram126_checked box12112_14_gram127_checked

def box12112_14_gram123 : Tree 12 := .split 9 0x927172838163538251628632613251322130 3 6 (-44723162674560) box12112_14_gram124 box12112_14_gram125
private theorem box12112_14_gram123_checked : box12112_14_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram123_run box12112_14_gram123_left_eq box12112_14_gram123_right_eq box12112_14_gram124_checked box12112_14_gram125_checked

def box12112_14_gram119 : Tree 12 := .split 1 0x8652 2 3 (35287065292926) box12112_14_gram120 box12112_14_gram123
private theorem box12112_14_gram119_checked : box12112_14_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram119_run box12112_14_gram119_left_eq box12112_14_gram119_right_eq box12112_14_gram120_checked box12112_14_gram123_checked

def box12112_14_gram101 : Tree 12 := .split 3 0x726365326130 2 8 (-137029133327611) box12112_14_gram102 box12112_14_gram119
private theorem box12112_14_gram101_checked : box12112_14_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram101_run box12112_14_gram101_left_eq box12112_14_gram101_right_eq box12112_14_gram102_checked box12112_14_gram119_checked

def box12112_14_gram87 : Tree 12 := .split 1 0x6032 3 6 (-56688963394325) box12112_14_gram88 box12112_14_gram101
private theorem box12112_14_gram87_checked : box12112_14_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram87_run box12112_14_gram87_left_eq box12112_14_gram87_right_eq box12112_14_gram88_checked box12112_14_gram101_checked

private def box12112_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_14_gram128_run0 : Option (Grid 12) := box12112_14_gram128_run0Rows.map Grid.ofRows
private theorem box12112_14_gram128_run0_eq : (box12112_14_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_14_gram128_run0 := by decide +kernel

private theorem box12112_14_gram128_run : box12112_14_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_14_gram128_run0 :=
  box12112_14_gram128_run0_eq

private def box12112_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram128_run0 0 0 3 6 (-56688963394325) false).map Grid.toRows)
private def box12112_14_gram128_left : Option (Grid 12) := box12112_14_gram128_leftRows.map Grid.ofRows
private theorem box12112_14_gram128_left_eq : splitChild? row12112Orientation.signs box12112_14_gram128_run0 0 0 3 6 (-56688963394325) false = box12112_14_gram128_left := by decide +kernel

private def box12112_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram128_run0 0 0 3 6 (-56688963394325) true).map Grid.toRows)
private def box12112_14_gram128_right : Option (Grid 12) := box12112_14_gram128_rightRows.map Grid.ofRows
private theorem box12112_14_gram128_right_eq : splitChild? row12112Orientation.signs box12112_14_gram128_run0 0 0 3 6 (-56688963394325) true = box12112_14_gram128_right := by decide +kernel

private def box12112_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram128_left.bind (run row12112Orientation.signs 25 0x9285926595639582658295629362927165988296928672838632713292718296728391728632829686737263956286326532))).map Grid.toRows)
private def box12112_14_gram129_run0 : Option (Grid 12) := box12112_14_gram129_run0Rows.map Grid.ofRows
private theorem box12112_14_gram129_run0_eq : (box12112_14_gram128_left.bind (run row12112Orientation.signs 25 0x9285926595639582658295629362927165988296928672838632713292718296728391728632829686737263956286326532)) = box12112_14_gram129_run0 := by decide +kernel

private theorem box12112_14_gram129_run : box12112_14_gram128_left.bind (run row12112Orientation.signs 25 0x9285926595639582658295629362927165988296928672838632713292718296728391728632829686737263956286326532) = box12112_14_gram129_run0 :=
  box12112_14_gram129_run0_eq

def box12112_14_gram129 : Tree 12 := .close 25 0x9285926595639582658295629362927165988296928672838632713292718296728391728632829686737263956286326532
private theorem box12112_14_gram129_checked : box12112_14_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram129_run (by decide +kernel)

private def box12112_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram128_right.bind (run row12112Orientation.signs 5 0x51208673506365326130))).map Grid.toRows)
private def box12112_14_gram130_run0 : Option (Grid 12) := box12112_14_gram130_run0Rows.map Grid.ofRows
private theorem box12112_14_gram130_run0_eq : (box12112_14_gram128_right.bind (run row12112Orientation.signs 5 0x51208673506365326130)) = box12112_14_gram130_run0 := by decide +kernel

private theorem box12112_14_gram130_run : box12112_14_gram128_right.bind (run row12112Orientation.signs 5 0x51208673506365326130) = box12112_14_gram130_run0 :=
  box12112_14_gram130_run0_eq

private def box12112_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram130_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram130_left : Option (Grid 12) := box12112_14_gram130_leftRows.map Grid.ofRows
private theorem box12112_14_gram130_left_eq : splitChild? row12112Orientation.signs box12112_14_gram130_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram130_left := by decide +kernel

private def box12112_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram130_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram130_right : Option (Grid 12) := box12112_14_gram130_rightRows.map Grid.ofRows
private theorem box12112_14_gram130_right_eq : splitChild? row12112Orientation.signs box12112_14_gram130_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram130_right := by decide +kernel

private def box12112_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram130_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632))).map Grid.toRows)
private def box12112_14_gram131_run0 : Option (Grid 12) := box12112_14_gram131_run0Rows.map Grid.ofRows
private theorem box12112_14_gram131_run0_eq : (box12112_14_gram130_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632)) = box12112_14_gram131_run0 := by decide +kernel

private theorem box12112_14_gram131_run : box12112_14_gram130_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632) = box12112_14_gram131_run0 :=
  box12112_14_gram131_run0_eq

def box12112_14_gram131 : Tree 12 := .close 8 0x92868692863292718296928672838632
private theorem box12112_14_gram131_checked : box12112_14_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram131_run (by decide +kernel)

private theorem box12112_14_gram132_run : box12112_14_gram130_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram130_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram130_right

private def box12112_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram130_right 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram132_left : Option (Grid 12) := box12112_14_gram132_leftRows.map Grid.ofRows
private theorem box12112_14_gram132_left_eq : splitChild? row12112Orientation.signs box12112_14_gram130_right 0 0 2 3 (63567992933218) false = box12112_14_gram132_left := by decide +kernel

private def box12112_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram130_right 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram132_right : Option (Grid 12) := box12112_14_gram132_rightRows.map Grid.ofRows
private theorem box12112_14_gram132_right_eq : splitChild? row12112Orientation.signs box12112_14_gram130_right 0 0 2 3 (63567992933218) true = box12112_14_gram132_right := by decide +kernel

private def box12112_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram132_left.bind (run row12112Orientation.signs 5 0x92717283815251322130))).map Grid.toRows)
private def box12112_14_gram133_run0 : Option (Grid 12) := box12112_14_gram133_run0Rows.map Grid.ofRows
private theorem box12112_14_gram133_run0_eq : (box12112_14_gram132_left.bind (run row12112Orientation.signs 5 0x92717283815251322130)) = box12112_14_gram133_run0 := by decide +kernel

private theorem box12112_14_gram133_run : box12112_14_gram132_left.bind (run row12112Orientation.signs 5 0x92717283815251322130) = box12112_14_gram133_run0 :=
  box12112_14_gram133_run0_eq

private def box12112_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram133_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram133_left : Option (Grid 12) := box12112_14_gram133_leftRows.map Grid.ofRows
private theorem box12112_14_gram133_left_eq : splitChild? row12112Orientation.signs box12112_14_gram133_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram133_left := by decide +kernel

private def box12112_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram133_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram133_right : Option (Grid 12) := box12112_14_gram133_rightRows.map Grid.ofRows
private theorem box12112_14_gram133_right_eq : splitChild? row12112Orientation.signs box12112_14_gram133_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram133_right := by decide +kernel

private def box12112_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram133_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_14_gram134_run0 : Option (Grid 12) := box12112_14_gram134_run0Rows.map Grid.ofRows
private theorem box12112_14_gram134_run0_eq : (box12112_14_gram133_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_14_gram134_run0 := by decide +kernel

private theorem box12112_14_gram134_run : box12112_14_gram133_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_14_gram134_run0 :=
  box12112_14_gram134_run0_eq

def box12112_14_gram134 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_14_gram134_checked : box12112_14_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram134_run (by decide +kernel)

private def box12112_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram133_right.bind (run row12112Orientation.signs 6 0x956292639362865265326132))).map Grid.toRows)
private def box12112_14_gram135_run0 : Option (Grid 12) := box12112_14_gram135_run0Rows.map Grid.ofRows
private theorem box12112_14_gram135_run0_eq : (box12112_14_gram133_right.bind (run row12112Orientation.signs 6 0x956292639362865265326132)) = box12112_14_gram135_run0 := by decide +kernel

private theorem box12112_14_gram135_run : box12112_14_gram133_right.bind (run row12112Orientation.signs 6 0x956292639362865265326132) = box12112_14_gram135_run0 :=
  box12112_14_gram135_run0_eq

private def box12112_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram135_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram135_left : Option (Grid 12) := box12112_14_gram135_leftRows.map Grid.ofRows
private theorem box12112_14_gram135_left_eq : splitChild? row12112Orientation.signs box12112_14_gram135_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram135_left := by decide +kernel

private def box12112_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram135_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram135_right : Option (Grid 12) := box12112_14_gram135_rightRows.map Grid.ofRows
private theorem box12112_14_gram135_right_eq : splitChild? row12112Orientation.signs box12112_14_gram135_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram135_right := by decide +kernel

private def box12112_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram135_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132))).map Grid.toRows)
private def box12112_14_gram136_run0 : Option (Grid 12) := box12112_14_gram136_run0Rows.map Grid.ofRows
private theorem box12112_14_gram136_run0_eq : (box12112_14_gram135_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132)) = box12112_14_gram136_run0 := by decide +kernel

private theorem box12112_14_gram136_run : box12112_14_gram135_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132) = box12112_14_gram136_run0 :=
  box12112_14_gram136_run0_eq

def box12112_14_gram136 : Tree 12 := .close 7 0x8296927192867283918386328132
private theorem box12112_14_gram136_checked : box12112_14_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram136_run (by decide +kernel)

private def box12112_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram135_right.bind (run row12112Orientation.signs 16 0x6194648386928491439192859183956393629286928595636582538286328132))).map Grid.toRows)
private def box12112_14_gram137_run0 : Option (Grid 12) := box12112_14_gram137_run0Rows.map Grid.ofRows
private theorem box12112_14_gram137_run0_eq : (box12112_14_gram135_right.bind (run row12112Orientation.signs 16 0x6194648386928491439192859183956393629286928595636582538286328132)) = box12112_14_gram137_run0 := by decide +kernel

private theorem box12112_14_gram137_run : box12112_14_gram135_right.bind (run row12112Orientation.signs 16 0x6194648386928491439192859183956393629286928595636582538286328132) = box12112_14_gram137_run0 :=
  box12112_14_gram137_run0_eq

def box12112_14_gram137 : Tree 12 := .close 16 0x6194648386928491439192859183956393629286928595636582538286328132
private theorem box12112_14_gram137_checked : box12112_14_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram137_run (by decide +kernel)

def box12112_14_gram135 : Tree 12 := .split 6 0x956292639362865265326132 2 8 (-125440880142128) box12112_14_gram136 box12112_14_gram137
private theorem box12112_14_gram135_checked : box12112_14_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram135_run box12112_14_gram135_left_eq box12112_14_gram135_right_eq box12112_14_gram136_checked box12112_14_gram137_checked

def box12112_14_gram133 : Tree 12 := .split 5 0x92717283815251322130 3 6 (-44723162674560) box12112_14_gram134 box12112_14_gram135
private theorem box12112_14_gram133_checked : box12112_14_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram133_run box12112_14_gram133_left_eq box12112_14_gram133_right_eq box12112_14_gram134_checked box12112_14_gram135_checked

private def box12112_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram132_right.bind (run row12112Orientation.signs 12 0x986286529271659882969286728395628632653292712130))).map Grid.toRows)
private def box12112_14_gram138_run0 : Option (Grid 12) := box12112_14_gram138_run0Rows.map Grid.ofRows
private theorem box12112_14_gram138_run0_eq : (box12112_14_gram132_right.bind (run row12112Orientation.signs 12 0x986286529271659882969286728395628632653292712130)) = box12112_14_gram138_run0 := by decide +kernel

private theorem box12112_14_gram138_run : box12112_14_gram132_right.bind (run row12112Orientation.signs 12 0x986286529271659882969286728395628632653292712130) = box12112_14_gram138_run0 :=
  box12112_14_gram138_run0_eq

def box12112_14_gram138 : Tree 12 := .close 12 0x986286529271659882969286728395628632653292712130
private theorem box12112_14_gram138_checked : box12112_14_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram138_run (by decide +kernel)

def box12112_14_gram132 : Tree 12 := .split 0 0x0 2 3 (63567992933218) box12112_14_gram133 box12112_14_gram138
private theorem box12112_14_gram132_checked : box12112_14_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram130_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram132_run box12112_14_gram132_left_eq box12112_14_gram132_right_eq box12112_14_gram133_checked box12112_14_gram138_checked

def box12112_14_gram130 : Tree 12 := .split 5 0x51208673506365326130 2 8 (-137029133327611) box12112_14_gram131 box12112_14_gram132
private theorem box12112_14_gram130_checked : box12112_14_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram128_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram130_run box12112_14_gram130_left_eq box12112_14_gram130_right_eq box12112_14_gram131_checked box12112_14_gram132_checked

def box12112_14_gram128 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-56688963394325) box12112_14_gram129 box12112_14_gram130
private theorem box12112_14_gram128_checked : box12112_14_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram128_run box12112_14_gram128_left_eq box12112_14_gram128_right_eq box12112_14_gram129_checked box12112_14_gram130_checked

def box12112_14_gram86 : Tree 12 := .split 0 0x0 2 3 (49427529113072) box12112_14_gram87 box12112_14_gram128
theorem box12112_14_gram86_checked : box12112_14_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram86_run box12112_14_gram86_left_eq box12112_14_gram86_right_eq box12112_14_gram87_checked box12112_14_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
