module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram86_run : box12112_15_gram70_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram70_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram70_right

private def box12112_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram70_right 0 0 2 3 (49707766793048) false).map Grid.toRows)
private def box12112_15_gram86_left : Option (Grid 12) := box12112_15_gram86_leftRows.map Grid.ofRows
private theorem box12112_15_gram86_left_eq : splitChild? row12112Orientation.signs box12112_15_gram70_right 0 0 2 3 (49707766793048) false = box12112_15_gram86_left := by decide +kernel

private def box12112_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram70_right 0 0 2 3 (49707766793048) true).map Grid.toRows)
private def box12112_15_gram86_right : Option (Grid 12) := box12112_15_gram86_rightRows.map Grid.ofRows
private theorem box12112_15_gram86_right_eq : splitChild? row12112Orientation.signs box12112_15_gram70_right 0 0 2 3 (49707766793048) true = box12112_15_gram86_right := by decide +kernel

private def box12112_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram86_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_15_gram87_run0 : Option (Grid 12) := box12112_15_gram87_run0Rows.map Grid.ofRows
private theorem box12112_15_gram87_run0_eq : (box12112_15_gram86_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram87_run0 := by decide +kernel

private theorem box12112_15_gram87_run : box12112_15_gram86_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram87_run0 :=
  box12112_15_gram87_run0_eq

private def box12112_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram87_run0 0 0 3 6 (-56193265633395) false).map Grid.toRows)
private def box12112_15_gram87_left : Option (Grid 12) := box12112_15_gram87_leftRows.map Grid.ofRows
private theorem box12112_15_gram87_left_eq : splitChild? row12112Orientation.signs box12112_15_gram87_run0 0 0 3 6 (-56193265633395) false = box12112_15_gram87_left := by decide +kernel

private def box12112_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram87_run0 0 0 3 6 (-56193265633395) true).map Grid.toRows)
private def box12112_15_gram87_right : Option (Grid 12) := box12112_15_gram87_rightRows.map Grid.ofRows
private theorem box12112_15_gram87_right_eq : splitChild? row12112Orientation.signs box12112_15_gram87_run0 0 0 3 6 (-56193265633395) true = box12112_15_gram87_right := by decide +kernel

private def box12112_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram87_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_15_gram88_run0 : Option (Grid 12) := box12112_15_gram88_run0Rows.map Grid.ofRows
private theorem box12112_15_gram88_run0_eq : (box12112_15_gram87_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_15_gram88_run0 := by decide +kernel

private theorem box12112_15_gram88_run : box12112_15_gram87_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_15_gram88_run0 :=
  box12112_15_gram88_run0_eq

private def box12112_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram88_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram88_left : Option (Grid 12) := box12112_15_gram88_leftRows.map Grid.ofRows
private theorem box12112_15_gram88_left_eq : splitChild? row12112Orientation.signs box12112_15_gram88_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram88_left := by decide +kernel

private def box12112_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram88_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram88_right : Option (Grid 12) := box12112_15_gram88_rightRows.map Grid.ofRows
private theorem box12112_15_gram88_right_eq : splitChild? row12112Orientation.signs box12112_15_gram88_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram88_right := by decide +kernel

private def box12112_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram88_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram89_run0 : Option (Grid 12) := box12112_15_gram89_run0Rows.map Grid.ofRows
private theorem box12112_15_gram89_run0_eq : (box12112_15_gram88_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram89_run0 := by decide +kernel

private theorem box12112_15_gram89_run : box12112_15_gram88_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram89_run0 :=
  box12112_15_gram89_run0_eq

private def box12112_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram89_run0 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram89_left : Option (Grid 12) := box12112_15_gram89_leftRows.map Grid.ofRows
private theorem box12112_15_gram89_left_eq : splitChild? row12112Orientation.signs box12112_15_gram89_run0 0 0 2 3 (35698171143084) false = box12112_15_gram89_left := by decide +kernel

private def box12112_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram89_run0 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram89_right : Option (Grid 12) := box12112_15_gram89_rightRows.map Grid.ofRows
private theorem box12112_15_gram89_right_eq : splitChild? row12112Orientation.signs box12112_15_gram89_run0 0 0 2 3 (35698171143084) true = box12112_15_gram89_right := by decide +kernel

private def box12112_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram89_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_15_gram90_run0 : Option (Grid 12) := box12112_15_gram90_run0Rows.map Grid.ofRows
private theorem box12112_15_gram90_run0_eq : (box12112_15_gram89_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_15_gram90_run0 := by decide +kernel

private theorem box12112_15_gram90_run : box12112_15_gram89_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_15_gram90_run0 :=
  box12112_15_gram90_run0_eq

private def box12112_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram90_run0 0 0 3 6 (-68144930907366) false).map Grid.toRows)
private def box12112_15_gram90_left : Option (Grid 12) := box12112_15_gram90_leftRows.map Grid.ofRows
private theorem box12112_15_gram90_left_eq : splitChild? row12112Orientation.signs box12112_15_gram90_run0 0 0 3 6 (-68144930907366) false = box12112_15_gram90_left := by decide +kernel

private def box12112_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram90_run0 0 0 3 6 (-68144930907366) true).map Grid.toRows)
private def box12112_15_gram90_right : Option (Grid 12) := box12112_15_gram90_rightRows.map Grid.ofRows
private theorem box12112_15_gram90_right_eq : splitChild? row12112Orientation.signs box12112_15_gram90_run0 0 0 3 6 (-68144930907366) true = box12112_15_gram90_right := by decide +kernel

private def box12112_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram90_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532))).map Grid.toRows)
private def box12112_15_gram91_run0 : Option (Grid 12) := box12112_15_gram91_run0Rows.map Grid.ofRows
private theorem box12112_15_gram91_run0_eq : (box12112_15_gram90_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532)) = box12112_15_gram91_run0 := by decide +kernel

private theorem box12112_15_gram91_run : box12112_15_gram90_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532) = box12112_15_gram91_run0 :=
  box12112_15_gram91_run0_eq

def box12112_15_gram91 : Tree 12 := .close 7 0x9286869592859563936286326532
private theorem box12112_15_gram91_checked : box12112_15_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram91_run (by decide +kernel)

private def box12112_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram90_right.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_15_gram92_run0 : Option (Grid 12) := box12112_15_gram92_run0Rows.map Grid.ofRows
private theorem box12112_15_gram92_run0_eq : (box12112_15_gram90_right.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_15_gram92_run0 := by decide +kernel

private theorem box12112_15_gram92_run : box12112_15_gram90_right.bind (run row12112Orientation.signs 2 0x86736532) = box12112_15_gram92_run0 :=
  box12112_15_gram92_run0_eq

private def box12112_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram92_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram92_left : Option (Grid 12) := box12112_15_gram92_leftRows.map Grid.ofRows
private theorem box12112_15_gram92_left_eq : splitChild? row12112Orientation.signs box12112_15_gram92_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram92_left := by decide +kernel

private def box12112_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram92_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram92_right : Option (Grid 12) := box12112_15_gram92_rightRows.map Grid.ofRows
private theorem box12112_15_gram92_right_eq : splitChild? row12112Orientation.signs box12112_15_gram92_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram92_right := by decide +kernel

private def box12112_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram92_left.bind (run row12112Orientation.signs 6 0x539695829271928672838632))).map Grid.toRows)
private def box12112_15_gram93_run0 : Option (Grid 12) := box12112_15_gram93_run0Rows.map Grid.ofRows
private theorem box12112_15_gram93_run0_eq : (box12112_15_gram92_left.bind (run row12112Orientation.signs 6 0x539695829271928672838632)) = box12112_15_gram93_run0 := by decide +kernel

private theorem box12112_15_gram93_run : box12112_15_gram92_left.bind (run row12112Orientation.signs 6 0x539695829271928672838632) = box12112_15_gram93_run0 :=
  box12112_15_gram93_run0_eq

def box12112_15_gram93 : Tree 12 := .close 6 0x539695829271928672838632
private theorem box12112_15_gram93_checked : box12112_15_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram93_run (by decide +kernel)

private def box12112_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram92_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632))).map Grid.toRows)
private def box12112_15_gram94_run0 : Option (Grid 12) := box12112_15_gram94_run0Rows.map Grid.ofRows
private theorem box12112_15_gram94_run0_eq : (box12112_15_gram92_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632)) = box12112_15_gram94_run0 := by decide +kernel

private theorem box12112_15_gram94_run : box12112_15_gram92_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632) = box12112_15_gram94_run0 :=
  box12112_15_gram94_run0_eq

def box12112_15_gram94 : Tree 12 := .close 6 0x928692859563658253828632
private theorem box12112_15_gram94_checked : box12112_15_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram94_run (by decide +kernel)

def box12112_15_gram92 : Tree 12 := .split 2 0x86736532 2 8 (-148913746987459) box12112_15_gram93 box12112_15_gram94
private theorem box12112_15_gram92_checked : box12112_15_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram92_run box12112_15_gram92_left_eq box12112_15_gram92_right_eq box12112_15_gram93_checked box12112_15_gram94_checked

def box12112_15_gram90 : Tree 12 := .split 3 0x958292712130 3 6 (-68144930907366) box12112_15_gram91 box12112_15_gram92
private theorem box12112_15_gram90_checked : box12112_15_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram90_run box12112_15_gram90_left_eq box12112_15_gram90_right_eq box12112_15_gram91_checked box12112_15_gram92_checked

private def box12112_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_15_gram95_run0 : Option (Grid 12) := box12112_15_gram95_run0Rows.map Grid.ofRows
private theorem box12112_15_gram95_run0_eq : (box12112_15_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_15_gram95_run0 := by decide +kernel

private theorem box12112_15_gram95_run : box12112_15_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_15_gram95_run0 :=
  box12112_15_gram95_run0_eq

def box12112_15_gram95 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_15_gram95_checked : box12112_15_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram95_run (by decide +kernel)

def box12112_15_gram89 : Tree 12 := .split 1 0x7283 2 3 (35698171143084) box12112_15_gram90 box12112_15_gram95
private theorem box12112_15_gram89_checked : box12112_15_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram89_run box12112_15_gram89_left_eq box12112_15_gram89_right_eq box12112_15_gram90_checked box12112_15_gram95_checked

private def box12112_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram88_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram96_run0 : Option (Grid 12) := box12112_15_gram96_run0Rows.map Grid.ofRows
private theorem box12112_15_gram96_run0_eq : (box12112_15_gram88_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram96_run0 := by decide +kernel

private theorem box12112_15_gram96_run : box12112_15_gram88_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram96_run0 :=
  box12112_15_gram96_run0_eq

private def box12112_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram96_run0 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram96_left : Option (Grid 12) := box12112_15_gram96_leftRows.map Grid.ofRows
private theorem box12112_15_gram96_left_eq : splitChild? row12112Orientation.signs box12112_15_gram96_run0 0 0 2 3 (35698171143084) false = box12112_15_gram96_left := by decide +kernel

private def box12112_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram96_run0 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram96_right : Option (Grid 12) := box12112_15_gram96_rightRows.map Grid.ofRows
private theorem box12112_15_gram96_right_eq : splitChild? row12112Orientation.signs box12112_15_gram96_run0 0 0 2 3 (35698171143084) true = box12112_15_gram96_right := by decide +kernel

private def box12112_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram96_left.bind (run row12112Orientation.signs 4 0x9271728353822130))).map Grid.toRows)
private def box12112_15_gram97_run0 : Option (Grid 12) := box12112_15_gram97_run0Rows.map Grid.ofRows
private theorem box12112_15_gram97_run0_eq : (box12112_15_gram96_left.bind (run row12112Orientation.signs 4 0x9271728353822130)) = box12112_15_gram97_run0 := by decide +kernel

private theorem box12112_15_gram97_run : box12112_15_gram96_left.bind (run row12112Orientation.signs 4 0x9271728353822130) = box12112_15_gram97_run0 :=
  box12112_15_gram97_run0_eq

private def box12112_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram97_run0 0 0 3 6 (-68144930907366) false).map Grid.toRows)
private def box12112_15_gram97_left : Option (Grid 12) := box12112_15_gram97_leftRows.map Grid.ofRows
private theorem box12112_15_gram97_left_eq : splitChild? row12112Orientation.signs box12112_15_gram97_run0 0 0 3 6 (-68144930907366) false = box12112_15_gram97_left := by decide +kernel

private def box12112_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram97_run0 0 0 3 6 (-68144930907366) true).map Grid.toRows)
private def box12112_15_gram97_right : Option (Grid 12) := box12112_15_gram97_rightRows.map Grid.ofRows
private theorem box12112_15_gram97_right_eq : splitChild? row12112Orientation.signs box12112_15_gram97_run0 0 0 3 6 (-68144930907366) true = box12112_15_gram97_right := by decide +kernel

private def box12112_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_15_gram98_run0 : Option (Grid 12) := box12112_15_gram98_run0Rows.map Grid.ofRows
private theorem box12112_15_gram98_run0_eq : (box12112_15_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_15_gram98_run0 := by decide +kernel

private theorem box12112_15_gram98_run : box12112_15_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_15_gram98_run0 :=
  box12112_15_gram98_run0_eq

def box12112_15_gram98 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_15_gram98_checked : box12112_15_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram98_run (by decide +kernel)

private def box12112_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram97_right.bind (run row12112Orientation.signs 13 0x8296928692859563936286526598958692859563936286326532))).map Grid.toRows)
private def box12112_15_gram99_run0 : Option (Grid 12) := box12112_15_gram99_run0Rows.map Grid.ofRows
private theorem box12112_15_gram99_run0_eq : (box12112_15_gram97_right.bind (run row12112Orientation.signs 13 0x8296928692859563936286526598958692859563936286326532)) = box12112_15_gram99_run0 := by decide +kernel

private theorem box12112_15_gram99_run : box12112_15_gram97_right.bind (run row12112Orientation.signs 13 0x8296928692859563936286526598958692859563936286326532) = box12112_15_gram99_run0 :=
  box12112_15_gram99_run0_eq

def box12112_15_gram99 : Tree 12 := .close 13 0x8296928692859563936286526598958692859563936286326532
private theorem box12112_15_gram99_checked : box12112_15_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram99_run (by decide +kernel)

def box12112_15_gram97 : Tree 12 := .split 4 0x9271728353822130 3 6 (-68144930907366) box12112_15_gram98 box12112_15_gram99
private theorem box12112_15_gram97_checked : box12112_15_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram97_run box12112_15_gram97_left_eq box12112_15_gram97_right_eq box12112_15_gram98_checked box12112_15_gram99_checked

private def box12112_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram96_right.bind (run row12112Orientation.signs 14 0x98628632829692859563956292639362653292717283863271322130))).map Grid.toRows)
private def box12112_15_gram100_run0 : Option (Grid 12) := box12112_15_gram100_run0Rows.map Grid.ofRows
private theorem box12112_15_gram100_run0_eq : (box12112_15_gram96_right.bind (run row12112Orientation.signs 14 0x98628632829692859563956292639362653292717283863271322130)) = box12112_15_gram100_run0 := by decide +kernel

private theorem box12112_15_gram100_run : box12112_15_gram96_right.bind (run row12112Orientation.signs 14 0x98628632829692859563956292639362653292717283863271322130) = box12112_15_gram100_run0 :=
  box12112_15_gram100_run0_eq

def box12112_15_gram100 : Tree 12 := .close 14 0x98628632829692859563956292639362653292717283863271322130
private theorem box12112_15_gram100_checked : box12112_15_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram100_run (by decide +kernel)

def box12112_15_gram96 : Tree 12 := .split 1 0x7283 2 3 (35698171143084) box12112_15_gram97 box12112_15_gram100
private theorem box12112_15_gram96_checked : box12112_15_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram96_run box12112_15_gram96_left_eq box12112_15_gram96_right_eq box12112_15_gram97_checked box12112_15_gram100_checked

def box12112_15_gram88 : Tree 12 := .split 2 0x86737263 2 8 (-137347822306155) box12112_15_gram89 box12112_15_gram96
private theorem box12112_15_gram88_checked : box12112_15_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram88_run box12112_15_gram88_left_eq box12112_15_gram88_right_eq box12112_15_gram89_checked box12112_15_gram96_checked

private def box12112_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_15_gram101_run0 : Option (Grid 12) := box12112_15_gram101_run0Rows.map Grid.ofRows
private theorem box12112_15_gram101_run0_eq : (box12112_15_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_15_gram101_run0 := by decide +kernel

private theorem box12112_15_gram101_run : box12112_15_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_15_gram101_run0 :=
  box12112_15_gram101_run0_eq

private def box12112_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram101_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram101_left : Option (Grid 12) := box12112_15_gram101_leftRows.map Grid.ofRows
private theorem box12112_15_gram101_left_eq : splitChild? row12112Orientation.signs box12112_15_gram101_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram101_left := by decide +kernel

private def box12112_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram101_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram101_right : Option (Grid 12) := box12112_15_gram101_rightRows.map Grid.ofRows
private theorem box12112_15_gram101_right_eq : splitChild? row12112Orientation.signs box12112_15_gram101_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram101_right := by decide +kernel

private theorem box12112_15_gram102_run : box12112_15_gram101_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram101_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram101_left

private def box12112_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram101_left 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram102_left : Option (Grid 12) := box12112_15_gram102_leftRows.map Grid.ofRows
private theorem box12112_15_gram102_left_eq : splitChild? row12112Orientation.signs box12112_15_gram101_left 0 0 2 3 (35698171143084) false = box12112_15_gram102_left := by decide +kernel

private def box12112_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram101_left 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram102_right : Option (Grid 12) := box12112_15_gram102_rightRows.map Grid.ofRows
private theorem box12112_15_gram102_right_eq : splitChild? row12112Orientation.signs box12112_15_gram101_left 0 0 2 3 (35698171143084) true = box12112_15_gram102_right := by decide +kernel

private def box12112_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram102_left.bind (run row12112Orientation.signs 5 0x76837283865265322130))).map Grid.toRows)
private def box12112_15_gram103_run0 : Option (Grid 12) := box12112_15_gram103_run0Rows.map Grid.ofRows
private theorem box12112_15_gram103_run0_eq : (box12112_15_gram102_left.bind (run row12112Orientation.signs 5 0x76837283865265322130)) = box12112_15_gram103_run0 := by decide +kernel

private theorem box12112_15_gram103_run : box12112_15_gram102_left.bind (run row12112Orientation.signs 5 0x76837283865265322130) = box12112_15_gram103_run0 :=
  box12112_15_gram103_run0_eq

private def box12112_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram103_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram103_left : Option (Grid 12) := box12112_15_gram103_leftRows.map Grid.ofRows
private theorem box12112_15_gram103_left_eq : splitChild? row12112Orientation.signs box12112_15_gram103_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram103_left := by decide +kernel

private def box12112_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram103_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram103_right : Option (Grid 12) := box12112_15_gram103_rightRows.map Grid.ofRows
private theorem box12112_15_gram103_right_eq : splitChild? row12112Orientation.signs box12112_15_gram103_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram103_right := by decide +kernel

private def box12112_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram103_left.bind (run row12112Orientation.signs 2 0x92717263))).map Grid.toRows)
private def box12112_15_gram104_run0 : Option (Grid 12) := box12112_15_gram104_run0Rows.map Grid.ofRows
private theorem box12112_15_gram104_run0_eq : (box12112_15_gram103_left.bind (run row12112Orientation.signs 2 0x92717263)) = box12112_15_gram104_run0 := by decide +kernel

private theorem box12112_15_gram104_run : box12112_15_gram103_left.bind (run row12112Orientation.signs 2 0x92717263) = box12112_15_gram104_run0 :=
  box12112_15_gram104_run0_eq

private def box12112_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram104_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram104_left : Option (Grid 12) := box12112_15_gram104_leftRows.map Grid.ofRows
private theorem box12112_15_gram104_left_eq : splitChild? row12112Orientation.signs box12112_15_gram104_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram104_left := by decide +kernel

private def box12112_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram104_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram104_right : Option (Grid 12) := box12112_15_gram104_rightRows.map Grid.ofRows
private theorem box12112_15_gram104_right_eq : splitChild? row12112Orientation.signs box12112_15_gram104_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram104_right := by decide +kernel

private def box12112_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram104_left.bind (run row12112Orientation.signs 7 0x9365958292719172928672838632))).map Grid.toRows)
private def box12112_15_gram105_run0 : Option (Grid 12) := box12112_15_gram105_run0Rows.map Grid.ofRows
private theorem box12112_15_gram105_run0_eq : (box12112_15_gram104_left.bind (run row12112Orientation.signs 7 0x9365958292719172928672838632)) = box12112_15_gram105_run0 := by decide +kernel

private theorem box12112_15_gram105_run : box12112_15_gram104_left.bind (run row12112Orientation.signs 7 0x9365958292719172928672838632) = box12112_15_gram105_run0 :=
  box12112_15_gram105_run0_eq

private def box12112_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram105_run0 0 0 2 3 (28693373318102) false).map Grid.toRows)
private def box12112_15_gram105_left : Option (Grid 12) := box12112_15_gram105_leftRows.map Grid.ofRows
private theorem box12112_15_gram105_left_eq : splitChild? row12112Orientation.signs box12112_15_gram105_run0 0 0 2 3 (28693373318102) false = box12112_15_gram105_left := by decide +kernel

private def box12112_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram105_run0 0 0 2 3 (28693373318102) true).map Grid.toRows)
private def box12112_15_gram105_right : Option (Grid 12) := box12112_15_gram105_rightRows.map Grid.ofRows
private theorem box12112_15_gram105_right_eq : splitChild? row12112Orientation.signs box12112_15_gram105_run0 0 0 2 3 (28693373318102) true = box12112_15_gram105_right := by decide +kernel

private def box12112_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram105_left.bind (run row12112Orientation.signs 8 0x92633296927676839283728392712130))).map Grid.toRows)
private def box12112_15_gram106_run0 : Option (Grid 12) := box12112_15_gram106_run0Rows.map Grid.ofRows
private theorem box12112_15_gram106_run0_eq : (box12112_15_gram105_left.bind (run row12112Orientation.signs 8 0x92633296927676839283728392712130)) = box12112_15_gram106_run0 := by decide +kernel

private theorem box12112_15_gram106_run : box12112_15_gram105_left.bind (run row12112Orientation.signs 8 0x92633296927676839283728392712130) = box12112_15_gram106_run0 :=
  box12112_15_gram106_run0_eq

def box12112_15_gram106 : Tree 12 := .close 8 0x92633296927676839283728392712130
private theorem box12112_15_gram106_checked : box12112_15_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram106_run (by decide +kernel)

private def box12112_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram105_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130))).map Grid.toRows)
private def box12112_15_gram107_run0 : Option (Grid 12) := box12112_15_gram107_run0Rows.map Grid.ofRows
private theorem box12112_15_gram107_run0_eq : (box12112_15_gram105_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130)) = box12112_15_gram107_run0 := by decide +kernel

private theorem box12112_15_gram107_run : box12112_15_gram105_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130) = box12112_15_gram107_run0 :=
  box12112_15_gram107_run0_eq

def box12112_15_gram107 : Tree 12 := .close 7 0x9286869392639362863292712130
private theorem box12112_15_gram107_checked : box12112_15_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram107_run (by decide +kernel)

def box12112_15_gram105 : Tree 12 := .split 7 0x9365958292719172928672838632 2 3 (28693373318102) box12112_15_gram106 box12112_15_gram107
private theorem box12112_15_gram105_checked : box12112_15_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram105_run box12112_15_gram105_left_eq box12112_15_gram105_right_eq box12112_15_gram106_checked box12112_15_gram107_checked

private def box12112_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram104_right.bind (run row12112Orientation.signs 12 0x927692859563653292869365768372839582658253828632))).map Grid.toRows)
private def box12112_15_gram108_run0 : Option (Grid 12) := box12112_15_gram108_run0Rows.map Grid.ofRows
private theorem box12112_15_gram108_run0_eq : (box12112_15_gram104_right.bind (run row12112Orientation.signs 12 0x927692859563653292869365768372839582658253828632)) = box12112_15_gram108_run0 := by decide +kernel

private theorem box12112_15_gram108_run : box12112_15_gram104_right.bind (run row12112Orientation.signs 12 0x927692859563653292869365768372839582658253828632) = box12112_15_gram108_run0 :=
  box12112_15_gram108_run0_eq

def box12112_15_gram108 : Tree 12 := .close 12 0x927692859563653292869365768372839582658253828632
private theorem box12112_15_gram108_checked : box12112_15_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram108_run (by decide +kernel)

def box12112_15_gram104 : Tree 12 := .split 2 0x92717263 2 8 (-148913746987459) box12112_15_gram105 box12112_15_gram108
private theorem box12112_15_gram104_checked : box12112_15_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram104_run box12112_15_gram104_left_eq box12112_15_gram104_right_eq box12112_15_gram105_checked box12112_15_gram108_checked

private def box12112_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram103_right.bind (run row12112Orientation.signs 4 0x7285753275636132))).map Grid.toRows)
private def box12112_15_gram109_run0 : Option (Grid 12) := box12112_15_gram109_run0Rows.map Grid.ofRows
private theorem box12112_15_gram109_run0_eq : (box12112_15_gram103_right.bind (run row12112Orientation.signs 4 0x7285753275636132)) = box12112_15_gram109_run0 := by decide +kernel

private theorem box12112_15_gram109_run : box12112_15_gram103_right.bind (run row12112Orientation.signs 4 0x7285753275636132) = box12112_15_gram109_run0 :=
  box12112_15_gram109_run0_eq

private def box12112_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram109_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram109_left : Option (Grid 12) := box12112_15_gram109_leftRows.map Grid.ofRows
private theorem box12112_15_gram109_left_eq : splitChild? row12112Orientation.signs box12112_15_gram109_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram109_left := by decide +kernel

private def box12112_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram109_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram109_right : Option (Grid 12) := box12112_15_gram109_rightRows.map Grid.ofRows
private theorem box12112_15_gram109_right_eq : splitChild? row12112Orientation.signs box12112_15_gram109_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram109_right := by decide +kernel

private def box12112_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram109_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram110_run0 : Option (Grid 12) := box12112_15_gram110_run0Rows.map Grid.ofRows
private theorem box12112_15_gram110_run0_eq : (box12112_15_gram109_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram110_run0 := by decide +kernel

private theorem box12112_15_gram110_run : box12112_15_gram109_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram110_run0 :=
  box12112_15_gram110_run0_eq

private def box12112_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram110_run0 0 0 2 3 (28693373318102) false).map Grid.toRows)
private def box12112_15_gram110_left : Option (Grid 12) := box12112_15_gram110_leftRows.map Grid.ofRows
private theorem box12112_15_gram110_left_eq : splitChild? row12112Orientation.signs box12112_15_gram110_run0 0 0 2 3 (28693373318102) false = box12112_15_gram110_left := by decide +kernel

private def box12112_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram110_run0 0 0 2 3 (28693373318102) true).map Grid.toRows)
private def box12112_15_gram110_right : Option (Grid 12) := box12112_15_gram110_rightRows.map Grid.ofRows
private theorem box12112_15_gram110_right_eq : splitChild? row12112Orientation.signs box12112_15_gram110_run0 0 0 2 3 (28693373318102) true = box12112_15_gram110_right := by decide +kernel

private def box12112_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram110_left.bind (run row12112Orientation.signs 32 0x107371b270b2703272b1b231b031b321b1a5a194b563b263b063b372b17291729783b263b1635163b372936265327132513292719286b276768372835163538286327132613251322130))).map Grid.toRows)
private def box12112_15_gram111_run0 : Option (Grid 12) := box12112_15_gram111_run0Rows.map Grid.ofRows
private theorem box12112_15_gram111_run0_eq : (box12112_15_gram110_left.bind (run row12112Orientation.signs 32 0x107371b270b2703272b1b231b031b321b1a5a194b563b263b063b372b17291729783b263b1635163b372936265327132513292719286b276768372835163538286327132613251322130)) = box12112_15_gram111_run0 := by decide +kernel

private def box12112_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram111_run0.bind (run row12112Orientation.signs 5 0x107371b270b2703272b1))).map Grid.toRows)
private def box12112_15_gram111_run32 : Option (Grid 12) := box12112_15_gram111_run32Rows.map Grid.ofRows
private theorem box12112_15_gram111_run32_eq : (box12112_15_gram111_run0.bind (run row12112Orientation.signs 5 0x107371b270b2703272b1)) = box12112_15_gram111_run32 := by decide +kernel

private theorem box12112_15_gram111_run : box12112_15_gram110_left.bind (run row12112Orientation.signs 37 0x107371b270b2703272b1b231b031b321b1a5a194b563b263b063b372b17291729783b263b1635163b372936265327132513292719286b276768372835163538286327132613251322130) = box12112_15_gram111_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x107371b270b2703272b1b231b031b321b1a5a194b563b263b063b372b17291729783b263b1635163b372936265327132513292719286b276768372835163538286327132613251322130 box12112_15_gram111_run0_eq (box12112_15_gram111_run32_eq)

def box12112_15_gram111 : Tree 12 := .close 37 0x107371b270b2703272b1b231b031b321b1a5a194b563b263b063b372b17291729783b263b1635163b372936265327132513292719286b276768372835163538286327132613251322130
private theorem box12112_15_gram111_checked : box12112_15_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram111_run (by decide +kernel)

private def box12112_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram110_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_15_gram112_run0 : Option (Grid 12) := box12112_15_gram112_run0Rows.map Grid.ofRows
private theorem box12112_15_gram112_run0_eq : (box12112_15_gram110_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_15_gram112_run0 := by decide +kernel

private theorem box12112_15_gram112_run : box12112_15_gram110_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_15_gram112_run0 :=
  box12112_15_gram112_run0_eq

def box12112_15_gram112 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_15_gram112_checked : box12112_15_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram112_run (by decide +kernel)

def box12112_15_gram110 : Tree 12 := .split 1 0x7283 2 3 (28693373318102) box12112_15_gram111 box12112_15_gram112
private theorem box12112_15_gram110_checked : box12112_15_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram110_run box12112_15_gram110_left_eq box12112_15_gram110_right_eq box12112_15_gram111_checked box12112_15_gram112_checked

private def box12112_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram109_right.bind (run row12112Orientation.signs 32 0xb194b963b972b3729172b962b13292767296928576b39563b263b37295629362729676b39263b37293629283b263b3729365b263b1639582b37265329286b2767683728353828632))).map Grid.toRows)
private def box12112_15_gram113_run0 : Option (Grid 12) := box12112_15_gram113_run0Rows.map Grid.ofRows
private theorem box12112_15_gram113_run0_eq : (box12112_15_gram109_right.bind (run row12112Orientation.signs 32 0xb194b963b972b3729172b962b13292767296928576b39563b263b37295629362729676b39263b37293629283b263b3729365b263b1639582b37265329286b2767683728353828632)) = box12112_15_gram113_run0 := by decide +kernel

private def box12112_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram113_run0.bind (run row12112Orientation.signs 4 0xb194b963b972b372))).map Grid.toRows)
private def box12112_15_gram113_run32 : Option (Grid 12) := box12112_15_gram113_run32Rows.map Grid.ofRows
private theorem box12112_15_gram113_run32_eq : (box12112_15_gram113_run0.bind (run row12112Orientation.signs 4 0xb194b963b972b372)) = box12112_15_gram113_run32 := by decide +kernel

private theorem box12112_15_gram113_run : box12112_15_gram109_right.bind (run row12112Orientation.signs 36 0xb194b963b972b3729172b962b13292767296928576b39563b263b37295629362729676b39263b37293629283b263b3729365b263b1639582b37265329286b2767683728353828632) = box12112_15_gram113_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb194b963b972b3729172b962b13292767296928576b39563b263b37295629362729676b39263b37293629283b263b3729365b263b1639582b37265329286b2767683728353828632 box12112_15_gram113_run0_eq (box12112_15_gram113_run32_eq)

def box12112_15_gram113 : Tree 12 := .close 36 0xb194b963b972b3729172b962b13292767296928576b39563b263b37295629362729676b39263b37293629283b263b3729365b263b1639582b37265329286b2767683728353828632
private theorem box12112_15_gram113_checked : box12112_15_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram113_run (by decide +kernel)

def box12112_15_gram109 : Tree 12 := .split 4 0x7285753275636132 2 8 (-148913746987459) box12112_15_gram110 box12112_15_gram113
private theorem box12112_15_gram109_checked : box12112_15_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram109_run box12112_15_gram109_left_eq box12112_15_gram109_right_eq box12112_15_gram110_checked box12112_15_gram113_checked

def box12112_15_gram103 : Tree 12 := .split 5 0x76837283865265322130 3 6 (-44241600359424) box12112_15_gram104 box12112_15_gram109
private theorem box12112_15_gram103_checked : box12112_15_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram103_run box12112_15_gram103_left_eq box12112_15_gram103_right_eq box12112_15_gram104_checked box12112_15_gram109_checked

private def box12112_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram102_right.bind (run row12112Orientation.signs 5 0x92717283726386322130))).map Grid.toRows)
private def box12112_15_gram114_run0 : Option (Grid 12) := box12112_15_gram114_run0Rows.map Grid.ofRows
private theorem box12112_15_gram114_run0_eq : (box12112_15_gram102_right.bind (run row12112Orientation.signs 5 0x92717283726386322130)) = box12112_15_gram114_run0 := by decide +kernel

private theorem box12112_15_gram114_run : box12112_15_gram102_right.bind (run row12112Orientation.signs 5 0x92717283726386322130) = box12112_15_gram114_run0 :=
  box12112_15_gram114_run0_eq

private def box12112_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram114_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram114_left : Option (Grid 12) := box12112_15_gram114_leftRows.map Grid.ofRows
private theorem box12112_15_gram114_left_eq : splitChild? row12112Orientation.signs box12112_15_gram114_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram114_left := by decide +kernel

private def box12112_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram114_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram114_right : Option (Grid 12) := box12112_15_gram114_rightRows.map Grid.ofRows
private theorem box12112_15_gram114_right_eq : splitChild? row12112Orientation.signs box12112_15_gram114_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram114_right := by decide +kernel

private def box12112_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram114_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_15_gram115_run0 : Option (Grid 12) := box12112_15_gram115_run0Rows.map Grid.ofRows
private theorem box12112_15_gram115_run0_eq : (box12112_15_gram114_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_15_gram115_run0 := by decide +kernel

private theorem box12112_15_gram115_run : box12112_15_gram114_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_15_gram115_run0 :=
  box12112_15_gram115_run0_eq

def box12112_15_gram115 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_15_gram115_checked : box12112_15_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram115_run (by decide +kernel)

private def box12112_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram114_right.bind (run row12112Orientation.signs 4 0x9263936286526532))).map Grid.toRows)
private def box12112_15_gram116_run0 : Option (Grid 12) := box12112_15_gram116_run0Rows.map Grid.ofRows
private theorem box12112_15_gram116_run0_eq : (box12112_15_gram114_right.bind (run row12112Orientation.signs 4 0x9263936286526532)) = box12112_15_gram116_run0 := by decide +kernel

private theorem box12112_15_gram116_run : box12112_15_gram114_right.bind (run row12112Orientation.signs 4 0x9263936286526532) = box12112_15_gram116_run0 :=
  box12112_15_gram116_run0_eq

private def box12112_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram116_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram116_left : Option (Grid 12) := box12112_15_gram116_leftRows.map Grid.ofRows
private theorem box12112_15_gram116_left_eq : splitChild? row12112Orientation.signs box12112_15_gram116_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram116_left := by decide +kernel

private def box12112_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram116_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram116_right : Option (Grid 12) := box12112_15_gram116_rightRows.map Grid.ofRows
private theorem box12112_15_gram116_right_eq : splitChild? row12112Orientation.signs box12112_15_gram116_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram116_right := by decide +kernel

private def box12112_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram116_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_15_gram117_run0 : Option (Grid 12) := box12112_15_gram117_run0Rows.map Grid.ofRows
private theorem box12112_15_gram117_run0_eq : (box12112_15_gram116_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_15_gram117_run0 := by decide +kernel

private theorem box12112_15_gram117_run : box12112_15_gram116_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_15_gram117_run0 :=
  box12112_15_gram117_run0_eq

def box12112_15_gram117 : Tree 12 := .close 2 0x82968632
private theorem box12112_15_gram117_checked : box12112_15_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram117_run (by decide +kernel)

private def box12112_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram116_right.bind (run row12112Orientation.signs 10 0x9862863282968692863282969286869292868652))).map Grid.toRows)
private def box12112_15_gram118_run0 : Option (Grid 12) := box12112_15_gram118_run0Rows.map Grid.ofRows
private theorem box12112_15_gram118_run0_eq : (box12112_15_gram116_right.bind (run row12112Orientation.signs 10 0x9862863282968692863282969286869292868652)) = box12112_15_gram118_run0 := by decide +kernel

private theorem box12112_15_gram118_run : box12112_15_gram116_right.bind (run row12112Orientation.signs 10 0x9862863282968692863282969286869292868652) = box12112_15_gram118_run0 :=
  box12112_15_gram118_run0_eq

def box12112_15_gram118 : Tree 12 := .close 10 0x9862863282968692863282969286869292868652
private theorem box12112_15_gram118_checked : box12112_15_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram118_run (by decide +kernel)

def box12112_15_gram116 : Tree 12 := .split 4 0x9263936286526532 2 8 (-148913746987459) box12112_15_gram117 box12112_15_gram118
private theorem box12112_15_gram116_checked : box12112_15_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram116_run box12112_15_gram116_left_eq box12112_15_gram116_right_eq box12112_15_gram117_checked box12112_15_gram118_checked

def box12112_15_gram114 : Tree 12 := .split 5 0x92717283726386322130 3 6 (-44241600359424) box12112_15_gram115 box12112_15_gram116
private theorem box12112_15_gram114_checked : box12112_15_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram114_run box12112_15_gram114_left_eq box12112_15_gram114_right_eq box12112_15_gram115_checked box12112_15_gram116_checked

def box12112_15_gram102 : Tree 12 := .split 0 0x0 2 3 (35698171143084) box12112_15_gram103 box12112_15_gram114
private theorem box12112_15_gram102_checked : box12112_15_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram102_run box12112_15_gram102_left_eq box12112_15_gram102_right_eq box12112_15_gram103_checked box12112_15_gram114_checked

private def box12112_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram101_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_15_gram119_run0 : Option (Grid 12) := box12112_15_gram119_run0Rows.map Grid.ofRows
private theorem box12112_15_gram119_run0_eq : (box12112_15_gram101_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_15_gram119_run0 := by decide +kernel

private theorem box12112_15_gram119_run : box12112_15_gram101_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_15_gram119_run0 :=
  box12112_15_gram119_run0_eq

private def box12112_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram119_run0 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram119_left : Option (Grid 12) := box12112_15_gram119_leftRows.map Grid.ofRows
private theorem box12112_15_gram119_left_eq : splitChild? row12112Orientation.signs box12112_15_gram119_run0 0 0 2 3 (35698171143084) false = box12112_15_gram119_left := by decide +kernel

private def box12112_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram119_run0 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram119_right : Option (Grid 12) := box12112_15_gram119_rightRows.map Grid.ofRows
private theorem box12112_15_gram119_right_eq : splitChild? row12112Orientation.signs box12112_15_gram119_run0 0 0 2 3 (35698171143084) true = box12112_15_gram119_right := by decide +kernel

private def box12112_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram119_left.bind (run row12112Orientation.signs 25 0x76b3b372b263b37240314310b263b3724031b263b372438181329286b276b165768372838163516351628632613250322130))).map Grid.toRows)
private def box12112_15_gram120_run0 : Option (Grid 12) := box12112_15_gram120_run0Rows.map Grid.ofRows
private theorem box12112_15_gram120_run0_eq : (box12112_15_gram119_left.bind (run row12112Orientation.signs 25 0x76b3b372b263b37240314310b263b3724031b263b372438181329286b276b165768372838163516351628632613250322130)) = box12112_15_gram120_run0 := by decide +kernel

private theorem box12112_15_gram120_run : box12112_15_gram119_left.bind (run row12112Orientation.signs 25 0x76b3b372b263b37240314310b263b3724031b263b372438181329286b276b165768372838163516351628632613250322130) = box12112_15_gram120_run0 :=
  box12112_15_gram120_run0_eq

private def box12112_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram120_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram120_left : Option (Grid 12) := box12112_15_gram120_leftRows.map Grid.ofRows
private theorem box12112_15_gram120_left_eq : splitChild? row12112Orientation.signs box12112_15_gram120_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram120_left := by decide +kernel

private def box12112_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram120_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram120_right : Option (Grid 12) := box12112_15_gram120_rightRows.map Grid.ofRows
private theorem box12112_15_gram120_right_eq : splitChild? row12112Orientation.signs box12112_15_gram120_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram120_right := by decide +kernel

private def box12112_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram120_left.bind (run row12112Orientation.signs 6 0x76b39263b3729283b2639362))).map Grid.toRows)
private def box12112_15_gram121_run0 : Option (Grid 12) := box12112_15_gram121_run0Rows.map Grid.ofRows
private theorem box12112_15_gram121_run0_eq : (box12112_15_gram120_left.bind (run row12112Orientation.signs 6 0x76b39263b3729283b2639362)) = box12112_15_gram121_run0 := by decide +kernel

private theorem box12112_15_gram121_run : box12112_15_gram120_left.bind (run row12112Orientation.signs 6 0x76b39263b3729283b2639362) = box12112_15_gram121_run0 :=
  box12112_15_gram121_run0_eq

private def box12112_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram121_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram121_left : Option (Grid 12) := box12112_15_gram121_leftRows.map Grid.ofRows
private theorem box12112_15_gram121_left_eq : splitChild? row12112Orientation.signs box12112_15_gram121_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram121_left := by decide +kernel

private def box12112_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram121_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram121_right : Option (Grid 12) := box12112_15_gram121_rightRows.map Grid.ofRows
private theorem box12112_15_gram121_right_eq : splitChild? row12112Orientation.signs box12112_15_gram121_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram121_right := by decide +kernel

private def box12112_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram121_left.bind (run row12112Orientation.signs 8 0x72969286928572839563538286326532))).map Grid.toRows)
private def box12112_15_gram122_run0 : Option (Grid 12) := box12112_15_gram122_run0Rows.map Grid.ofRows
private theorem box12112_15_gram122_run0_eq : (box12112_15_gram121_left.bind (run row12112Orientation.signs 8 0x72969286928572839563538286326532)) = box12112_15_gram122_run0 := by decide +kernel

private theorem box12112_15_gram122_run : box12112_15_gram121_left.bind (run row12112Orientation.signs 8 0x72969286928572839563538286326532) = box12112_15_gram122_run0 :=
  box12112_15_gram122_run0_eq

def box12112_15_gram122 : Tree 12 := .close 8 0x72969286928572839563538286326532
private theorem box12112_15_gram122_checked : box12112_15_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram122_run (by decide +kernel)

private def box12112_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram121_right.bind (run row12112Orientation.signs 6 0x829692767683728386738632))).map Grid.toRows)
private def box12112_15_gram123_run0 : Option (Grid 12) := box12112_15_gram123_run0Rows.map Grid.ofRows
private theorem box12112_15_gram123_run0_eq : (box12112_15_gram121_right.bind (run row12112Orientation.signs 6 0x829692767683728386738632)) = box12112_15_gram123_run0 := by decide +kernel

private theorem box12112_15_gram123_run : box12112_15_gram121_right.bind (run row12112Orientation.signs 6 0x829692767683728386738632) = box12112_15_gram123_run0 :=
  box12112_15_gram123_run0_eq

def box12112_15_gram123 : Tree 12 := .close 6 0x829692767683728386738632
private theorem box12112_15_gram123_checked : box12112_15_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram123_run (by decide +kernel)

def box12112_15_gram121 : Tree 12 := .split 6 0x76b39263b3729283b2639362 2 8 (-125781897624852) box12112_15_gram122 box12112_15_gram123
private theorem box12112_15_gram121_checked : box12112_15_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram121_run box12112_15_gram121_left_eq box12112_15_gram121_right_eq box12112_15_gram122_checked box12112_15_gram123_checked

private def box12112_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram120_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7b38742965386a7b576b3b8738673b2639263b372b832b5327532653240314310b387538676b39283b8738673b863b26372639362863265326132403143104210))).map Grid.toRows)
private def box12112_15_gram124_run0 : Option (Grid 12) := box12112_15_gram124_run0Rows.map Grid.ofRows
private theorem box12112_15_gram124_run0_eq : (box12112_15_gram120_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7b38742965386a7b576b3b8738673b2639263b372b832b5327532653240314310b387538676b39283b8738673b863b26372639362863265326132403143104210)) = box12112_15_gram124_run0 := by decide +kernel

private def box12112_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram124_run0.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7))).map Grid.toRows)
private def box12112_15_gram124_run32 : Option (Grid 12) := box12112_15_gram124_run32Rows.map Grid.ofRows
private theorem box12112_15_gram124_run32_eq : (box12112_15_gram124_run0.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7)) = box12112_15_gram124_run32 := by decide +kernel

private def box12112_15_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram124_run32.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a34142314310b387a1874296))).map Grid.toRows)
private def box12112_15_gram124_run64 : Option (Grid 12) := box12112_15_gram124_run64Rows.map Grid.ofRows
private theorem box12112_15_gram124_run64_eq : (box12112_15_gram124_run32.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a34142314310b387a1874296)) = box12112_15_gram124_run64 := by decide +kernel

private theorem box12112_15_gram124_run : box12112_15_gram120_right.bind (run row12112Orientation.signs 74 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7b38742965386a7b576b3b8738673b2639263b372b832b5327532653240314310b387538676b39283b8738673b863b26372639362863265326132403143104210) = box12112_15_gram124_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7b38742965386a7b576b3b8738673b2639263b372b832b5327532653240314310b387538676b39283b8738673b863b26372639362863265326132403143104210 box12112_15_gram124_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7 box12112_15_gram124_run32_eq (box12112_15_gram124_run64_eq))

def box12112_15_gram124 : Tree 12 := .close 74 0xb1a4b432b132a132a34142314310b387a18742969286b8738673b263645343b2b372b8326532b4324251405154baa7b8b3875386a8b5a3b5a28576b3b8738673b26372635163b832b5326532b43251324310a3b7b38742965386a7b576b3b8738673b2639263b372b832b5327532653240314310b387538676b39283b8738673b863b26372639362863265326132403143104210
private theorem box12112_15_gram124_checked : box12112_15_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram124_run (by decide +kernel)

def box12112_15_gram120 : Tree 12 := .split 25 0x76b3b372b263b37240314310b263b3724031b263b372438181329286b276b165768372838163516351628632613250322130 3 6 (-44241600359424) box12112_15_gram121 box12112_15_gram124
private theorem box12112_15_gram120_checked : box12112_15_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram120_run box12112_15_gram120_left_eq box12112_15_gram120_right_eq box12112_15_gram121_checked box12112_15_gram124_checked

private def box12112_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram119_right.bind (run row12112Orientation.signs 8 0x92717283816351628632613251322130))).map Grid.toRows)
private def box12112_15_gram125_run0 : Option (Grid 12) := box12112_15_gram125_run0Rows.map Grid.ofRows
private theorem box12112_15_gram125_run0_eq : (box12112_15_gram119_right.bind (run row12112Orientation.signs 8 0x92717283816351628632613251322130)) = box12112_15_gram125_run0 := by decide +kernel

private theorem box12112_15_gram125_run : box12112_15_gram119_right.bind (run row12112Orientation.signs 8 0x92717283816351628632613251322130) = box12112_15_gram125_run0 :=
  box12112_15_gram125_run0_eq

private def box12112_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram125_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram125_left : Option (Grid 12) := box12112_15_gram125_leftRows.map Grid.ofRows
private theorem box12112_15_gram125_left_eq : splitChild? row12112Orientation.signs box12112_15_gram125_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram125_left := by decide +kernel

private def box12112_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram125_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram125_right : Option (Grid 12) := box12112_15_gram125_rightRows.map Grid.ofRows
private theorem box12112_15_gram125_right_eq : splitChild? row12112Orientation.signs box12112_15_gram125_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram125_right := by decide +kernel

private def box12112_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram125_left.bind (run row12112Orientation.signs 19 0x9862865265988296928692859563865265985398956395829562936292869263936286326532))).map Grid.toRows)
private def box12112_15_gram126_run0 : Option (Grid 12) := box12112_15_gram126_run0Rows.map Grid.ofRows
private theorem box12112_15_gram126_run0_eq : (box12112_15_gram125_left.bind (run row12112Orientation.signs 19 0x9862865265988296928692859563865265985398956395829562936292869263936286326532)) = box12112_15_gram126_run0 := by decide +kernel

private theorem box12112_15_gram126_run : box12112_15_gram125_left.bind (run row12112Orientation.signs 19 0x9862865265988296928692859563865265985398956395829562936292869263936286326532) = box12112_15_gram126_run0 :=
  box12112_15_gram126_run0_eq

def box12112_15_gram126 : Tree 12 := .close 19 0x9862865265988296928692859563865265985398956395829562936292869263936286326532
private theorem box12112_15_gram126_checked : box12112_15_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram126_run (by decide +kernel)

private def box12112_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram125_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263a0525032b376b16576835063863265326032))).map Grid.toRows)
private def box12112_15_gram127_run0 : Option (Grid 12) := box12112_15_gram127_run0Rows.map Grid.ofRows
private theorem box12112_15_gram127_run0_eq : (box12112_15_gram125_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263a0525032b376b16576835063863265326032)) = box12112_15_gram127_run0 := by decide +kernel

private theorem box12112_15_gram127_run : box12112_15_gram125_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263a0525032b376b16576835063863265326032) = box12112_15_gram127_run0 :=
  box12112_15_gram127_run0_eq

private def box12112_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram127_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram127_left : Option (Grid 12) := box12112_15_gram127_leftRows.map Grid.ofRows
private theorem box12112_15_gram127_left_eq : splitChild? row12112Orientation.signs box12112_15_gram127_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram127_left := by decide +kernel

private def box12112_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram127_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram127_right : Option (Grid 12) := box12112_15_gram127_rightRows.map Grid.ofRows
private theorem box12112_15_gram127_right_eq : splitChild? row12112Orientation.signs box12112_15_gram127_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram127_right := by decide +kernel

private def box12112_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram127_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263b3729172713251329286728353828632))).map Grid.toRows)
private def box12112_15_gram128_run0 : Option (Grid 12) := box12112_15_gram128_run0Rows.map Grid.ofRows
private theorem box12112_15_gram128_run0_eq : (box12112_15_gram127_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263b3729172713251329286728353828632)) = box12112_15_gram128_run0 := by decide +kernel

private theorem box12112_15_gram128_run : box12112_15_gram127_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263b3729172713251329286728353828632) = box12112_15_gram128_run0 :=
  box12112_15_gram128_run0_eq

def box12112_15_gram128 : Tree 12 := .close 13 0x21b7b1a5a194b563b263b3729172713251329286728353828632
private theorem box12112_15_gram128_checked : box12112_15_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram128_run (by decide +kernel)

private def box12112_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram127_right.bind (run row12112Orientation.signs 29 0xb1a5a194b563a1829182b3726532b1325132a251a150a0b8b3879286a8b57283b873b563b26380635063658253825182b372b83286328132b032))).map Grid.toRows)
private def box12112_15_gram129_run0 : Option (Grid 12) := box12112_15_gram129_run0Rows.map Grid.ofRows
private theorem box12112_15_gram129_run0_eq : (box12112_15_gram127_right.bind (run row12112Orientation.signs 29 0xb1a5a194b563a1829182b3726532b1325132a251a150a0b8b3879286a8b57283b873b563b26380635063658253825182b372b83286328132b032)) = box12112_15_gram129_run0 := by decide +kernel

private theorem box12112_15_gram129_run : box12112_15_gram127_right.bind (run row12112Orientation.signs 29 0xb1a5a194b563a1829182b3726532b1325132a251a150a0b8b3879286a8b57283b873b563b26380635063658253825182b372b83286328132b032) = box12112_15_gram129_run0 :=
  box12112_15_gram129_run0_eq

def box12112_15_gram129 : Tree 12 := .close 29 0xb1a5a194b563a1829182b3726532b1325132a251a150a0b8b3879286a8b57283b873b563b26380635063658253825182b372b83286328132b032
private theorem box12112_15_gram129_checked : box12112_15_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram129_run (by decide +kernel)

def box12112_15_gram127 : Tree 12 := .split 31 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263a0525032b376b16576835063863265326032 2 8 (-125781897624852) box12112_15_gram128 box12112_15_gram129
private theorem box12112_15_gram127_checked : box12112_15_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram127_run box12112_15_gram127_left_eq box12112_15_gram127_right_eq box12112_15_gram128_checked box12112_15_gram129_checked

def box12112_15_gram125 : Tree 12 := .split 8 0x92717283816351628632613251322130 3 6 (-44241600359424) box12112_15_gram126 box12112_15_gram127
private theorem box12112_15_gram125_checked : box12112_15_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram125_run box12112_15_gram125_left_eq box12112_15_gram125_right_eq box12112_15_gram126_checked box12112_15_gram127_checked

def box12112_15_gram119 : Tree 12 := .split 1 0x8652 2 3 (35698171143084) box12112_15_gram120 box12112_15_gram125
private theorem box12112_15_gram119_checked : box12112_15_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram119_run box12112_15_gram119_left_eq box12112_15_gram119_right_eq box12112_15_gram120_checked box12112_15_gram125_checked

def box12112_15_gram101 : Tree 12 := .split 3 0x726365326130 2 8 (-137347822306155) box12112_15_gram102 box12112_15_gram119
private theorem box12112_15_gram101_checked : box12112_15_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram101_run box12112_15_gram101_left_eq box12112_15_gram101_right_eq box12112_15_gram102_checked box12112_15_gram119_checked

def box12112_15_gram87 : Tree 12 := .split 1 0x6032 3 6 (-56193265633395) box12112_15_gram88 box12112_15_gram101
private theorem box12112_15_gram87_checked : box12112_15_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram87_run box12112_15_gram87_left_eq box12112_15_gram87_right_eq box12112_15_gram88_checked box12112_15_gram101_checked

private def box12112_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_15_gram130_run0 : Option (Grid 12) := box12112_15_gram130_run0Rows.map Grid.ofRows
private theorem box12112_15_gram130_run0_eq : (box12112_15_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_15_gram130_run0 := by decide +kernel

private theorem box12112_15_gram130_run : box12112_15_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_15_gram130_run0 :=
  box12112_15_gram130_run0_eq

private def box12112_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram130_run0 0 0 3 6 (-56193265633395) false).map Grid.toRows)
private def box12112_15_gram130_left : Option (Grid 12) := box12112_15_gram130_leftRows.map Grid.ofRows
private theorem box12112_15_gram130_left_eq : splitChild? row12112Orientation.signs box12112_15_gram130_run0 0 0 3 6 (-56193265633395) false = box12112_15_gram130_left := by decide +kernel

private def box12112_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram130_run0 0 0 3 6 (-56193265633395) true).map Grid.toRows)
private def box12112_15_gram130_right : Option (Grid 12) := box12112_15_gram130_rightRows.map Grid.ofRows
private theorem box12112_15_gram130_right_eq : splitChild? row12112Orientation.signs box12112_15_gram130_run0 0 0 3 6 (-56193265633395) true = box12112_15_gram130_right := by decide +kernel

private def box12112_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram130_left.bind (run row12112Orientation.signs 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532))).map Grid.toRows)
private def box12112_15_gram131_run0 : Option (Grid 12) := box12112_15_gram131_run0Rows.map Grid.ofRows
private theorem box12112_15_gram131_run0_eq : (box12112_15_gram130_left.bind (run row12112Orientation.signs 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532)) = box12112_15_gram131_run0 := by decide +kernel

private theorem box12112_15_gram131_run : box12112_15_gram130_left.bind (run row12112Orientation.signs 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532) = box12112_15_gram131_run0 :=
  box12112_15_gram131_run0_eq

def box12112_15_gram131 : Tree 12 := .close 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532
private theorem box12112_15_gram131_checked : box12112_15_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram131_run (by decide +kernel)

private def box12112_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram130_right.bind (run row12112Orientation.signs 5 0x51208673506365326130))).map Grid.toRows)
private def box12112_15_gram132_run0 : Option (Grid 12) := box12112_15_gram132_run0Rows.map Grid.ofRows
private theorem box12112_15_gram132_run0_eq : (box12112_15_gram130_right.bind (run row12112Orientation.signs 5 0x51208673506365326130)) = box12112_15_gram132_run0 := by decide +kernel

private theorem box12112_15_gram132_run : box12112_15_gram130_right.bind (run row12112Orientation.signs 5 0x51208673506365326130) = box12112_15_gram132_run0 :=
  box12112_15_gram132_run0_eq

private def box12112_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram132_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram132_left : Option (Grid 12) := box12112_15_gram132_leftRows.map Grid.ofRows
private theorem box12112_15_gram132_left_eq : splitChild? row12112Orientation.signs box12112_15_gram132_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram132_left := by decide +kernel

private def box12112_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram132_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram132_right : Option (Grid 12) := box12112_15_gram132_rightRows.map Grid.ofRows
private theorem box12112_15_gram132_right_eq : splitChild? row12112Orientation.signs box12112_15_gram132_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram132_right := by decide +kernel

private def box12112_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram132_left.bind (run row12112Orientation.signs 9 0x928686928632927182967296928676838632))).map Grid.toRows)
private def box12112_15_gram133_run0 : Option (Grid 12) := box12112_15_gram133_run0Rows.map Grid.ofRows
private theorem box12112_15_gram133_run0_eq : (box12112_15_gram132_left.bind (run row12112Orientation.signs 9 0x928686928632927182967296928676838632)) = box12112_15_gram133_run0 := by decide +kernel

private theorem box12112_15_gram133_run : box12112_15_gram132_left.bind (run row12112Orientation.signs 9 0x928686928632927182967296928676838632) = box12112_15_gram133_run0 :=
  box12112_15_gram133_run0_eq

def box12112_15_gram133 : Tree 12 := .close 9 0x928686928632927182967296928676838632
private theorem box12112_15_gram133_checked : box12112_15_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram133_run (by decide +kernel)

private theorem box12112_15_gram134_run : box12112_15_gram132_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram132_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram132_right

private def box12112_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram132_right 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram134_left : Option (Grid 12) := box12112_15_gram134_leftRows.map Grid.ofRows
private theorem box12112_15_gram134_left_eq : splitChild? row12112Orientation.signs box12112_15_gram132_right 0 0 2 3 (63717362443012) false = box12112_15_gram134_left := by decide +kernel

private def box12112_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram132_right 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram134_right : Option (Grid 12) := box12112_15_gram134_rightRows.map Grid.ofRows
private theorem box12112_15_gram134_right_eq : splitChild? row12112Orientation.signs box12112_15_gram132_right 0 0 2 3 (63717362443012) true = box12112_15_gram134_right := by decide +kernel

private def box12112_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram134_left.bind (run row12112Orientation.signs 8 0x92717283918393628152813251322130))).map Grid.toRows)
private def box12112_15_gram135_run0 : Option (Grid 12) := box12112_15_gram135_run0Rows.map Grid.ofRows
private theorem box12112_15_gram135_run0_eq : (box12112_15_gram134_left.bind (run row12112Orientation.signs 8 0x92717283918393628152813251322130)) = box12112_15_gram135_run0 := by decide +kernel

private theorem box12112_15_gram135_run : box12112_15_gram134_left.bind (run row12112Orientation.signs 8 0x92717283918393628152813251322130) = box12112_15_gram135_run0 :=
  box12112_15_gram135_run0_eq

private def box12112_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram135_run0 0 0 3 6 (-44241600359424) false).map Grid.toRows)
private def box12112_15_gram135_left : Option (Grid 12) := box12112_15_gram135_leftRows.map Grid.ofRows
private theorem box12112_15_gram135_left_eq : splitChild? row12112Orientation.signs box12112_15_gram135_run0 0 0 3 6 (-44241600359424) false = box12112_15_gram135_left := by decide +kernel

private def box12112_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram135_run0 0 0 3 6 (-44241600359424) true).map Grid.toRows)
private def box12112_15_gram135_right : Option (Grid 12) := box12112_15_gram135_rightRows.map Grid.ofRows
private theorem box12112_15_gram135_right_eq : splitChild? row12112Orientation.signs box12112_15_gram135_run0 0 0 3 6 (-44241600359424) true = box12112_15_gram135_right := by decide +kernel

private def box12112_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram135_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_15_gram136_run0 : Option (Grid 12) := box12112_15_gram136_run0Rows.map Grid.ofRows
private theorem box12112_15_gram136_run0_eq : (box12112_15_gram135_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_15_gram136_run0 := by decide +kernel

private theorem box12112_15_gram136_run : box12112_15_gram135_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_15_gram136_run0 :=
  box12112_15_gram136_run0_eq

def box12112_15_gram136 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_15_gram136_checked : box12112_15_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram135_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram136_run (by decide +kernel)

private def box12112_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram135_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_15_gram137_run0 : Option (Grid 12) := box12112_15_gram137_run0Rows.map Grid.ofRows
private theorem box12112_15_gram137_run0_eq : (box12112_15_gram135_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_15_gram137_run0 := by decide +kernel

private theorem box12112_15_gram137_run : box12112_15_gram135_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_15_gram137_run0 :=
  box12112_15_gram137_run0_eq

private def box12112_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram137_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram137_left : Option (Grid 12) := box12112_15_gram137_leftRows.map Grid.ofRows
private theorem box12112_15_gram137_left_eq : splitChild? row12112Orientation.signs box12112_15_gram137_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram137_left := by decide +kernel

private def box12112_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram137_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram137_right : Option (Grid 12) := box12112_15_gram137_rightRows.map Grid.ofRows
private theorem box12112_15_gram137_right_eq : splitChild? row12112Orientation.signs box12112_15_gram137_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram137_right := by decide +kernel

private def box12112_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram137_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132))).map Grid.toRows)
private def box12112_15_gram138_run0 : Option (Grid 12) := box12112_15_gram138_run0Rows.map Grid.ofRows
private theorem box12112_15_gram138_run0_eq : (box12112_15_gram137_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132)) = box12112_15_gram138_run0 := by decide +kernel

private theorem box12112_15_gram138_run : box12112_15_gram137_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132) = box12112_15_gram138_run0 :=
  box12112_15_gram138_run0_eq

def box12112_15_gram138 : Tree 12 := .close 7 0x8296928692717283918386328132
private theorem box12112_15_gram138_checked : box12112_15_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram138_run (by decide +kernel)

private def box12112_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram137_right.bind (run row12112Orientation.signs 20 0x61946483869284914391927181969286918386929362713292716198928672837183918286328132))).map Grid.toRows)
private def box12112_15_gram139_run0 : Option (Grid 12) := box12112_15_gram139_run0Rows.map Grid.ofRows
private theorem box12112_15_gram139_run0_eq : (box12112_15_gram137_right.bind (run row12112Orientation.signs 20 0x61946483869284914391927181969286918386929362713292716198928672837183918286328132)) = box12112_15_gram139_run0 := by decide +kernel

private theorem box12112_15_gram139_run : box12112_15_gram137_right.bind (run row12112Orientation.signs 20 0x61946483869284914391927181969286918386929362713292716198928672837183918286328132) = box12112_15_gram139_run0 :=
  box12112_15_gram139_run0_eq

def box12112_15_gram139 : Tree 12 := .close 20 0x61946483869284914391927181969286918386929362713292716198928672837183918286328132
private theorem box12112_15_gram139_checked : box12112_15_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram139_run (by decide +kernel)

def box12112_15_gram137 : Tree 12 := .split 3 0x865265326132 2 8 (-125781897624852) box12112_15_gram138 box12112_15_gram139
private theorem box12112_15_gram137_checked : box12112_15_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram137_run box12112_15_gram137_left_eq box12112_15_gram137_right_eq box12112_15_gram138_checked box12112_15_gram139_checked

def box12112_15_gram135 : Tree 12 := .split 8 0x92717283918393628152813251322130 3 6 (-44241600359424) box12112_15_gram136 box12112_15_gram137
private theorem box12112_15_gram135_checked : box12112_15_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram135_run box12112_15_gram135_left_eq box12112_15_gram135_right_eq box12112_15_gram136_checked box12112_15_gram137_checked

private def box12112_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram134_right.bind (run row12112Orientation.signs 11 0x98628652659882969286928595628632653292712130))).map Grid.toRows)
private def box12112_15_gram140_run0 : Option (Grid 12) := box12112_15_gram140_run0Rows.map Grid.ofRows
private theorem box12112_15_gram140_run0_eq : (box12112_15_gram134_right.bind (run row12112Orientation.signs 11 0x98628652659882969286928595628632653292712130)) = box12112_15_gram140_run0 := by decide +kernel

private theorem box12112_15_gram140_run : box12112_15_gram134_right.bind (run row12112Orientation.signs 11 0x98628652659882969286928595628632653292712130) = box12112_15_gram140_run0 :=
  box12112_15_gram140_run0_eq

def box12112_15_gram140 : Tree 12 := .close 11 0x98628652659882969286928595628632653292712130
private theorem box12112_15_gram140_checked : box12112_15_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram140_run (by decide +kernel)

def box12112_15_gram134 : Tree 12 := .split 0 0x0 2 3 (63717362443012) box12112_15_gram135 box12112_15_gram140
private theorem box12112_15_gram134_checked : box12112_15_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram132_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram134_run box12112_15_gram134_left_eq box12112_15_gram134_right_eq box12112_15_gram135_checked box12112_15_gram140_checked

def box12112_15_gram132 : Tree 12 := .split 5 0x51208673506365326130 2 8 (-137347822306155) box12112_15_gram133 box12112_15_gram134
private theorem box12112_15_gram132_checked : box12112_15_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram130_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram132_run box12112_15_gram132_left_eq box12112_15_gram132_right_eq box12112_15_gram133_checked box12112_15_gram134_checked

def box12112_15_gram130 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-56193265633395) box12112_15_gram131 box12112_15_gram132
private theorem box12112_15_gram130_checked : box12112_15_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram130_run box12112_15_gram130_left_eq box12112_15_gram130_right_eq box12112_15_gram131_checked box12112_15_gram132_checked

def box12112_15_gram86 : Tree 12 := .split 0 0x0 2 3 (49707766793048) box12112_15_gram87 box12112_15_gram130
theorem box12112_15_gram86_checked : box12112_15_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram86_run box12112_15_gram86_left_eq box12112_15_gram86_right_eq box12112_15_gram87_checked box12112_15_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
