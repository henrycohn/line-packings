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
private theorem box12112_17_gram88_run : box12112_17_gram72_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram72_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram72_right

private def box12112_17_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram72_right 0 0 2 3 (50265621013678) false).map Grid.toRows)
private def box12112_17_gram88_left : Option (Grid 12) := box12112_17_gram88_leftRows.map Grid.ofRows
private theorem box12112_17_gram88_left_eq : splitChild? row12112Orientation.signs box12112_17_gram72_right 0 0 2 3 (50265621013678) false = box12112_17_gram88_left := by decide +kernel

private def box12112_17_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram72_right 0 0 2 3 (50265621013678) true).map Grid.toRows)
private def box12112_17_gram88_right : Option (Grid 12) := box12112_17_gram88_rightRows.map Grid.ofRows
private theorem box12112_17_gram88_right_eq : splitChild? row12112Orientation.signs box12112_17_gram72_right 0 0 2 3 (50265621013678) true = box12112_17_gram88_right := by decide +kernel

private def box12112_17_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram88_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_17_gram89_run0 : Option (Grid 12) := box12112_17_gram89_run0Rows.map Grid.ofRows
private theorem box12112_17_gram89_run0_eq : (box12112_17_gram88_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_17_gram89_run0 := by decide +kernel

private theorem box12112_17_gram89_run : box12112_17_gram88_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_17_gram89_run0 :=
  box12112_17_gram89_run0_eq

private def box12112_17_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram89_run0 0 0 3 6 (-55197468148198) false).map Grid.toRows)
private def box12112_17_gram89_left : Option (Grid 12) := box12112_17_gram89_leftRows.map Grid.ofRows
private theorem box12112_17_gram89_left_eq : splitChild? row12112Orientation.signs box12112_17_gram89_run0 0 0 3 6 (-55197468148198) false = box12112_17_gram89_left := by decide +kernel

private def box12112_17_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram89_run0 0 0 3 6 (-55197468148198) true).map Grid.toRows)
private def box12112_17_gram89_right : Option (Grid 12) := box12112_17_gram89_rightRows.map Grid.ofRows
private theorem box12112_17_gram89_right_eq : splitChild? row12112Orientation.signs box12112_17_gram89_run0 0 0 3 6 (-55197468148198) true = box12112_17_gram89_right := by decide +kernel

private def box12112_17_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram89_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_17_gram90_run0 : Option (Grid 12) := box12112_17_gram90_run0Rows.map Grid.ofRows
private theorem box12112_17_gram90_run0_eq : (box12112_17_gram89_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_17_gram90_run0 := by decide +kernel

private theorem box12112_17_gram90_run : box12112_17_gram89_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_17_gram90_run0 :=
  box12112_17_gram90_run0_eq

private def box12112_17_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram90_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram90_left : Option (Grid 12) := box12112_17_gram90_leftRows.map Grid.ofRows
private theorem box12112_17_gram90_left_eq : splitChild? row12112Orientation.signs box12112_17_gram90_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram90_left := by decide +kernel

private def box12112_17_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram90_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram90_right : Option (Grid 12) := box12112_17_gram90_rightRows.map Grid.ofRows
private theorem box12112_17_gram90_right_eq : splitChild? row12112Orientation.signs box12112_17_gram90_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram90_right := by decide +kernel

private def box12112_17_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram90_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram91_run0 : Option (Grid 12) := box12112_17_gram91_run0Rows.map Grid.ofRows
private theorem box12112_17_gram91_run0_eq : (box12112_17_gram90_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram91_run0 := by decide +kernel

private theorem box12112_17_gram91_run : box12112_17_gram90_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram91_run0 :=
  box12112_17_gram91_run0_eq

private def box12112_17_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram91_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram91_left : Option (Grid 12) := box12112_17_gram91_leftRows.map Grid.ofRows
private theorem box12112_17_gram91_left_eq : splitChild? row12112Orientation.signs box12112_17_gram91_run0 0 0 2 3 (36519799600684) false = box12112_17_gram91_left := by decide +kernel

private def box12112_17_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram91_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram91_right : Option (Grid 12) := box12112_17_gram91_rightRows.map Grid.ofRows
private theorem box12112_17_gram91_right_eq : splitChild? row12112Orientation.signs box12112_17_gram91_run0 0 0 2 3 (36519799600684) true = box12112_17_gram91_right := by decide +kernel

private def box12112_17_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram91_left.bind (run row12112Orientation.signs 2 0x92712130))).map Grid.toRows)
private def box12112_17_gram92_run0 : Option (Grid 12) := box12112_17_gram92_run0Rows.map Grid.ofRows
private theorem box12112_17_gram92_run0_eq : (box12112_17_gram91_left.bind (run row12112Orientation.signs 2 0x92712130)) = box12112_17_gram92_run0 := by decide +kernel

private theorem box12112_17_gram92_run : box12112_17_gram91_left.bind (run row12112Orientation.signs 2 0x92712130) = box12112_17_gram92_run0 :=
  box12112_17_gram92_run0_eq

private def box12112_17_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram92_run0 0 0 3 6 (-67120662441339) false).map Grid.toRows)
private def box12112_17_gram92_left : Option (Grid 12) := box12112_17_gram92_leftRows.map Grid.ofRows
private theorem box12112_17_gram92_left_eq : splitChild? row12112Orientation.signs box12112_17_gram92_run0 0 0 3 6 (-67120662441339) false = box12112_17_gram92_left := by decide +kernel

private def box12112_17_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram92_run0 0 0 3 6 (-67120662441339) true).map Grid.toRows)
private def box12112_17_gram92_right : Option (Grid 12) := box12112_17_gram92_rightRows.map Grid.ofRows
private theorem box12112_17_gram92_right_eq : splitChild? row12112Orientation.signs box12112_17_gram92_run0 0 0 3 6 (-67120662441339) true = box12112_17_gram92_right := by decide +kernel

private def box12112_17_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram92_left.bind (run row12112Orientation.signs 10 0x9285956395829362927192868673726386326532))).map Grid.toRows)
private def box12112_17_gram93_run0 : Option (Grid 12) := box12112_17_gram93_run0Rows.map Grid.ofRows
private theorem box12112_17_gram93_run0_eq : (box12112_17_gram92_left.bind (run row12112Orientation.signs 10 0x9285956395829362927192868673726386326532)) = box12112_17_gram93_run0 := by decide +kernel

private theorem box12112_17_gram93_run : box12112_17_gram92_left.bind (run row12112Orientation.signs 10 0x9285956395829362927192868673726386326532) = box12112_17_gram93_run0 :=
  box12112_17_gram93_run0_eq

def box12112_17_gram93 : Tree 12 := .close 10 0x9285956395829362927192868673726386326532
private theorem box12112_17_gram93_checked : box12112_17_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram93_run (by decide +kernel)

private def box12112_17_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram92_right.bind (run row12112Orientation.signs 3 0x867393626532))).map Grid.toRows)
private def box12112_17_gram94_run0 : Option (Grid 12) := box12112_17_gram94_run0Rows.map Grid.ofRows
private theorem box12112_17_gram94_run0_eq : (box12112_17_gram92_right.bind (run row12112Orientation.signs 3 0x867393626532)) = box12112_17_gram94_run0 := by decide +kernel

private theorem box12112_17_gram94_run : box12112_17_gram92_right.bind (run row12112Orientation.signs 3 0x867393626532) = box12112_17_gram94_run0 :=
  box12112_17_gram94_run0_eq

private def box12112_17_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram94_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram94_left : Option (Grid 12) := box12112_17_gram94_leftRows.map Grid.ofRows
private theorem box12112_17_gram94_left_eq : splitChild? row12112Orientation.signs box12112_17_gram94_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram94_left := by decide +kernel

private def box12112_17_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram94_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram94_right : Option (Grid 12) := box12112_17_gram94_rightRows.map Grid.ofRows
private theorem box12112_17_gram94_right_eq : splitChild? row12112Orientation.signs box12112_17_gram94_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram94_right := by decide +kernel

private def box12112_17_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram94_left.bind (run row12112Orientation.signs 14 0x63956593956395829271927693659582917271329286768372838632))).map Grid.toRows)
private def box12112_17_gram95_run0 : Option (Grid 12) := box12112_17_gram95_run0Rows.map Grid.ofRows
private theorem box12112_17_gram95_run0_eq : (box12112_17_gram94_left.bind (run row12112Orientation.signs 14 0x63956593956395829271927693659582917271329286768372838632)) = box12112_17_gram95_run0 := by decide +kernel

private theorem box12112_17_gram95_run : box12112_17_gram94_left.bind (run row12112Orientation.signs 14 0x63956593956395829271927693659582917271329286768372838632) = box12112_17_gram95_run0 :=
  box12112_17_gram95_run0_eq

def box12112_17_gram95 : Tree 12 := .close 14 0x63956593956395829271927693659582917271329286768372838632
private theorem box12112_17_gram95_checked : box12112_17_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram95_run (by decide +kernel)

private def box12112_17_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram94_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632))).map Grid.toRows)
private def box12112_17_gram96_run0 : Option (Grid 12) := box12112_17_gram96_run0Rows.map Grid.ofRows
private theorem box12112_17_gram96_run0_eq : (box12112_17_gram94_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632)) = box12112_17_gram96_run0 := by decide +kernel

private theorem box12112_17_gram96_run : box12112_17_gram94_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632) = box12112_17_gram96_run0 :=
  box12112_17_gram96_run0_eq

def box12112_17_gram96 : Tree 12 := .close 6 0x928692859563658253828632
private theorem box12112_17_gram96_checked : box12112_17_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram96_run (by decide +kernel)

def box12112_17_gram94 : Tree 12 := .split 3 0x867393626532 2 8 (-149506922515528) box12112_17_gram95 box12112_17_gram96
private theorem box12112_17_gram94_checked : box12112_17_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram94_run box12112_17_gram94_left_eq box12112_17_gram94_right_eq box12112_17_gram95_checked box12112_17_gram96_checked

def box12112_17_gram92 : Tree 12 := .split 2 0x92712130 3 6 (-67120662441339) box12112_17_gram93 box12112_17_gram94
private theorem box12112_17_gram92_checked : box12112_17_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram91_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram92_run box12112_17_gram92_left_eq box12112_17_gram92_right_eq box12112_17_gram93_checked box12112_17_gram94_checked

private def box12112_17_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram91_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_17_gram97_run0 : Option (Grid 12) := box12112_17_gram97_run0Rows.map Grid.ofRows
private theorem box12112_17_gram97_run0_eq : (box12112_17_gram91_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_17_gram97_run0 := by decide +kernel

private theorem box12112_17_gram97_run : box12112_17_gram91_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_17_gram97_run0 :=
  box12112_17_gram97_run0_eq

def box12112_17_gram97 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_17_gram97_checked : box12112_17_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram97_run (by decide +kernel)

def box12112_17_gram91 : Tree 12 := .split 1 0x7283 2 3 (36519799600684) box12112_17_gram92 box12112_17_gram97
private theorem box12112_17_gram91_checked : box12112_17_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram91_run box12112_17_gram91_left_eq box12112_17_gram91_right_eq box12112_17_gram92_checked box12112_17_gram97_checked

private theorem box12112_17_gram98_run : box12112_17_gram90_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram90_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram90_right

private def box12112_17_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram90_right 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram98_left : Option (Grid 12) := box12112_17_gram98_leftRows.map Grid.ofRows
private theorem box12112_17_gram98_left_eq : splitChild? row12112Orientation.signs box12112_17_gram90_right 0 0 2 3 (36519799600684) false = box12112_17_gram98_left := by decide +kernel

private def box12112_17_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram90_right 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram98_right : Option (Grid 12) := box12112_17_gram98_rightRows.map Grid.ofRows
private theorem box12112_17_gram98_right_eq : splitChild? row12112Orientation.signs box12112_17_gram90_right 0 0 2 3 (36519799600684) true = box12112_17_gram98_right := by decide +kernel

private def box12112_17_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram98_left.bind (run row12112Orientation.signs 1 0x5382))).map Grid.toRows)
private def box12112_17_gram99_run0 : Option (Grid 12) := box12112_17_gram99_run0Rows.map Grid.ofRows
private theorem box12112_17_gram99_run0_eq : (box12112_17_gram98_left.bind (run row12112Orientation.signs 1 0x5382)) = box12112_17_gram99_run0 := by decide +kernel

private theorem box12112_17_gram99_run : box12112_17_gram98_left.bind (run row12112Orientation.signs 1 0x5382) = box12112_17_gram99_run0 :=
  box12112_17_gram99_run0_eq

private def box12112_17_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram99_run0 0 0 3 6 (-67120662441339) false).map Grid.toRows)
private def box12112_17_gram99_left : Option (Grid 12) := box12112_17_gram99_leftRows.map Grid.ofRows
private theorem box12112_17_gram99_left_eq : splitChild? row12112Orientation.signs box12112_17_gram99_run0 0 0 3 6 (-67120662441339) false = box12112_17_gram99_left := by decide +kernel

private def box12112_17_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram99_run0 0 0 3 6 (-67120662441339) true).map Grid.toRows)
private def box12112_17_gram99_right : Option (Grid 12) := box12112_17_gram99_rightRows.map Grid.ofRows
private theorem box12112_17_gram99_right_eq : splitChild? row12112Orientation.signs box12112_17_gram99_run0 0 0 3 6 (-67120662441339) true = box12112_17_gram99_right := by decide +kernel

private def box12112_17_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram99_left.bind (run row12112Orientation.signs 6 0x829692869285956386326532))).map Grid.toRows)
private def box12112_17_gram100_run0 : Option (Grid 12) := box12112_17_gram100_run0Rows.map Grid.ofRows
private theorem box12112_17_gram100_run0_eq : (box12112_17_gram99_left.bind (run row12112Orientation.signs 6 0x829692869285956386326532)) = box12112_17_gram100_run0 := by decide +kernel

private theorem box12112_17_gram100_run : box12112_17_gram99_left.bind (run row12112Orientation.signs 6 0x829692869285956386326532) = box12112_17_gram100_run0 :=
  box12112_17_gram100_run0_eq

def box12112_17_gram100 : Tree 12 := .close 6 0x829692869285956386326532
private theorem box12112_17_gram100_checked : box12112_17_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram100_run (by decide +kernel)

private def box12112_17_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram99_right.bind (run row12112Orientation.signs 12 0x829692869285956386526598539895639365958686326532))).map Grid.toRows)
private def box12112_17_gram101_run0 : Option (Grid 12) := box12112_17_gram101_run0Rows.map Grid.ofRows
private theorem box12112_17_gram101_run0_eq : (box12112_17_gram99_right.bind (run row12112Orientation.signs 12 0x829692869285956386526598539895639365958686326532)) = box12112_17_gram101_run0 := by decide +kernel

private theorem box12112_17_gram101_run : box12112_17_gram99_right.bind (run row12112Orientation.signs 12 0x829692869285956386526598539895639365958686326532) = box12112_17_gram101_run0 :=
  box12112_17_gram101_run0_eq

def box12112_17_gram101 : Tree 12 := .close 12 0x829692869285956386526598539895639365958686326532
private theorem box12112_17_gram101_checked : box12112_17_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram101_run (by decide +kernel)

def box12112_17_gram99 : Tree 12 := .split 1 0x5382 3 6 (-67120662441339) box12112_17_gram100 box12112_17_gram101
private theorem box12112_17_gram99_checked : box12112_17_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram99_run box12112_17_gram99_left_eq box12112_17_gram99_right_eq box12112_17_gram100_checked box12112_17_gram101_checked

private def box12112_17_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram98_right.bind (run row12112Orientation.signs 16 0x9862865286326598829692859563956292639362927171327283863265322130))).map Grid.toRows)
private def box12112_17_gram102_run0 : Option (Grid 12) := box12112_17_gram102_run0Rows.map Grid.ofRows
private theorem box12112_17_gram102_run0_eq : (box12112_17_gram98_right.bind (run row12112Orientation.signs 16 0x9862865286326598829692859563956292639362927171327283863265322130)) = box12112_17_gram102_run0 := by decide +kernel

private theorem box12112_17_gram102_run : box12112_17_gram98_right.bind (run row12112Orientation.signs 16 0x9862865286326598829692859563956292639362927171327283863265322130) = box12112_17_gram102_run0 :=
  box12112_17_gram102_run0_eq

def box12112_17_gram102 : Tree 12 := .close 16 0x9862865286326598829692859563956292639362927171327283863265322130
private theorem box12112_17_gram102_checked : box12112_17_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram102_run (by decide +kernel)

def box12112_17_gram98 : Tree 12 := .split 0 0x0 2 3 (36519799600684) box12112_17_gram99 box12112_17_gram102
private theorem box12112_17_gram98_checked : box12112_17_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram98_run box12112_17_gram98_left_eq box12112_17_gram98_right_eq box12112_17_gram99_checked box12112_17_gram102_checked

def box12112_17_gram90 : Tree 12 := .split 2 0x86737263 2 8 (-137985745758452) box12112_17_gram91 box12112_17_gram98
private theorem box12112_17_gram90_checked : box12112_17_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram89_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram90_run box12112_17_gram90_left_eq box12112_17_gram90_right_eq box12112_17_gram91_checked box12112_17_gram98_checked

private def box12112_17_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram89_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_17_gram103_run0 : Option (Grid 12) := box12112_17_gram103_run0Rows.map Grid.ofRows
private theorem box12112_17_gram103_run0_eq : (box12112_17_gram89_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_17_gram103_run0 := by decide +kernel

private theorem box12112_17_gram103_run : box12112_17_gram89_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_17_gram103_run0 :=
  box12112_17_gram103_run0_eq

private def box12112_17_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram103_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram103_left : Option (Grid 12) := box12112_17_gram103_leftRows.map Grid.ofRows
private theorem box12112_17_gram103_left_eq : splitChild? row12112Orientation.signs box12112_17_gram103_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram103_left := by decide +kernel

private def box12112_17_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram103_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram103_right : Option (Grid 12) := box12112_17_gram103_rightRows.map Grid.ofRows
private theorem box12112_17_gram103_right_eq : splitChild? row12112Orientation.signs box12112_17_gram103_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram103_right := by decide +kernel

private theorem box12112_17_gram104_run : box12112_17_gram103_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram103_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram103_left

private def box12112_17_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram103_left 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram104_left : Option (Grid 12) := box12112_17_gram104_leftRows.map Grid.ofRows
private theorem box12112_17_gram104_left_eq : splitChild? row12112Orientation.signs box12112_17_gram103_left 0 0 2 3 (36519799600684) false = box12112_17_gram104_left := by decide +kernel

private def box12112_17_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram103_left 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram104_right : Option (Grid 12) := box12112_17_gram104_rightRows.map Grid.ofRows
private theorem box12112_17_gram104_right_eq : splitChild? row12112Orientation.signs box12112_17_gram103_left 0 0 2 3 (36519799600684) true = box12112_17_gram104_right := by decide +kernel

private def box12112_17_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram104_left.bind (run row12112Orientation.signs 5 0x72835162865265322130))).map Grid.toRows)
private def box12112_17_gram105_run0 : Option (Grid 12) := box12112_17_gram105_run0Rows.map Grid.ofRows
private theorem box12112_17_gram105_run0_eq : (box12112_17_gram104_left.bind (run row12112Orientation.signs 5 0x72835162865265322130)) = box12112_17_gram105_run0 := by decide +kernel

private theorem box12112_17_gram105_run : box12112_17_gram104_left.bind (run row12112Orientation.signs 5 0x72835162865265322130) = box12112_17_gram105_run0 :=
  box12112_17_gram105_run0_eq

private def box12112_17_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram105_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram105_left : Option (Grid 12) := box12112_17_gram105_leftRows.map Grid.ofRows
private theorem box12112_17_gram105_left_eq : splitChild? row12112Orientation.signs box12112_17_gram105_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram105_left := by decide +kernel

private def box12112_17_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram105_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram105_right : Option (Grid 12) := box12112_17_gram105_rightRows.map Grid.ofRows
private theorem box12112_17_gram105_right_eq : splitChild? row12112Orientation.signs box12112_17_gram105_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram105_right := by decide +kernel

private def box12112_17_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram105_left.bind (run row12112Orientation.signs 8 0x92717283728575327285753272636532))).map Grid.toRows)
private def box12112_17_gram106_run0 : Option (Grid 12) := box12112_17_gram106_run0Rows.map Grid.ofRows
private theorem box12112_17_gram106_run0_eq : (box12112_17_gram105_left.bind (run row12112Orientation.signs 8 0x92717283728575327285753272636532)) = box12112_17_gram106_run0 := by decide +kernel

private theorem box12112_17_gram106_run : box12112_17_gram105_left.bind (run row12112Orientation.signs 8 0x92717283728575327285753272636532) = box12112_17_gram106_run0 :=
  box12112_17_gram106_run0_eq

private def box12112_17_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram106_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram106_left : Option (Grid 12) := box12112_17_gram106_leftRows.map Grid.ofRows
private theorem box12112_17_gram106_left_eq : splitChild? row12112Orientation.signs box12112_17_gram106_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram106_left := by decide +kernel

private def box12112_17_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram106_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram106_right : Option (Grid 12) := box12112_17_gram106_rightRows.map Grid.ofRows
private theorem box12112_17_gram106_right_eq : splitChild? row12112Orientation.signs box12112_17_gram106_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram106_right := by decide +kernel

private def box12112_17_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram106_left.bind (run row12112Orientation.signs 4 0x9172928672838632))).map Grid.toRows)
private def box12112_17_gram107_run0 : Option (Grid 12) := box12112_17_gram107_run0Rows.map Grid.ofRows
private theorem box12112_17_gram107_run0_eq : (box12112_17_gram106_left.bind (run row12112Orientation.signs 4 0x9172928672838632)) = box12112_17_gram107_run0 := by decide +kernel

private theorem box12112_17_gram107_run : box12112_17_gram106_left.bind (run row12112Orientation.signs 4 0x9172928672838632) = box12112_17_gram107_run0 :=
  box12112_17_gram107_run0_eq

private def box12112_17_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram107_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram107_left : Option (Grid 12) := box12112_17_gram107_leftRows.map Grid.ofRows
private theorem box12112_17_gram107_left_eq : splitChild? row12112Orientation.signs box12112_17_gram107_run0 0 0 2 3 (29646888894187) false = box12112_17_gram107_left := by decide +kernel

private def box12112_17_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram107_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram107_right : Option (Grid 12) := box12112_17_gram107_rightRows.map Grid.ofRows
private theorem box12112_17_gram107_right_eq : splitChild? row12112Orientation.signs box12112_17_gram107_run0 0 0 2 3 (29646888894187) true = box12112_17_gram107_right := by decide +kernel

private def box12112_17_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram107_left.bind (run row12112Orientation.signs 12 0x956395626532539692839582936265329271927676837283))).map Grid.toRows)
private def box12112_17_gram108_run0 : Option (Grid 12) := box12112_17_gram108_run0Rows.map Grid.ofRows
private theorem box12112_17_gram108_run0_eq : (box12112_17_gram107_left.bind (run row12112Orientation.signs 12 0x956395626532539692839582936265329271927676837283)) = box12112_17_gram108_run0 := by decide +kernel

private theorem box12112_17_gram108_run : box12112_17_gram107_left.bind (run row12112Orientation.signs 12 0x956395626532539692839582936265329271927676837283) = box12112_17_gram108_run0 :=
  box12112_17_gram108_run0_eq

def box12112_17_gram108 : Tree 12 := .close 12 0x956395626532539692839582936265329271927676837283
private theorem box12112_17_gram108_checked : box12112_17_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram108_run (by decide +kernel)

private def box12112_17_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram107_right.bind (run row12112Orientation.signs 8 0x32969286869392639362863292712130))).map Grid.toRows)
private def box12112_17_gram109_run0 : Option (Grid 12) := box12112_17_gram109_run0Rows.map Grid.ofRows
private theorem box12112_17_gram109_run0_eq : (box12112_17_gram107_right.bind (run row12112Orientation.signs 8 0x32969286869392639362863292712130)) = box12112_17_gram109_run0 := by decide +kernel

private theorem box12112_17_gram109_run : box12112_17_gram107_right.bind (run row12112Orientation.signs 8 0x32969286869392639362863292712130) = box12112_17_gram109_run0 :=
  box12112_17_gram109_run0_eq

def box12112_17_gram109 : Tree 12 := .close 8 0x32969286869392639362863292712130
private theorem box12112_17_gram109_checked : box12112_17_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram109_run (by decide +kernel)

def box12112_17_gram107 : Tree 12 := .split 4 0x9172928672838632 2 3 (29646888894187) box12112_17_gram108 box12112_17_gram109
private theorem box12112_17_gram107_checked : box12112_17_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram107_run box12112_17_gram107_left_eq box12112_17_gram107_right_eq box12112_17_gram108_checked box12112_17_gram109_checked

private def box12112_17_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram106_right.bind (run row12112Orientation.signs 14 0x98628632829692639283927193869286936572839582658253828632))).map Grid.toRows)
private def box12112_17_gram110_run0 : Option (Grid 12) := box12112_17_gram110_run0Rows.map Grid.ofRows
private theorem box12112_17_gram110_run0_eq : (box12112_17_gram106_right.bind (run row12112Orientation.signs 14 0x98628632829692639283927193869286936572839582658253828632)) = box12112_17_gram110_run0 := by decide +kernel

private theorem box12112_17_gram110_run : box12112_17_gram106_right.bind (run row12112Orientation.signs 14 0x98628632829692639283927193869286936572839582658253828632) = box12112_17_gram110_run0 :=
  box12112_17_gram110_run0_eq

def box12112_17_gram110 : Tree 12 := .close 14 0x98628632829692639283927193869286936572839582658253828632
private theorem box12112_17_gram110_checked : box12112_17_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram110_run (by decide +kernel)

def box12112_17_gram106 : Tree 12 := .split 8 0x92717283728575327285753272636532 2 8 (-149506922515528) box12112_17_gram107 box12112_17_gram110
private theorem box12112_17_gram106_checked : box12112_17_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram105_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram106_run box12112_17_gram106_left_eq box12112_17_gram106_right_eq box12112_17_gram107_checked box12112_17_gram110_checked

private def box12112_17_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram105_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_17_gram111_run0 : Option (Grid 12) := box12112_17_gram111_run0Rows.map Grid.ofRows
private theorem box12112_17_gram111_run0_eq : (box12112_17_gram105_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_17_gram111_run0 := by decide +kernel

private theorem box12112_17_gram111_run : box12112_17_gram105_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_17_gram111_run0 :=
  box12112_17_gram111_run0_eq

private def box12112_17_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram111_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram111_left : Option (Grid 12) := box12112_17_gram111_leftRows.map Grid.ofRows
private theorem box12112_17_gram111_left_eq : splitChild? row12112Orientation.signs box12112_17_gram111_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram111_left := by decide +kernel

private def box12112_17_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram111_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram111_right : Option (Grid 12) := box12112_17_gram111_rightRows.map Grid.ofRows
private theorem box12112_17_gram111_right_eq : splitChild? row12112Orientation.signs box12112_17_gram111_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram111_right := by decide +kernel

private def box12112_17_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram111_left.bind (run row12112Orientation.signs 2 0xa2857283))).map Grid.toRows)
private def box12112_17_gram112_run0 : Option (Grid 12) := box12112_17_gram112_run0Rows.map Grid.ofRows
private theorem box12112_17_gram112_run0_eq : (box12112_17_gram111_left.bind (run row12112Orientation.signs 2 0xa2857283)) = box12112_17_gram112_run0 := by decide +kernel

private theorem box12112_17_gram112_run : box12112_17_gram111_left.bind (run row12112Orientation.signs 2 0xa2857283) = box12112_17_gram112_run0 :=
  box12112_17_gram112_run0_eq

private def box12112_17_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram112_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram112_left : Option (Grid 12) := box12112_17_gram112_leftRows.map Grid.ofRows
private theorem box12112_17_gram112_left_eq : splitChild? row12112Orientation.signs box12112_17_gram112_run0 0 0 2 3 (29646888894187) false = box12112_17_gram112_left := by decide +kernel

private def box12112_17_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram112_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram112_right : Option (Grid 12) := box12112_17_gram112_rightRows.map Grid.ofRows
private theorem box12112_17_gram112_right_eq : splitChild? row12112Orientation.signs box12112_17_gram112_run0 0 0 2 3 (29646888894187) true = box12112_17_gram112_right := by decide +kernel

private def box12112_17_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram112_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b563b372a152b87151baa2b7b1a5b863b563b263b163b372b132a721a194b263b163b372917265328132713251329286b27676837283816351635382863261322130))).map Grid.toRows)
private def box12112_17_gram113_run0 : Option (Grid 12) := box12112_17_gram113_run0Rows.map Grid.ofRows
private theorem box12112_17_gram113_run0_eq : (box12112_17_gram112_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b563b372a152b87151baa2b7b1a5b863b563b263b163b372b132a721a194b263b163b372917265328132713251329286b27676837283816351635382863261322130)) = box12112_17_gram113_run0 := by decide +kernel

private def box12112_17_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram113_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a5b563))).map Grid.toRows)
private def box12112_17_gram113_run32 : Option (Grid 12) := box12112_17_gram113_run32Rows.map Grid.ofRows
private theorem box12112_17_gram113_run32_eq : (box12112_17_gram113_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a5b563)) = box12112_17_gram113_run32 := by decide +kernel

private theorem box12112_17_gram113_run : box12112_17_gram112_left.bind (run row12112Orientation.signs 37 0x51baa1b8a8b5b1a5b563b372a152b87151baa2b7b1a5b863b563b263b163b372b132a721a194b263b163b372917265328132713251329286b27676837283816351635382863261322130) = box12112_17_gram113_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a8b5b1a5b563b372a152b87151baa2b7b1a5b863b563b263b163b372b132a721a194b263b163b372917265328132713251329286b27676837283816351635382863261322130 box12112_17_gram113_run0_eq (box12112_17_gram113_run32_eq)

def box12112_17_gram113 : Tree 12 := .close 37 0x51baa1b8a8b5b1a5b563b372a152b87151baa2b7b1a5b863b563b263b163b372b132a721a194b263b163b372917265328132713251329286b27676837283816351635382863261322130
private theorem box12112_17_gram113_checked : box12112_17_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram113_run (by decide +kernel)

private def box12112_17_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram112_right.bind (run row12112Orientation.signs 15 0x829692639362927192867283918393628652863265328132713292712130))).map Grid.toRows)
private def box12112_17_gram114_run0 : Option (Grid 12) := box12112_17_gram114_run0Rows.map Grid.ofRows
private theorem box12112_17_gram114_run0_eq : (box12112_17_gram112_right.bind (run row12112Orientation.signs 15 0x829692639362927192867283918393628652863265328132713292712130)) = box12112_17_gram114_run0 := by decide +kernel

private theorem box12112_17_gram114_run : box12112_17_gram112_right.bind (run row12112Orientation.signs 15 0x829692639362927192867283918393628652863265328132713292712130) = box12112_17_gram114_run0 :=
  box12112_17_gram114_run0_eq

def box12112_17_gram114 : Tree 12 := .close 15 0x829692639362927192867283918393628652863265328132713292712130
private theorem box12112_17_gram114_checked : box12112_17_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram114_run (by decide +kernel)

def box12112_17_gram112 : Tree 12 := .split 2 0xa2857283 2 3 (29646888894187) box12112_17_gram113 box12112_17_gram114
private theorem box12112_17_gram112_checked : box12112_17_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram112_run box12112_17_gram112_left_eq box12112_17_gram112_right_eq box12112_17_gram113_checked box12112_17_gram114_checked

private def box12112_17_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram111_right.bind (run row12112Orientation.signs 22 0xa285a8b5b873b263b372b832b532b263b372b263b372b263b1635163b3729286b27676837283816353828632))).map Grid.toRows)
private def box12112_17_gram115_run0 : Option (Grid 12) := box12112_17_gram115_run0Rows.map Grid.ofRows
private theorem box12112_17_gram115_run0_eq : (box12112_17_gram111_right.bind (run row12112Orientation.signs 22 0xa285a8b5b873b263b372b832b532b263b372b263b372b263b1635163b3729286b27676837283816353828632)) = box12112_17_gram115_run0 := by decide +kernel

private theorem box12112_17_gram115_run : box12112_17_gram111_right.bind (run row12112Orientation.signs 22 0xa285a8b5b873b263b372b832b532b263b372b263b372b263b1635163b3729286b27676837283816353828632) = box12112_17_gram115_run0 :=
  box12112_17_gram115_run0_eq

private def box12112_17_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram115_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram115_left : Option (Grid 12) := box12112_17_gram115_leftRows.map Grid.ofRows
private theorem box12112_17_gram115_left_eq : splitChild? row12112Orientation.signs box12112_17_gram115_run0 0 0 2 3 (29646888894187) false = box12112_17_gram115_left := by decide +kernel

private def box12112_17_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram115_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram115_right : Option (Grid 12) := box12112_17_gram115_rightRows.map Grid.ofRows
private theorem box12112_17_gram115_right_eq : splitChild? row12112Orientation.signs box12112_17_gram115_run0 0 0 2 3 (29646888894187) true = box12112_17_gram115_right := by decide +kernel

private def box12112_17_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram115_left.bind (run row12112Orientation.signs 23 0xb1a5a1949172b532b132713251ba927676b376837283b563b26351635382a182b37286326532b132813261322130))).map Grid.toRows)
private def box12112_17_gram116_run0 : Option (Grid 12) := box12112_17_gram116_run0Rows.map Grid.ofRows
private theorem box12112_17_gram116_run0_eq : (box12112_17_gram115_left.bind (run row12112Orientation.signs 23 0xb1a5a1949172b532b132713251ba927676b376837283b563b26351635382a182b37286326532b132813261322130)) = box12112_17_gram116_run0 := by decide +kernel

private theorem box12112_17_gram116_run : box12112_17_gram115_left.bind (run row12112Orientation.signs 23 0xb1a5a1949172b532b132713251ba927676b376837283b563b26351635382a182b37286326532b132813261322130) = box12112_17_gram116_run0 :=
  box12112_17_gram116_run0_eq

def box12112_17_gram116 : Tree 12 := .close 23 0xb1a5a1949172b532b132713251ba927676b376837283b563b26351635382a182b37286326532b132813261322130
private theorem box12112_17_gram116_checked : box12112_17_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram116_run (by decide +kernel)

private def box12112_17_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram115_right.bind (run row12112Orientation.signs 6 0xb1a5a1949172b13251322130))).map Grid.toRows)
private def box12112_17_gram117_run0 : Option (Grid 12) := box12112_17_gram117_run0Rows.map Grid.ofRows
private theorem box12112_17_gram117_run0_eq : (box12112_17_gram115_right.bind (run row12112Orientation.signs 6 0xb1a5a1949172b13251322130)) = box12112_17_gram117_run0 := by decide +kernel

private theorem box12112_17_gram117_run : box12112_17_gram115_right.bind (run row12112Orientation.signs 6 0xb1a5a1949172b13251322130) = box12112_17_gram117_run0 :=
  box12112_17_gram117_run0_eq

def box12112_17_gram117 : Tree 12 := .close 6 0xb1a5a1949172b13251322130
private theorem box12112_17_gram117_checked : box12112_17_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram117_run (by decide +kernel)

def box12112_17_gram115 : Tree 12 := .split 22 0xa285a8b5b873b263b372b832b532b263b372b263b372b263b1635163b3729286b27676837283816353828632 2 3 (29646888894187) box12112_17_gram116 box12112_17_gram117
private theorem box12112_17_gram115_checked : box12112_17_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram115_run box12112_17_gram115_left_eq box12112_17_gram115_right_eq box12112_17_gram116_checked box12112_17_gram117_checked

def box12112_17_gram111 : Tree 12 := .split 1 0x6132 2 8 (-149506922515528) box12112_17_gram112 box12112_17_gram115
private theorem box12112_17_gram111_checked : box12112_17_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram111_run box12112_17_gram111_left_eq box12112_17_gram111_right_eq box12112_17_gram112_checked box12112_17_gram115_checked

def box12112_17_gram105 : Tree 12 := .split 5 0x72835162865265322130 3 6 (-43274273855057) box12112_17_gram106 box12112_17_gram111
private theorem box12112_17_gram105_checked : box12112_17_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram105_run box12112_17_gram105_left_eq box12112_17_gram105_right_eq box12112_17_gram106_checked box12112_17_gram111_checked

private def box12112_17_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram104_right.bind (run row12112Orientation.signs 14 0x92717285918393627532927175217283516286328132613251322130))).map Grid.toRows)
private def box12112_17_gram118_run0 : Option (Grid 12) := box12112_17_gram118_run0Rows.map Grid.ofRows
private theorem box12112_17_gram118_run0_eq : (box12112_17_gram104_right.bind (run row12112Orientation.signs 14 0x92717285918393627532927175217283516286328132613251322130)) = box12112_17_gram118_run0 := by decide +kernel

private theorem box12112_17_gram118_run : box12112_17_gram104_right.bind (run row12112Orientation.signs 14 0x92717285918393627532927175217283516286328132613251322130) = box12112_17_gram118_run0 :=
  box12112_17_gram118_run0_eq

private def box12112_17_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram118_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram118_left : Option (Grid 12) := box12112_17_gram118_leftRows.map Grid.ofRows
private theorem box12112_17_gram118_left_eq : splitChild? row12112Orientation.signs box12112_17_gram118_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram118_left := by decide +kernel

private def box12112_17_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram118_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram118_right : Option (Grid 12) := box12112_17_gram118_rightRows.map Grid.ofRows
private theorem box12112_17_gram118_right_eq : splitChild? row12112Orientation.signs box12112_17_gram118_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram118_right := by decide +kernel

private def box12112_17_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram118_left.bind (run row12112Orientation.signs 5 0x82969286867392638632))).map Grid.toRows)
private def box12112_17_gram119_run0 : Option (Grid 12) := box12112_17_gram119_run0Rows.map Grid.ofRows
private theorem box12112_17_gram119_run0_eq : (box12112_17_gram118_left.bind (run row12112Orientation.signs 5 0x82969286867392638632)) = box12112_17_gram119_run0 := by decide +kernel

private theorem box12112_17_gram119_run : box12112_17_gram118_left.bind (run row12112Orientation.signs 5 0x82969286867392638632) = box12112_17_gram119_run0 :=
  box12112_17_gram119_run0_eq

def box12112_17_gram119 : Tree 12 := .close 5 0x82969286867392638632
private theorem box12112_17_gram119_checked : box12112_17_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram119_run (by decide +kernel)

private def box12112_17_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram118_right.bind (run row12112Orientation.signs 5 0x92639362865265326132))).map Grid.toRows)
private def box12112_17_gram120_run0 : Option (Grid 12) := box12112_17_gram120_run0Rows.map Grid.ofRows
private theorem box12112_17_gram120_run0_eq : (box12112_17_gram118_right.bind (run row12112Orientation.signs 5 0x92639362865265326132)) = box12112_17_gram120_run0 := by decide +kernel

private theorem box12112_17_gram120_run : box12112_17_gram118_right.bind (run row12112Orientation.signs 5 0x92639362865265326132) = box12112_17_gram120_run0 :=
  box12112_17_gram120_run0_eq

private def box12112_17_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram120_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram120_left : Option (Grid 12) := box12112_17_gram120_leftRows.map Grid.ofRows
private theorem box12112_17_gram120_left_eq : splitChild? row12112Orientation.signs box12112_17_gram120_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram120_left := by decide +kernel

private def box12112_17_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram120_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram120_right : Option (Grid 12) := box12112_17_gram120_rightRows.map Grid.ofRows
private theorem box12112_17_gram120_right_eq : splitChild? row12112Orientation.signs box12112_17_gram120_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram120_right := by decide +kernel

private def box12112_17_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram120_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_17_gram121_run0 : Option (Grid 12) := box12112_17_gram121_run0Rows.map Grid.ofRows
private theorem box12112_17_gram121_run0_eq : (box12112_17_gram120_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_17_gram121_run0 := by decide +kernel

private theorem box12112_17_gram121_run : box12112_17_gram120_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_17_gram121_run0 :=
  box12112_17_gram121_run0_eq

def box12112_17_gram121 : Tree 12 := .close 2 0x82968632
private theorem box12112_17_gram121_checked : box12112_17_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram121_run (by decide +kernel)

private def box12112_17_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram120_right.bind (run row12112Orientation.signs 32 0x8641849061978196978386929172936271328491728140819071403143986198819692867683918390738692936290627032849192868193918386929362928686528132))).map Grid.toRows)
private def box12112_17_gram122_run0 : Option (Grid 12) := box12112_17_gram122_run0Rows.map Grid.ofRows
private theorem box12112_17_gram122_run0_eq : (box12112_17_gram120_right.bind (run row12112Orientation.signs 32 0x8641849061978196978386929172936271328491728140819071403143986198819692867683918390738692936290627032849192868193918386929362928686528132)) = box12112_17_gram122_run0 := by decide +kernel

private def box12112_17_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram122_run0.bind (run row12112Orientation.signs 2 0x86418490))).map Grid.toRows)
private def box12112_17_gram122_run32 : Option (Grid 12) := box12112_17_gram122_run32Rows.map Grid.ofRows
private theorem box12112_17_gram122_run32_eq : (box12112_17_gram122_run0.bind (run row12112Orientation.signs 2 0x86418490)) = box12112_17_gram122_run32 := by decide +kernel

private theorem box12112_17_gram122_run : box12112_17_gram120_right.bind (run row12112Orientation.signs 34 0x8641849061978196978386929172936271328491728140819071403143986198819692867683918390738692936290627032849192868193918386929362928686528132) = box12112_17_gram122_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641849061978196978386929172936271328491728140819071403143986198819692867683918390738692936290627032849192868193918386929362928686528132 box12112_17_gram122_run0_eq (box12112_17_gram122_run32_eq)

def box12112_17_gram122 : Tree 12 := .close 34 0x8641849061978196978386929172936271328491728140819071403143986198819692867683918390738692936290627032849192868193918386929362928686528132
private theorem box12112_17_gram122_checked : box12112_17_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram122_run (by decide +kernel)

def box12112_17_gram120 : Tree 12 := .split 5 0x92639362865265326132 2 8 (-149506922515528) box12112_17_gram121 box12112_17_gram122
private theorem box12112_17_gram120_checked : box12112_17_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram120_run box12112_17_gram120_left_eq box12112_17_gram120_right_eq box12112_17_gram121_checked box12112_17_gram122_checked

def box12112_17_gram118 : Tree 12 := .split 14 0x92717285918393627532927175217283516286328132613251322130 3 6 (-43274273855057) box12112_17_gram119 box12112_17_gram120
private theorem box12112_17_gram118_checked : box12112_17_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram118_run box12112_17_gram118_left_eq box12112_17_gram118_right_eq box12112_17_gram119_checked box12112_17_gram120_checked

def box12112_17_gram104 : Tree 12 := .split 0 0x0 2 3 (36519799600684) box12112_17_gram105 box12112_17_gram118
private theorem box12112_17_gram104_checked : box12112_17_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram104_run box12112_17_gram104_left_eq box12112_17_gram104_right_eq box12112_17_gram105_checked box12112_17_gram118_checked

private def box12112_17_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram103_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_17_gram123_run0 : Option (Grid 12) := box12112_17_gram123_run0Rows.map Grid.ofRows
private theorem box12112_17_gram123_run0_eq : (box12112_17_gram103_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_17_gram123_run0 := by decide +kernel

private theorem box12112_17_gram123_run : box12112_17_gram103_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_17_gram123_run0 :=
  box12112_17_gram123_run0_eq

private def box12112_17_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram123_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram123_left : Option (Grid 12) := box12112_17_gram123_leftRows.map Grid.ofRows
private theorem box12112_17_gram123_left_eq : splitChild? row12112Orientation.signs box12112_17_gram123_run0 0 0 2 3 (36519799600684) false = box12112_17_gram123_left := by decide +kernel

private def box12112_17_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram123_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram123_right : Option (Grid 12) := box12112_17_gram123_rightRows.map Grid.ofRows
private theorem box12112_17_gram123_right_eq : splitChild? row12112Orientation.signs box12112_17_gram123_run0 0 0 2 3 (36519799600684) true = box12112_17_gram123_right := by decide +kernel

private def box12112_17_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram123_left.bind (run row12112Orientation.signs 12 0x4210b276b165768372838163516351628632613250322130))).map Grid.toRows)
private def box12112_17_gram124_run0 : Option (Grid 12) := box12112_17_gram124_run0Rows.map Grid.ofRows
private theorem box12112_17_gram124_run0_eq : (box12112_17_gram123_left.bind (run row12112Orientation.signs 12 0x4210b276b165768372838163516351628632613250322130)) = box12112_17_gram124_run0 := by decide +kernel

private theorem box12112_17_gram124_run : box12112_17_gram123_left.bind (run row12112Orientation.signs 12 0x4210b276b165768372838163516351628632613250322130) = box12112_17_gram124_run0 :=
  box12112_17_gram124_run0_eq

private def box12112_17_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram124_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram124_left : Option (Grid 12) := box12112_17_gram124_leftRows.map Grid.ofRows
private theorem box12112_17_gram124_left_eq : splitChild? row12112Orientation.signs box12112_17_gram124_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram124_left := by decide +kernel

private def box12112_17_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram124_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram124_right : Option (Grid 12) := box12112_17_gram124_rightRows.map Grid.ofRows
private theorem box12112_17_gram124_right_eq : splitChild? row12112Orientation.signs box12112_17_gram124_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram124_right := by decide +kernel

private def box12112_17_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram124_left.bind (run row12112Orientation.signs 13 0xb26376b3b873b37293629286b263b372b263b3727683b263b372))).map Grid.toRows)
private def box12112_17_gram125_run0 : Option (Grid 12) := box12112_17_gram125_run0Rows.map Grid.ofRows
private theorem box12112_17_gram125_run0_eq : (box12112_17_gram124_left.bind (run row12112Orientation.signs 13 0xb26376b3b873b37293629286b263b372b263b3727683b263b372)) = box12112_17_gram125_run0 := by decide +kernel

private theorem box12112_17_gram125_run : box12112_17_gram124_left.bind (run row12112Orientation.signs 13 0xb26376b3b873b37293629286b263b372b263b3727683b263b372) = box12112_17_gram125_run0 :=
  box12112_17_gram125_run0_eq

private def box12112_17_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram125_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram125_left : Option (Grid 12) := box12112_17_gram125_leftRows.map Grid.ofRows
private theorem box12112_17_gram125_left_eq : splitChild? row12112Orientation.signs box12112_17_gram125_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram125_left := by decide +kernel

private def box12112_17_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram125_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram125_right : Option (Grid 12) := box12112_17_gram125_rightRows.map Grid.ofRows
private theorem box12112_17_gram125_right_eq : splitChild? row12112Orientation.signs box12112_17_gram125_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram125_right := by decide +kernel

private def box12112_17_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram125_left.bind (run row12112Orientation.signs 12 0x976276323287729692869285728395636582538286326532))).map Grid.toRows)
private def box12112_17_gram126_run0 : Option (Grid 12) := box12112_17_gram126_run0Rows.map Grid.ofRows
private theorem box12112_17_gram126_run0_eq : (box12112_17_gram125_left.bind (run row12112Orientation.signs 12 0x976276323287729692869285728395636582538286326532)) = box12112_17_gram126_run0 := by decide +kernel

private theorem box12112_17_gram126_run : box12112_17_gram125_left.bind (run row12112Orientation.signs 12 0x976276323287729692869285728395636582538286326532) = box12112_17_gram126_run0 :=
  box12112_17_gram126_run0_eq

def box12112_17_gram126 : Tree 12 := .close 12 0x976276323287729692869285728395636582538286326532
private theorem box12112_17_gram126_checked : box12112_17_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram126_run (by decide +kernel)

private def box12112_17_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram125_right.bind (run row12112Orientation.signs 11 0x9286927686b376b3b873b387768392837283b8328632))).map Grid.toRows)
private def box12112_17_gram127_run0 : Option (Grid 12) := box12112_17_gram127_run0Rows.map Grid.ofRows
private theorem box12112_17_gram127_run0_eq : (box12112_17_gram125_right.bind (run row12112Orientation.signs 11 0x9286927686b376b3b873b387768392837283b8328632)) = box12112_17_gram127_run0 := by decide +kernel

private theorem box12112_17_gram127_run : box12112_17_gram125_right.bind (run row12112Orientation.signs 11 0x9286927686b376b3b873b387768392837283b8328632) = box12112_17_gram127_run0 :=
  box12112_17_gram127_run0_eq

def box12112_17_gram127 : Tree 12 := .close 11 0x9286927686b376b3b873b387768392837283b8328632
private theorem box12112_17_gram127_checked : box12112_17_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram127_run (by decide +kernel)

def box12112_17_gram125 : Tree 12 := .split 13 0xb26376b3b873b37293629286b263b372b263b3727683b263b372 2 8 (-126464569001376) box12112_17_gram126 box12112_17_gram127
private theorem box12112_17_gram125_checked : box12112_17_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram125_run box12112_17_gram125_left_eq box12112_17_gram125_right_eq box12112_17_gram126_checked box12112_17_gram127_checked

private def box12112_17_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram124_right.bind (run row12112Orientation.signs 32 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263b37276b3b2637263b372a28576b3b2637263b372a8b576b3b873b2639263b3729362b832b53253869283b263b3729362653253869286b263b372863265326132))).map Grid.toRows)
private def box12112_17_gram128_run0 : Option (Grid 12) := box12112_17_gram128_run0Rows.map Grid.ofRows
private theorem box12112_17_gram128_run0_eq : (box12112_17_gram124_right.bind (run row12112Orientation.signs 32 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263b37276b3b2637263b372a28576b3b2637263b372a8b576b3b873b2639263b3729362b832b53253869283b263b3729362653253869286b263b372863265326132)) = box12112_17_gram128_run0 := by decide +kernel

private def box12112_17_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram128_run0.bind (run row12112Orientation.signs 32 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263))).map Grid.toRows)
private def box12112_17_gram128_run32 : Option (Grid 12) := box12112_17_gram128_run32Rows.map Grid.ofRows
private theorem box12112_17_gram128_run32_eq : (box12112_17_gram128_run0.bind (run row12112Orientation.signs 32 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263)) = box12112_17_gram128_run32 := by decide +kernel

private def box12112_17_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram128_run32.bind (run row12112Orientation.signs 2 0x5386a8b5))).map Grid.toRows)
private def box12112_17_gram128_run64 : Option (Grid 12) := box12112_17_gram128_run64Rows.map Grid.ofRows
private theorem box12112_17_gram128_run64_eq : (box12112_17_gram128_run32.bind (run row12112Orientation.signs 2 0x5386a8b5)) = box12112_17_gram128_run64 := by decide +kernel

private theorem box12112_17_gram128_run : box12112_17_gram124_right.bind (run row12112Orientation.signs 66 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263b37276b3b2637263b372a28576b3b2637263b372a8b576b3b873b2639263b3729362b832b53253869283b263b3729362653253869286b263b372863265326132) = box12112_17_gram128_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263b37276b3b2637263b372a28576b3b2637263b372a8b576b3b873b2639263b3729362b832b53253869283b263b3729362653253869286b263b372863265326132 box12112_17_gram128_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263 box12112_17_gram128_run32_eq (box12112_17_gram128_run64_eq))

private def box12112_17_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram128_run64 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram128_left : Option (Grid 12) := box12112_17_gram128_leftRows.map Grid.ofRows
private theorem box12112_17_gram128_left_eq : splitChild? row12112Orientation.signs box12112_17_gram128_run64 0 0 2 8 (-126464569001376) false = box12112_17_gram128_left := by decide +kernel

private def box12112_17_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram128_run64 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram128_right : Option (Grid 12) := box12112_17_gram128_rightRows.map Grid.ofRows
private theorem box12112_17_gram128_right_eq : splitChild? row12112Orientation.signs box12112_17_gram128_run64 0 0 2 8 (-126464569001376) true = box12112_17_gram128_right := by decide +kernel

private def box12112_17_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram128_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b372b832b532b432b1324251431054baa2b8a8b5b873b263b372b832b532b432425140314310b263b3725132438140515496a2857283956351639582538281325132))).map Grid.toRows)
private def box12112_17_gram129_run0 : Option (Grid 12) := box12112_17_gram129_run0Rows.map Grid.ofRows
private theorem box12112_17_gram129_run0_eq : (box12112_17_gram128_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b372b832b532b432b1324251431054baa2b8a8b5b873b263b372b832b532b432425140314310b263b3725132438140515496a2857283956351639582538281325132)) = box12112_17_gram129_run0 := by decide +kernel

private def box12112_17_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram129_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a4b873a182b372))).map Grid.toRows)
private def box12112_17_gram129_run32 : Option (Grid 12) := box12112_17_gram129_run32Rows.map Grid.ofRows
private theorem box12112_17_gram129_run32_eq : (box12112_17_gram129_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a4b873a182b372)) = box12112_17_gram129_run32 := by decide +kernel

private theorem box12112_17_gram129_run : box12112_17_gram128_left.bind (run row12112Orientation.signs 39 0x51baa1b8a8b5b1a4b873a182b372b832b532b432b1324251431054baa2b8a8b5b873b263b372b832b532b432425140314310b263b3725132438140515496a2857283956351639582538281325132) = box12112_17_gram129_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa1b8a8b5b1a4b873a182b372b832b532b432b1324251431054baa2b8a8b5b873b263b372b832b532b432425140314310b263b3725132438140515496a2857283956351639582538281325132 box12112_17_gram129_run0_eq (box12112_17_gram129_run32_eq)

def box12112_17_gram129 : Tree 12 := .close 39 0x51baa1b8a8b5b1a4b873a182b372b832b532b432b1324251431054baa2b8a8b5b873b263b372b832b532b432425140314310b263b3725132438140515496a2857283956351639582538281325132
private theorem box12112_17_gram129_checked : box12112_17_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram129_run (by decide +kernel)

private def box12112_17_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram128_right.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b87351635382a182b372b832b532b13281325132))).map Grid.toRows)
private def box12112_17_gram130_run0 : Option (Grid 12) := box12112_17_gram130_run0Rows.map Grid.ofRows
private theorem box12112_17_gram130_run0_eq : (box12112_17_gram128_right.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b87351635382a182b372b832b532b13281325132)) = box12112_17_gram130_run0 := by decide +kernel

private theorem box12112_17_gram130_run : box12112_17_gram128_right.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b87351635382a182b372b832b532b13281325132) = box12112_17_gram130_run0 :=
  box12112_17_gram130_run0_eq

def box12112_17_gram130 : Tree 12 := .close 13 0x51baa1b8b1a5b87351635382a182b372b832b532b13281325132
private theorem box12112_17_gram130_checked : box12112_17_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram130_run (by decide +kernel)

def box12112_17_gram128 : Tree 12 := .split 66 0x5386a8b5b8738673b2637263b372b832b5326532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b38673b2637263b37276b3b2637263b37276b3b2637263b372a28576b3b2637263b372a8b576b3b873b2639263b3729362b832b53253869283b263b3729362653253869286b263b372863265326132 2 8 (-126464569001376) box12112_17_gram129 box12112_17_gram130
private theorem box12112_17_gram128_checked : box12112_17_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram128_run box12112_17_gram128_left_eq box12112_17_gram128_right_eq box12112_17_gram129_checked box12112_17_gram130_checked

def box12112_17_gram124 : Tree 12 := .split 12 0x4210b276b165768372838163516351628632613250322130 3 6 (-43274273855057) box12112_17_gram125 box12112_17_gram128
private theorem box12112_17_gram124_checked : box12112_17_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram124_run box12112_17_gram124_left_eq box12112_17_gram124_right_eq box12112_17_gram125_checked box12112_17_gram128_checked

private def box12112_17_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130))).map Grid.toRows)
private def box12112_17_gram131_run0 : Option (Grid 12) := box12112_17_gram131_run0Rows.map Grid.ofRows
private theorem box12112_17_gram131_run0_eq : (box12112_17_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130)) = box12112_17_gram131_run0 := by decide +kernel

private theorem box12112_17_gram131_run : box12112_17_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130) = box12112_17_gram131_run0 :=
  box12112_17_gram131_run0_eq

private def box12112_17_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram131_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram131_left : Option (Grid 12) := box12112_17_gram131_leftRows.map Grid.ofRows
private theorem box12112_17_gram131_left_eq : splitChild? row12112Orientation.signs box12112_17_gram131_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram131_left := by decide +kernel

private def box12112_17_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram131_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram131_right : Option (Grid 12) := box12112_17_gram131_rightRows.map Grid.ofRows
private theorem box12112_17_gram131_right_eq : splitChild? row12112Orientation.signs box12112_17_gram131_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram131_right := by decide +kernel

private def box12112_17_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram131_left.bind (run row12112Orientation.signs 23 0x98628652659882969286928595638652653265985398956365326598539895639582956292869263936286326532))).map Grid.toRows)
private def box12112_17_gram132_run0 : Option (Grid 12) := box12112_17_gram132_run0Rows.map Grid.ofRows
private theorem box12112_17_gram132_run0_eq : (box12112_17_gram131_left.bind (run row12112Orientation.signs 23 0x98628652659882969286928595638652653265985398956365326598539895639582956292869263936286326532)) = box12112_17_gram132_run0 := by decide +kernel

private theorem box12112_17_gram132_run : box12112_17_gram131_left.bind (run row12112Orientation.signs 23 0x98628652659882969286928595638652653265985398956365326598539895639582956292869263936286326532) = box12112_17_gram132_run0 :=
  box12112_17_gram132_run0_eq

def box12112_17_gram132 : Tree 12 := .close 23 0x98628652659882969286928595638652653265985398956365326598539895639582956292869263936286326532
private theorem box12112_17_gram132_checked : box12112_17_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram131_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram132_run (by decide +kernel)

private def box12112_17_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram131_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b376b165768386327632))).map Grid.toRows)
private def box12112_17_gram133_run0 : Option (Grid 12) := box12112_17_gram133_run0Rows.map Grid.ofRows
private theorem box12112_17_gram133_run0_eq : (box12112_17_gram131_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b376b165768386327632)) = box12112_17_gram133_run0 := by decide +kernel

private theorem box12112_17_gram133_run : box12112_17_gram131_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b376b165768386327632) = box12112_17_gram133_run0 :=
  box12112_17_gram133_run0_eq

private def box12112_17_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram133_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram133_left : Option (Grid 12) := box12112_17_gram133_leftRows.map Grid.ofRows
private theorem box12112_17_gram133_left_eq : splitChild? row12112Orientation.signs box12112_17_gram133_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram133_left := by decide +kernel

private def box12112_17_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram133_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram133_right : Option (Grid 12) := box12112_17_gram133_rightRows.map Grid.ofRows
private theorem box12112_17_gram133_right_eq : splitChild? row12112Orientation.signs box12112_17_gram133_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram133_right := by decide +kernel

private def box12112_17_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram133_left.bind (run row12112Orientation.signs 21 0xb73272b1b231b321321021b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632))).map Grid.toRows)
private def box12112_17_gram134_run0 : Option (Grid 12) := box12112_17_gram134_run0Rows.map Grid.ofRows
private theorem box12112_17_gram134_run0_eq : (box12112_17_gram133_left.bind (run row12112Orientation.signs 21 0xb73272b1b231b321321021b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632)) = box12112_17_gram134_run0 := by decide +kernel

private theorem box12112_17_gram134_run : box12112_17_gram133_left.bind (run row12112Orientation.signs 21 0xb73272b1b231b321321021b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632) = box12112_17_gram134_run0 :=
  box12112_17_gram134_run0_eq

def box12112_17_gram134 : Tree 12 := .close 21 0xb73272b1b231b321321021b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632
private theorem box12112_17_gram134_checked : box12112_17_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram134_run (by decide +kernel)

private def box12112_17_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram133_right.bind (run row12112Orientation.signs 16 0x321021b7b1a5a194b563b2639182b37265327132513292867283538286328132))).map Grid.toRows)
private def box12112_17_gram135_run0 : Option (Grid 12) := box12112_17_gram135_run0Rows.map Grid.ofRows
private theorem box12112_17_gram135_run0_eq : (box12112_17_gram133_right.bind (run row12112Orientation.signs 16 0x321021b7b1a5a194b563b2639182b37265327132513292867283538286328132)) = box12112_17_gram135_run0 := by decide +kernel

private theorem box12112_17_gram135_run : box12112_17_gram133_right.bind (run row12112Orientation.signs 16 0x321021b7b1a5a194b563b2639182b37265327132513292867283538286328132) = box12112_17_gram135_run0 :=
  box12112_17_gram135_run0_eq

def box12112_17_gram135 : Tree 12 := .close 16 0x321021b7b1a5a194b563b2639182b37265327132513292867283538286328132
private theorem box12112_17_gram135_checked : box12112_17_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram135_run (by decide +kernel)

def box12112_17_gram133 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b376b165768386327632 2 8 (-126464569001376) box12112_17_gram134 box12112_17_gram135
private theorem box12112_17_gram133_checked : box12112_17_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram133_run box12112_17_gram133_left_eq box12112_17_gram133_right_eq box12112_17_gram134_checked box12112_17_gram135_checked

def box12112_17_gram131 : Tree 12 := .split 8 0x92718152713251327283516261322130 3 6 (-43274273855057) box12112_17_gram132 box12112_17_gram133
private theorem box12112_17_gram131_checked : box12112_17_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram131_run box12112_17_gram131_left_eq box12112_17_gram131_right_eq box12112_17_gram132_checked box12112_17_gram133_checked

def box12112_17_gram123 : Tree 12 := .split 1 0x8652 2 3 (36519799600684) box12112_17_gram124 box12112_17_gram131
private theorem box12112_17_gram123_checked : box12112_17_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram123_run box12112_17_gram123_left_eq box12112_17_gram123_right_eq box12112_17_gram124_checked box12112_17_gram131_checked

def box12112_17_gram103 : Tree 12 := .split 3 0x726365326130 2 8 (-137985745758452) box12112_17_gram104 box12112_17_gram123
private theorem box12112_17_gram103_checked : box12112_17_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram103_run box12112_17_gram103_left_eq box12112_17_gram103_right_eq box12112_17_gram104_checked box12112_17_gram123_checked

def box12112_17_gram89 : Tree 12 := .split 1 0x6032 3 6 (-55197468148198) box12112_17_gram90 box12112_17_gram103
private theorem box12112_17_gram89_checked : box12112_17_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram89_run box12112_17_gram89_left_eq box12112_17_gram89_right_eq box12112_17_gram90_checked box12112_17_gram103_checked

private def box12112_17_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram88_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_17_gram136_run0 : Option (Grid 12) := box12112_17_gram136_run0Rows.map Grid.ofRows
private theorem box12112_17_gram136_run0_eq : (box12112_17_gram88_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_17_gram136_run0 := by decide +kernel

private theorem box12112_17_gram136_run : box12112_17_gram88_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_17_gram136_run0 :=
  box12112_17_gram136_run0_eq

private def box12112_17_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram136_run0 0 0 3 6 (-55197468148198) false).map Grid.toRows)
private def box12112_17_gram136_left : Option (Grid 12) := box12112_17_gram136_leftRows.map Grid.ofRows
private theorem box12112_17_gram136_left_eq : splitChild? row12112Orientation.signs box12112_17_gram136_run0 0 0 3 6 (-55197468148198) false = box12112_17_gram136_left := by decide +kernel

private def box12112_17_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram136_run0 0 0 3 6 (-55197468148198) true).map Grid.toRows)
private def box12112_17_gram136_right : Option (Grid 12) := box12112_17_gram136_rightRows.map Grid.ofRows
private theorem box12112_17_gram136_right_eq : splitChild? row12112Orientation.signs box12112_17_gram136_run0 0 0 3 6 (-55197468148198) true = box12112_17_gram136_right := by decide +kernel

private def box12112_17_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram136_left.bind (run row12112Orientation.signs 25 0x9865869265929582956286529271659882967296928676837283956286329271829692867283863282968673726386326532))).map Grid.toRows)
private def box12112_17_gram137_run0 : Option (Grid 12) := box12112_17_gram137_run0Rows.map Grid.ofRows
private theorem box12112_17_gram137_run0_eq : (box12112_17_gram136_left.bind (run row12112Orientation.signs 25 0x9865869265929582956286529271659882967296928676837283956286329271829692867283863282968673726386326532)) = box12112_17_gram137_run0 := by decide +kernel

private theorem box12112_17_gram137_run : box12112_17_gram136_left.bind (run row12112Orientation.signs 25 0x9865869265929582956286529271659882967296928676837283956286329271829692867283863282968673726386326532) = box12112_17_gram137_run0 :=
  box12112_17_gram137_run0_eq

def box12112_17_gram137 : Tree 12 := .close 25 0x9865869265929582956286529271659882967296928676837283956286329271829692867283863282968673726386326532
private theorem box12112_17_gram137_checked : box12112_17_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram137_run (by decide +kernel)

private def box12112_17_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram136_right.bind (run row12112Orientation.signs 5 0x51208673506365326130))).map Grid.toRows)
private def box12112_17_gram138_run0 : Option (Grid 12) := box12112_17_gram138_run0Rows.map Grid.ofRows
private theorem box12112_17_gram138_run0_eq : (box12112_17_gram136_right.bind (run row12112Orientation.signs 5 0x51208673506365326130)) = box12112_17_gram138_run0 := by decide +kernel

private theorem box12112_17_gram138_run : box12112_17_gram136_right.bind (run row12112Orientation.signs 5 0x51208673506365326130) = box12112_17_gram138_run0 :=
  box12112_17_gram138_run0_eq

private def box12112_17_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram138_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram138_left : Option (Grid 12) := box12112_17_gram138_leftRows.map Grid.ofRows
private theorem box12112_17_gram138_left_eq : splitChild? row12112Orientation.signs box12112_17_gram138_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram138_left := by decide +kernel

private def box12112_17_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram138_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram138_right : Option (Grid 12) := box12112_17_gram138_rightRows.map Grid.ofRows
private theorem box12112_17_gram138_right_eq : splitChild? row12112Orientation.signs box12112_17_gram138_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram138_right := by decide +kernel

private def box12112_17_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram138_left.bind (run row12112Orientation.signs 8 0x86928632927182967296928676838632))).map Grid.toRows)
private def box12112_17_gram139_run0 : Option (Grid 12) := box12112_17_gram139_run0Rows.map Grid.ofRows
private theorem box12112_17_gram139_run0_eq : (box12112_17_gram138_left.bind (run row12112Orientation.signs 8 0x86928632927182967296928676838632)) = box12112_17_gram139_run0 := by decide +kernel

private theorem box12112_17_gram139_run : box12112_17_gram138_left.bind (run row12112Orientation.signs 8 0x86928632927182967296928676838632) = box12112_17_gram139_run0 :=
  box12112_17_gram139_run0_eq

def box12112_17_gram139 : Tree 12 := .close 8 0x86928632927182967296928676838632
private theorem box12112_17_gram139_checked : box12112_17_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram139_run (by decide +kernel)

private theorem box12112_17_gram140_run : box12112_17_gram138_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram138_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram138_right

private def box12112_17_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram138_right 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram140_left : Option (Grid 12) := box12112_17_gram140_leftRows.map Grid.ofRows
private theorem box12112_17_gram140_left_eq : splitChild? row12112Orientation.signs box12112_17_gram138_right 0 0 2 3 (64011442426672) false = box12112_17_gram140_left := by decide +kernel

private def box12112_17_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram138_right 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram140_right : Option (Grid 12) := box12112_17_gram140_rightRows.map Grid.ofRows
private theorem box12112_17_gram140_right_eq : splitChild? row12112Orientation.signs box12112_17_gram138_right 0 0 2 3 (64011442426672) true = box12112_17_gram140_right := by decide +kernel

private def box12112_17_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram140_left.bind (run row12112Orientation.signs 3 0x815251322130))).map Grid.toRows)
private def box12112_17_gram141_run0 : Option (Grid 12) := box12112_17_gram141_run0Rows.map Grid.ofRows
private theorem box12112_17_gram141_run0_eq : (box12112_17_gram140_left.bind (run row12112Orientation.signs 3 0x815251322130)) = box12112_17_gram141_run0 := by decide +kernel

private theorem box12112_17_gram141_run : box12112_17_gram140_left.bind (run row12112Orientation.signs 3 0x815251322130) = box12112_17_gram141_run0 :=
  box12112_17_gram141_run0_eq

private def box12112_17_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram141_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram141_left : Option (Grid 12) := box12112_17_gram141_leftRows.map Grid.ofRows
private theorem box12112_17_gram141_left_eq : splitChild? row12112Orientation.signs box12112_17_gram141_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram141_left := by decide +kernel

private def box12112_17_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram141_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram141_right : Option (Grid 12) := box12112_17_gram141_rightRows.map Grid.ofRows
private theorem box12112_17_gram141_right_eq : splitChild? row12112Orientation.signs box12112_17_gram141_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram141_right := by decide +kernel

private def box12112_17_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram141_left.bind (run row12112Orientation.signs 8 0x82969285956395629263936286326532))).map Grid.toRows)
private def box12112_17_gram142_run0 : Option (Grid 12) := box12112_17_gram142_run0Rows.map Grid.ofRows
private theorem box12112_17_gram142_run0_eq : (box12112_17_gram141_left.bind (run row12112Orientation.signs 8 0x82969285956395629263936286326532)) = box12112_17_gram142_run0 := by decide +kernel

private theorem box12112_17_gram142_run : box12112_17_gram141_left.bind (run row12112Orientation.signs 8 0x82969285956395629263936286326532) = box12112_17_gram142_run0 :=
  box12112_17_gram142_run0_eq

def box12112_17_gram142 : Tree 12 := .close 8 0x82969285956395629263936286326532
private theorem box12112_17_gram142_checked : box12112_17_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram142_run (by decide +kernel)

private def box12112_17_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram141_right.bind (run row12112Orientation.signs 4 0x8673936261326032))).map Grid.toRows)
private def box12112_17_gram143_run0 : Option (Grid 12) := box12112_17_gram143_run0Rows.map Grid.ofRows
private theorem box12112_17_gram143_run0_eq : (box12112_17_gram141_right.bind (run row12112Orientation.signs 4 0x8673936261326032)) = box12112_17_gram143_run0 := by decide +kernel

private theorem box12112_17_gram143_run : box12112_17_gram141_right.bind (run row12112Orientation.signs 4 0x8673936261326032) = box12112_17_gram143_run0 :=
  box12112_17_gram143_run0_eq

private def box12112_17_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram143_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram143_left : Option (Grid 12) := box12112_17_gram143_leftRows.map Grid.ofRows
private theorem box12112_17_gram143_left_eq : splitChild? row12112Orientation.signs box12112_17_gram143_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram143_left := by decide +kernel

private def box12112_17_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram143_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram143_right : Option (Grid 12) := box12112_17_gram143_rightRows.map Grid.ofRows
private theorem box12112_17_gram143_right_eq : splitChild? row12112Orientation.signs box12112_17_gram143_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram143_right := by decide +kernel

private def box12112_17_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram143_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132))).map Grid.toRows)
private def box12112_17_gram144_run0 : Option (Grid 12) := box12112_17_gram144_run0Rows.map Grid.ofRows
private theorem box12112_17_gram144_run0_eq : (box12112_17_gram143_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132)) = box12112_17_gram144_run0 := by decide +kernel

private theorem box12112_17_gram144_run : box12112_17_gram143_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132) = box12112_17_gram144_run0 :=
  box12112_17_gram144_run0_eq

def box12112_17_gram144 : Tree 12 := .close 7 0x8296928692717283918386328132
private theorem box12112_17_gram144_checked : box12112_17_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram144_run (by decide +kernel)

private def box12112_17_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram143_right.bind (run row12112Orientation.signs 29 0x84218490429681969086619464838063869284914391927190718196928691838692936290527132703292716198928672839183718386328132))).map Grid.toRows)
private def box12112_17_gram145_run0 : Option (Grid 12) := box12112_17_gram145_run0Rows.map Grid.ofRows
private theorem box12112_17_gram145_run0_eq : (box12112_17_gram143_right.bind (run row12112Orientation.signs 29 0x84218490429681969086619464838063869284914391927190718196928691838692936290527132703292716198928672839183718386328132)) = box12112_17_gram145_run0 := by decide +kernel

private theorem box12112_17_gram145_run : box12112_17_gram143_right.bind (run row12112Orientation.signs 29 0x84218490429681969086619464838063869284914391927190718196928691838692936290527132703292716198928672839183718386328132) = box12112_17_gram145_run0 :=
  box12112_17_gram145_run0_eq

def box12112_17_gram145 : Tree 12 := .close 29 0x84218490429681969086619464838063869284914391927190718196928691838692936290527132703292716198928672839183718386328132
private theorem box12112_17_gram145_checked : box12112_17_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram145_run (by decide +kernel)

def box12112_17_gram143 : Tree 12 := .split 4 0x8673936261326032 2 8 (-126464569001376) box12112_17_gram144 box12112_17_gram145
private theorem box12112_17_gram143_checked : box12112_17_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram143_run box12112_17_gram143_left_eq box12112_17_gram143_right_eq box12112_17_gram144_checked box12112_17_gram145_checked

def box12112_17_gram141 : Tree 12 := .split 3 0x815251322130 3 6 (-43274273855057) box12112_17_gram142 box12112_17_gram143
private theorem box12112_17_gram141_checked : box12112_17_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram141_run box12112_17_gram141_left_eq box12112_17_gram141_right_eq box12112_17_gram142_checked box12112_17_gram143_checked

private def box12112_17_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram140_right.bind (run row12112Orientation.signs 9 0x986286329271829692869172863292712130))).map Grid.toRows)
private def box12112_17_gram146_run0 : Option (Grid 12) := box12112_17_gram146_run0Rows.map Grid.ofRows
private theorem box12112_17_gram146_run0_eq : (box12112_17_gram140_right.bind (run row12112Orientation.signs 9 0x986286329271829692869172863292712130)) = box12112_17_gram146_run0 := by decide +kernel

private theorem box12112_17_gram146_run : box12112_17_gram140_right.bind (run row12112Orientation.signs 9 0x986286329271829692869172863292712130) = box12112_17_gram146_run0 :=
  box12112_17_gram146_run0_eq

def box12112_17_gram146 : Tree 12 := .close 9 0x986286329271829692869172863292712130
private theorem box12112_17_gram146_checked : box12112_17_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram146_run (by decide +kernel)

def box12112_17_gram140 : Tree 12 := .split 0 0x0 2 3 (64011442426672) box12112_17_gram141 box12112_17_gram146
private theorem box12112_17_gram140_checked : box12112_17_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram140_run box12112_17_gram140_left_eq box12112_17_gram140_right_eq box12112_17_gram141_checked box12112_17_gram146_checked

def box12112_17_gram138 : Tree 12 := .split 5 0x51208673506365326130 2 8 (-137985745758452) box12112_17_gram139 box12112_17_gram140
private theorem box12112_17_gram138_checked : box12112_17_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram138_run box12112_17_gram138_left_eq box12112_17_gram138_right_eq box12112_17_gram139_checked box12112_17_gram140_checked

def box12112_17_gram136 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-55197468148198) box12112_17_gram137 box12112_17_gram138
private theorem box12112_17_gram136_checked : box12112_17_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram136_run box12112_17_gram136_left_eq box12112_17_gram136_right_eq box12112_17_gram137_checked box12112_17_gram138_checked

def box12112_17_gram88 : Tree 12 := .split 0 0x0 2 3 (50265621013678) box12112_17_gram89 box12112_17_gram136
theorem box12112_17_gram88_checked : box12112_17_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram72_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram88_run box12112_17_gram88_left_eq box12112_17_gram88_right_eq box12112_17_gram89_checked box12112_17_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
