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
private theorem box12112_16_gram88_run : box12112_16_gram72_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram72_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram72_right

private def box12112_16_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram72_right 0 0 2 3 (49987141502239) false).map Grid.toRows)
private def box12112_16_gram88_left : Option (Grid 12) := box12112_16_gram88_leftRows.map Grid.ofRows
private theorem box12112_16_gram88_left_eq : splitChild? row12112Orientation.signs box12112_16_gram72_right 0 0 2 3 (49987141502239) false = box12112_16_gram88_left := by decide +kernel

private def box12112_16_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram72_right 0 0 2 3 (49987141502239) true).map Grid.toRows)
private def box12112_16_gram88_right : Option (Grid 12) := box12112_16_gram88_rightRows.map Grid.ofRows
private theorem box12112_16_gram88_right_eq : splitChild? row12112Orientation.signs box12112_16_gram72_right 0 0 2 3 (49987141502239) true = box12112_16_gram88_right := by decide +kernel

private def box12112_16_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram88_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_16_gram89_run0 : Option (Grid 12) := box12112_16_gram89_run0Rows.map Grid.ofRows
private theorem box12112_16_gram89_run0_eq : (box12112_16_gram88_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_16_gram89_run0 := by decide +kernel

private theorem box12112_16_gram89_run : box12112_16_gram88_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_16_gram89_run0 :=
  box12112_16_gram89_run0_eq

private def box12112_16_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram89_run0 0 0 3 6 (-55696100988785) false).map Grid.toRows)
private def box12112_16_gram89_left : Option (Grid 12) := box12112_16_gram89_leftRows.map Grid.ofRows
private theorem box12112_16_gram89_left_eq : splitChild? row12112Orientation.signs box12112_16_gram89_run0 0 0 3 6 (-55696100988785) false = box12112_16_gram89_left := by decide +kernel

private def box12112_16_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram89_run0 0 0 3 6 (-55696100988785) true).map Grid.toRows)
private def box12112_16_gram89_right : Option (Grid 12) := box12112_16_gram89_rightRows.map Grid.ofRows
private theorem box12112_16_gram89_right_eq : splitChild? row12112Orientation.signs box12112_16_gram89_run0 0 0 3 6 (-55696100988785) true = box12112_16_gram89_right := by decide +kernel

private def box12112_16_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram89_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_16_gram90_run0 : Option (Grid 12) := box12112_16_gram90_run0Rows.map Grid.ofRows
private theorem box12112_16_gram90_run0_eq : (box12112_16_gram89_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_16_gram90_run0 := by decide +kernel

private theorem box12112_16_gram90_run : box12112_16_gram89_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_16_gram90_run0 :=
  box12112_16_gram90_run0_eq

private def box12112_16_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram90_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram90_left : Option (Grid 12) := box12112_16_gram90_leftRows.map Grid.ofRows
private theorem box12112_16_gram90_left_eq : splitChild? row12112Orientation.signs box12112_16_gram90_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram90_left := by decide +kernel

private def box12112_16_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram90_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram90_right : Option (Grid 12) := box12112_16_gram90_rightRows.map Grid.ofRows
private theorem box12112_16_gram90_right_eq : splitChild? row12112Orientation.signs box12112_16_gram90_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram90_right := by decide +kernel

private def box12112_16_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram90_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_16_gram91_run0 : Option (Grid 12) := box12112_16_gram91_run0Rows.map Grid.ofRows
private theorem box12112_16_gram91_run0_eq : (box12112_16_gram90_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_16_gram91_run0 := by decide +kernel

private theorem box12112_16_gram91_run : box12112_16_gram90_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_16_gram91_run0 :=
  box12112_16_gram91_run0_eq

private def box12112_16_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram91_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram91_left : Option (Grid 12) := box12112_16_gram91_leftRows.map Grid.ofRows
private theorem box12112_16_gram91_left_eq : splitChild? row12112Orientation.signs box12112_16_gram91_run0 0 0 2 3 (36109087950165) false = box12112_16_gram91_left := by decide +kernel

private def box12112_16_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram91_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram91_right : Option (Grid 12) := box12112_16_gram91_rightRows.map Grid.ofRows
private theorem box12112_16_gram91_right_eq : splitChild? row12112Orientation.signs box12112_16_gram91_run0 0 0 2 3 (36109087950165) true = box12112_16_gram91_right := by decide +kernel

private def box12112_16_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram91_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_16_gram92_run0 : Option (Grid 12) := box12112_16_gram92_run0Rows.map Grid.ofRows
private theorem box12112_16_gram92_run0_eq : (box12112_16_gram91_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_16_gram92_run0 := by decide +kernel

private theorem box12112_16_gram92_run : box12112_16_gram91_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_16_gram92_run0 :=
  box12112_16_gram92_run0_eq

private def box12112_16_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram92_run0 0 0 3 6 (-67633564140432) false).map Grid.toRows)
private def box12112_16_gram92_left : Option (Grid 12) := box12112_16_gram92_leftRows.map Grid.ofRows
private theorem box12112_16_gram92_left_eq : splitChild? row12112Orientation.signs box12112_16_gram92_run0 0 0 3 6 (-67633564140432) false = box12112_16_gram92_left := by decide +kernel

private def box12112_16_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram92_run0 0 0 3 6 (-67633564140432) true).map Grid.toRows)
private def box12112_16_gram92_right : Option (Grid 12) := box12112_16_gram92_rightRows.map Grid.ofRows
private theorem box12112_16_gram92_right_eq : splitChild? row12112Orientation.signs box12112_16_gram92_run0 0 0 3 6 (-67633564140432) true = box12112_16_gram92_right := by decide +kernel

private def box12112_16_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram92_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532))).map Grid.toRows)
private def box12112_16_gram93_run0 : Option (Grid 12) := box12112_16_gram93_run0Rows.map Grid.ofRows
private theorem box12112_16_gram93_run0_eq : (box12112_16_gram92_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532)) = box12112_16_gram93_run0 := by decide +kernel

private theorem box12112_16_gram93_run : box12112_16_gram92_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532) = box12112_16_gram93_run0 :=
  box12112_16_gram93_run0_eq

def box12112_16_gram93 : Tree 12 := .close 7 0x9286869592859563936286326532
private theorem box12112_16_gram93_checked : box12112_16_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram93_run (by decide +kernel)

private def box12112_16_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram92_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_16_gram94_run0 : Option (Grid 12) := box12112_16_gram94_run0Rows.map Grid.ofRows
private theorem box12112_16_gram94_run0_eq : (box12112_16_gram92_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_16_gram94_run0 := by decide +kernel

private theorem box12112_16_gram94_run : box12112_16_gram92_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_16_gram94_run0 :=
  box12112_16_gram94_run0_eq

private def box12112_16_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram94_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram94_left : Option (Grid 12) := box12112_16_gram94_leftRows.map Grid.ofRows
private theorem box12112_16_gram94_left_eq : splitChild? row12112Orientation.signs box12112_16_gram94_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram94_left := by decide +kernel

private def box12112_16_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram94_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram94_right : Option (Grid 12) := box12112_16_gram94_rightRows.map Grid.ofRows
private theorem box12112_16_gram94_right_eq : splitChild? row12112Orientation.signs box12112_16_gram94_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram94_right := by decide +kernel

private def box12112_16_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram94_left.bind (run row12112Orientation.signs 11 0x63959563958292719276936595829286768372838632))).map Grid.toRows)
private def box12112_16_gram95_run0 : Option (Grid 12) := box12112_16_gram95_run0Rows.map Grid.ofRows
private theorem box12112_16_gram95_run0_eq : (box12112_16_gram94_left.bind (run row12112Orientation.signs 11 0x63959563958292719276936595829286768372838632)) = box12112_16_gram95_run0 := by decide +kernel

private theorem box12112_16_gram95_run : box12112_16_gram94_left.bind (run row12112Orientation.signs 11 0x63959563958292719276936595829286768372838632) = box12112_16_gram95_run0 :=
  box12112_16_gram95_run0_eq

def box12112_16_gram95 : Tree 12 := .close 11 0x63959563958292719276936595829286768372838632
private theorem box12112_16_gram95_checked : box12112_16_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram95_run (by decide +kernel)

private def box12112_16_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram94_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632))).map Grid.toRows)
private def box12112_16_gram96_run0 : Option (Grid 12) := box12112_16_gram96_run0Rows.map Grid.ofRows
private theorem box12112_16_gram96_run0_eq : (box12112_16_gram94_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632)) = box12112_16_gram96_run0 := by decide +kernel

private theorem box12112_16_gram96_run : box12112_16_gram94_right.bind (run row12112Orientation.signs 6 0x928692859563658253828632) = box12112_16_gram96_run0 :=
  box12112_16_gram96_run0_eq

def box12112_16_gram96 : Tree 12 := .close 6 0x928692859563658253828632
private theorem box12112_16_gram96_checked : box12112_16_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram96_run (by decide +kernel)

def box12112_16_gram94 : Tree 12 := .split 1 0x6532 2 8 (-149210258988271) box12112_16_gram95 box12112_16_gram96
private theorem box12112_16_gram94_checked : box12112_16_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram94_run box12112_16_gram94_left_eq box12112_16_gram94_right_eq box12112_16_gram95_checked box12112_16_gram96_checked

def box12112_16_gram92 : Tree 12 := .split 3 0x958292712130 3 6 (-67633564140432) box12112_16_gram93 box12112_16_gram94
private theorem box12112_16_gram92_checked : box12112_16_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram91_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram92_run box12112_16_gram92_left_eq box12112_16_gram92_right_eq box12112_16_gram93_checked box12112_16_gram94_checked

private def box12112_16_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram91_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_16_gram97_run0 : Option (Grid 12) := box12112_16_gram97_run0Rows.map Grid.ofRows
private theorem box12112_16_gram97_run0_eq : (box12112_16_gram91_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_16_gram97_run0 := by decide +kernel

private theorem box12112_16_gram97_run : box12112_16_gram91_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_16_gram97_run0 :=
  box12112_16_gram97_run0_eq

def box12112_16_gram97 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_16_gram97_checked : box12112_16_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram97_run (by decide +kernel)

def box12112_16_gram91 : Tree 12 := .split 1 0x7283 2 3 (36109087950165) box12112_16_gram92 box12112_16_gram97
private theorem box12112_16_gram91_checked : box12112_16_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram91_run box12112_16_gram91_left_eq box12112_16_gram91_right_eq box12112_16_gram92_checked box12112_16_gram97_checked

private def box12112_16_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram90_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_16_gram98_run0 : Option (Grid 12) := box12112_16_gram98_run0Rows.map Grid.ofRows
private theorem box12112_16_gram98_run0_eq : (box12112_16_gram90_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_16_gram98_run0 := by decide +kernel

private theorem box12112_16_gram98_run : box12112_16_gram90_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_16_gram98_run0 :=
  box12112_16_gram98_run0_eq

private def box12112_16_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram98_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram98_left : Option (Grid 12) := box12112_16_gram98_leftRows.map Grid.ofRows
private theorem box12112_16_gram98_left_eq : splitChild? row12112Orientation.signs box12112_16_gram98_run0 0 0 2 3 (36109087950165) false = box12112_16_gram98_left := by decide +kernel

private def box12112_16_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram98_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram98_right : Option (Grid 12) := box12112_16_gram98_rightRows.map Grid.ofRows
private theorem box12112_16_gram98_right_eq : splitChild? row12112Orientation.signs box12112_16_gram98_run0 0 0 2 3 (36109087950165) true = box12112_16_gram98_right := by decide +kernel

private def box12112_16_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram98_left.bind (run row12112Orientation.signs 4 0x9271728353822130))).map Grid.toRows)
private def box12112_16_gram99_run0 : Option (Grid 12) := box12112_16_gram99_run0Rows.map Grid.ofRows
private theorem box12112_16_gram99_run0_eq : (box12112_16_gram98_left.bind (run row12112Orientation.signs 4 0x9271728353822130)) = box12112_16_gram99_run0 := by decide +kernel

private theorem box12112_16_gram99_run : box12112_16_gram98_left.bind (run row12112Orientation.signs 4 0x9271728353822130) = box12112_16_gram99_run0 :=
  box12112_16_gram99_run0_eq

private def box12112_16_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram99_run0 0 0 3 6 (-67633564140432) false).map Grid.toRows)
private def box12112_16_gram99_left : Option (Grid 12) := box12112_16_gram99_leftRows.map Grid.ofRows
private theorem box12112_16_gram99_left_eq : splitChild? row12112Orientation.signs box12112_16_gram99_run0 0 0 3 6 (-67633564140432) false = box12112_16_gram99_left := by decide +kernel

private def box12112_16_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram99_run0 0 0 3 6 (-67633564140432) true).map Grid.toRows)
private def box12112_16_gram99_right : Option (Grid 12) := box12112_16_gram99_rightRows.map Grid.ofRows
private theorem box12112_16_gram99_right_eq : splitChild? row12112Orientation.signs box12112_16_gram99_run0 0 0 3 6 (-67633564140432) true = box12112_16_gram99_right := by decide +kernel

private def box12112_16_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram99_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_16_gram100_run0 : Option (Grid 12) := box12112_16_gram100_run0Rows.map Grid.ofRows
private theorem box12112_16_gram100_run0_eq : (box12112_16_gram99_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_16_gram100_run0 := by decide +kernel

private theorem box12112_16_gram100_run : box12112_16_gram99_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_16_gram100_run0 :=
  box12112_16_gram100_run0_eq

def box12112_16_gram100 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_16_gram100_checked : box12112_16_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram100_run (by decide +kernel)

private def box12112_16_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram99_right.bind (run row12112Orientation.signs 16 0x5298829692869285869395639362865265989586928692859563936286326532))).map Grid.toRows)
private def box12112_16_gram101_run0 : Option (Grid 12) := box12112_16_gram101_run0Rows.map Grid.ofRows
private theorem box12112_16_gram101_run0_eq : (box12112_16_gram99_right.bind (run row12112Orientation.signs 16 0x5298829692869285869395639362865265989586928692859563936286326532)) = box12112_16_gram101_run0 := by decide +kernel

private theorem box12112_16_gram101_run : box12112_16_gram99_right.bind (run row12112Orientation.signs 16 0x5298829692869285869395639362865265989586928692859563936286326532) = box12112_16_gram101_run0 :=
  box12112_16_gram101_run0_eq

def box12112_16_gram101 : Tree 12 := .close 16 0x5298829692869285869395639362865265989586928692859563936286326532
private theorem box12112_16_gram101_checked : box12112_16_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram101_run (by decide +kernel)

def box12112_16_gram99 : Tree 12 := .split 4 0x9271728353822130 3 6 (-67633564140432) box12112_16_gram100 box12112_16_gram101
private theorem box12112_16_gram99_checked : box12112_16_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram99_run box12112_16_gram99_left_eq box12112_16_gram99_right_eq box12112_16_gram100_checked box12112_16_gram101_checked

private def box12112_16_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram98_right.bind (run row12112Orientation.signs 16 0x9862865265988296928595639562926393629271728391728632653271322130))).map Grid.toRows)
private def box12112_16_gram102_run0 : Option (Grid 12) := box12112_16_gram102_run0Rows.map Grid.ofRows
private theorem box12112_16_gram102_run0_eq : (box12112_16_gram98_right.bind (run row12112Orientation.signs 16 0x9862865265988296928595639562926393629271728391728632653271322130)) = box12112_16_gram102_run0 := by decide +kernel

private theorem box12112_16_gram102_run : box12112_16_gram98_right.bind (run row12112Orientation.signs 16 0x9862865265988296928595639562926393629271728391728632653271322130) = box12112_16_gram102_run0 :=
  box12112_16_gram102_run0_eq

def box12112_16_gram102 : Tree 12 := .close 16 0x9862865265988296928595639562926393629271728391728632653271322130
private theorem box12112_16_gram102_checked : box12112_16_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram102_run (by decide +kernel)

def box12112_16_gram98 : Tree 12 := .split 1 0x7283 2 3 (36109087950165) box12112_16_gram99 box12112_16_gram102
private theorem box12112_16_gram98_checked : box12112_16_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram98_run box12112_16_gram98_left_eq box12112_16_gram98_right_eq box12112_16_gram99_checked box12112_16_gram102_checked

def box12112_16_gram90 : Tree 12 := .split 2 0x86737263 2 8 (-137666693116436) box12112_16_gram91 box12112_16_gram98
private theorem box12112_16_gram90_checked : box12112_16_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram89_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram90_run box12112_16_gram90_left_eq box12112_16_gram90_right_eq box12112_16_gram91_checked box12112_16_gram98_checked

private def box12112_16_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram89_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_16_gram103_run0 : Option (Grid 12) := box12112_16_gram103_run0Rows.map Grid.ofRows
private theorem box12112_16_gram103_run0_eq : (box12112_16_gram89_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_16_gram103_run0 := by decide +kernel

private theorem box12112_16_gram103_run : box12112_16_gram89_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_16_gram103_run0 :=
  box12112_16_gram103_run0_eq

private def box12112_16_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram103_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram103_left : Option (Grid 12) := box12112_16_gram103_leftRows.map Grid.ofRows
private theorem box12112_16_gram103_left_eq : splitChild? row12112Orientation.signs box12112_16_gram103_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram103_left := by decide +kernel

private def box12112_16_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram103_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram103_right : Option (Grid 12) := box12112_16_gram103_rightRows.map Grid.ofRows
private theorem box12112_16_gram103_right_eq : splitChild? row12112Orientation.signs box12112_16_gram103_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram103_right := by decide +kernel

private theorem box12112_16_gram104_run : box12112_16_gram103_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram103_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram103_left

private def box12112_16_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram103_left 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram104_left : Option (Grid 12) := box12112_16_gram104_leftRows.map Grid.ofRows
private theorem box12112_16_gram104_left_eq : splitChild? row12112Orientation.signs box12112_16_gram103_left 0 0 2 3 (36109087950165) false = box12112_16_gram104_left := by decide +kernel

private def box12112_16_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram103_left 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram104_right : Option (Grid 12) := box12112_16_gram104_rightRows.map Grid.ofRows
private theorem box12112_16_gram104_right_eq : splitChild? row12112Orientation.signs box12112_16_gram103_left 0 0 2 3 (36109087950165) true = box12112_16_gram104_right := by decide +kernel

private def box12112_16_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram104_left.bind (run row12112Orientation.signs 6 0x768372835162865265322130))).map Grid.toRows)
private def box12112_16_gram105_run0 : Option (Grid 12) := box12112_16_gram105_run0Rows.map Grid.ofRows
private theorem box12112_16_gram105_run0_eq : (box12112_16_gram104_left.bind (run row12112Orientation.signs 6 0x768372835162865265322130)) = box12112_16_gram105_run0 := by decide +kernel

private theorem box12112_16_gram105_run : box12112_16_gram104_left.bind (run row12112Orientation.signs 6 0x768372835162865265322130) = box12112_16_gram105_run0 :=
  box12112_16_gram105_run0_eq

private def box12112_16_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram105_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram105_left : Option (Grid 12) := box12112_16_gram105_leftRows.map Grid.ofRows
private theorem box12112_16_gram105_left_eq : splitChild? row12112Orientation.signs box12112_16_gram105_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram105_left := by decide +kernel

private def box12112_16_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram105_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram105_right : Option (Grid 12) := box12112_16_gram105_rightRows.map Grid.ofRows
private theorem box12112_16_gram105_right_eq : splitChild? row12112Orientation.signs box12112_16_gram105_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram105_right := by decide +kernel

private def box12112_16_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram105_left.bind (run row12112Orientation.signs 3 0x927172636532))).map Grid.toRows)
private def box12112_16_gram106_run0 : Option (Grid 12) := box12112_16_gram106_run0Rows.map Grid.ofRows
private theorem box12112_16_gram106_run0_eq : (box12112_16_gram105_left.bind (run row12112Orientation.signs 3 0x927172636532)) = box12112_16_gram106_run0 := by decide +kernel

private theorem box12112_16_gram106_run : box12112_16_gram105_left.bind (run row12112Orientation.signs 3 0x927172636532) = box12112_16_gram106_run0 :=
  box12112_16_gram106_run0_eq

private def box12112_16_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram106_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram106_left : Option (Grid 12) := box12112_16_gram106_leftRows.map Grid.ofRows
private theorem box12112_16_gram106_left_eq : splitChild? row12112Orientation.signs box12112_16_gram106_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram106_left := by decide +kernel

private def box12112_16_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram106_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram106_right : Option (Grid 12) := box12112_16_gram106_rightRows.map Grid.ofRows
private theorem box12112_16_gram106_right_eq : splitChild? row12112Orientation.signs box12112_16_gram106_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram106_right := by decide +kernel

private def box12112_16_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram106_left.bind (run row12112Orientation.signs 8 0x93659582917271329271928672838632))).map Grid.toRows)
private def box12112_16_gram107_run0 : Option (Grid 12) := box12112_16_gram107_run0Rows.map Grid.ofRows
private theorem box12112_16_gram107_run0_eq : (box12112_16_gram106_left.bind (run row12112Orientation.signs 8 0x93659582917271329271928672838632)) = box12112_16_gram107_run0 := by decide +kernel

private theorem box12112_16_gram107_run : box12112_16_gram106_left.bind (run row12112Orientation.signs 8 0x93659582917271329271928672838632) = box12112_16_gram107_run0 :=
  box12112_16_gram107_run0_eq

private def box12112_16_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram107_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram107_left : Option (Grid 12) := box12112_16_gram107_leftRows.map Grid.ofRows
private theorem box12112_16_gram107_left_eq : splitChild? row12112Orientation.signs box12112_16_gram107_run0 0 0 2 3 (29170061174128) false = box12112_16_gram107_left := by decide +kernel

private def box12112_16_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram107_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram107_right : Option (Grid 12) := box12112_16_gram107_rightRows.map Grid.ofRows
private theorem box12112_16_gram107_right_eq : splitChild? row12112Orientation.signs box12112_16_gram107_run0 0 0 2 3 (29170061174128) true = box12112_16_gram107_right := by decide +kernel

private def box12112_16_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram107_left.bind (run row12112Orientation.signs 13 0x9563958253829362653232969276768392837283538292712130))).map Grid.toRows)
private def box12112_16_gram108_run0 : Option (Grid 12) := box12112_16_gram108_run0Rows.map Grid.ofRows
private theorem box12112_16_gram108_run0_eq : (box12112_16_gram107_left.bind (run row12112Orientation.signs 13 0x9563958253829362653232969276768392837283538292712130)) = box12112_16_gram108_run0 := by decide +kernel

private theorem box12112_16_gram108_run : box12112_16_gram107_left.bind (run row12112Orientation.signs 13 0x9563958253829362653232969276768392837283538292712130) = box12112_16_gram108_run0 :=
  box12112_16_gram108_run0_eq

def box12112_16_gram108 : Tree 12 := .close 13 0x9563958253829362653232969276768392837283538292712130
private theorem box12112_16_gram108_checked : box12112_16_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram108_run (by decide +kernel)

private def box12112_16_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram107_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130))).map Grid.toRows)
private def box12112_16_gram109_run0 : Option (Grid 12) := box12112_16_gram109_run0Rows.map Grid.ofRows
private theorem box12112_16_gram109_run0_eq : (box12112_16_gram107_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130)) = box12112_16_gram109_run0 := by decide +kernel

private theorem box12112_16_gram109_run : box12112_16_gram107_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130) = box12112_16_gram109_run0 :=
  box12112_16_gram109_run0_eq

def box12112_16_gram109 : Tree 12 := .close 7 0x9286869392639362863292712130
private theorem box12112_16_gram109_checked : box12112_16_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram109_run (by decide +kernel)

def box12112_16_gram107 : Tree 12 := .split 8 0x93659582917271329271928672838632 2 3 (29170061174128) box12112_16_gram108 box12112_16_gram109
private theorem box12112_16_gram107_checked : box12112_16_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram107_run box12112_16_gram107_left_eq box12112_16_gram107_right_eq box12112_16_gram108_checked box12112_16_gram109_checked

private def box12112_16_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram106_right.bind (run row12112Orientation.signs 12 0x986286328296926392839386928693659582658253828632))).map Grid.toRows)
private def box12112_16_gram110_run0 : Option (Grid 12) := box12112_16_gram110_run0Rows.map Grid.ofRows
private theorem box12112_16_gram110_run0_eq : (box12112_16_gram106_right.bind (run row12112Orientation.signs 12 0x986286328296926392839386928693659582658253828632)) = box12112_16_gram110_run0 := by decide +kernel

private theorem box12112_16_gram110_run : box12112_16_gram106_right.bind (run row12112Orientation.signs 12 0x986286328296926392839386928693659582658253828632) = box12112_16_gram110_run0 :=
  box12112_16_gram110_run0_eq

def box12112_16_gram110 : Tree 12 := .close 12 0x986286328296926392839386928693659582658253828632
private theorem box12112_16_gram110_checked : box12112_16_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram110_run (by decide +kernel)

def box12112_16_gram106 : Tree 12 := .split 3 0x927172636532 2 8 (-149210258988271) box12112_16_gram107 box12112_16_gram110
private theorem box12112_16_gram106_checked : box12112_16_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram105_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram106_run box12112_16_gram106_left_eq box12112_16_gram106_right_eq box12112_16_gram107_checked box12112_16_gram110_checked

private def box12112_16_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram105_right.bind (run row12112Orientation.signs 4 0x7285753275636132))).map Grid.toRows)
private def box12112_16_gram111_run0 : Option (Grid 12) := box12112_16_gram111_run0Rows.map Grid.ofRows
private theorem box12112_16_gram111_run0_eq : (box12112_16_gram105_right.bind (run row12112Orientation.signs 4 0x7285753275636132)) = box12112_16_gram111_run0 := by decide +kernel

private theorem box12112_16_gram111_run : box12112_16_gram105_right.bind (run row12112Orientation.signs 4 0x7285753275636132) = box12112_16_gram111_run0 :=
  box12112_16_gram111_run0_eq

private def box12112_16_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram111_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram111_left : Option (Grid 12) := box12112_16_gram111_leftRows.map Grid.ofRows
private theorem box12112_16_gram111_left_eq : splitChild? row12112Orientation.signs box12112_16_gram111_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram111_left := by decide +kernel

private def box12112_16_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram111_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram111_right : Option (Grid 12) := box12112_16_gram111_rightRows.map Grid.ofRows
private theorem box12112_16_gram111_right_eq : splitChild? row12112Orientation.signs box12112_16_gram111_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram111_right := by decide +kernel

private def box12112_16_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram111_left.bind (run row12112Orientation.signs 4 0x91727132a2857283))).map Grid.toRows)
private def box12112_16_gram112_run0 : Option (Grid 12) := box12112_16_gram112_run0Rows.map Grid.ofRows
private theorem box12112_16_gram112_run0_eq : (box12112_16_gram111_left.bind (run row12112Orientation.signs 4 0x91727132a2857283)) = box12112_16_gram112_run0 := by decide +kernel

private theorem box12112_16_gram112_run : box12112_16_gram111_left.bind (run row12112Orientation.signs 4 0x91727132a2857283) = box12112_16_gram112_run0 :=
  box12112_16_gram112_run0_eq

private def box12112_16_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram112_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram112_left : Option (Grid 12) := box12112_16_gram112_leftRows.map Grid.ofRows
private theorem box12112_16_gram112_left_eq : splitChild? row12112Orientation.signs box12112_16_gram112_run0 0 0 2 3 (29170061174128) false = box12112_16_gram112_left := by decide +kernel

private def box12112_16_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram112_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram112_right : Option (Grid 12) := box12112_16_gram112_rightRows.map Grid.ofRows
private theorem box12112_16_gram112_right_eq : splitChild? row12112Orientation.signs box12112_16_gram112_run0 0 0 2 3 (29170061174128) true = box12112_16_gram112_right := by decide +kernel

private def box12112_16_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram112_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324251431054ba51baa2b7b1a5b563b263b372b1724031a72143989365a194b263b16351639582b372917265327132513242109286b2767683728351635382863292712130))).map Grid.toRows)
private def box12112_16_gram113_run0 : Option (Grid 12) := box12112_16_gram113_run0Rows.map Grid.ofRows
private theorem box12112_16_gram113_run0_eq : (box12112_16_gram112_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324251431054ba51baa2b7b1a5b563b263b372b1724031a72143989365a194b263b16351639582b372917265327132513242109286b2767683728351635382863292712130)) = box12112_16_gram113_run0 := by decide +kernel

private def box12112_16_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram113_run0.bind (run row12112Orientation.signs 6 0xb1a4a152b432b13242514310))).map Grid.toRows)
private def box12112_16_gram113_run32 : Option (Grid 12) := box12112_16_gram113_run32Rows.map Grid.ofRows
private theorem box12112_16_gram113_run32_eq : (box12112_16_gram113_run0.bind (run row12112Orientation.signs 6 0xb1a4a152b432b13242514310)) = box12112_16_gram113_run32 := by decide +kernel

private theorem box12112_16_gram113_run : box12112_16_gram112_left.bind (run row12112Orientation.signs 38 0xb1a4a152b432b1324251431054ba51baa2b7b1a5b563b263b372b1724031a72143989365a194b263b16351639582b372917265327132513242109286b2767683728351635382863292712130) = box12112_16_gram113_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a152b432b1324251431054ba51baa2b7b1a5b563b263b372b1724031a72143989365a194b263b16351639582b372917265327132513242109286b2767683728351635382863292712130 box12112_16_gram113_run0_eq (box12112_16_gram113_run32_eq)

def box12112_16_gram113 : Tree 12 := .close 38 0xb1a4a152b432b1324251431054ba51baa2b7b1a5b563b263b372b1724031a72143989365a194b263b16351639582b372917265327132513242109286b2767683728351635382863292712130
private theorem box12112_16_gram113_checked : box12112_16_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram113_run (by decide +kernel)

private def box12112_16_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram112_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_16_gram114_run0 : Option (Grid 12) := box12112_16_gram114_run0Rows.map Grid.ofRows
private theorem box12112_16_gram114_run0_eq : (box12112_16_gram112_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_16_gram114_run0 := by decide +kernel

private theorem box12112_16_gram114_run : box12112_16_gram112_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_16_gram114_run0 :=
  box12112_16_gram114_run0_eq

def box12112_16_gram114 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_16_gram114_checked : box12112_16_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram114_run (by decide +kernel)

def box12112_16_gram112 : Tree 12 := .split 4 0x91727132a2857283 2 3 (29170061174128) box12112_16_gram113 box12112_16_gram114
private theorem box12112_16_gram112_checked : box12112_16_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram112_run box12112_16_gram112_left_eq box12112_16_gram112_right_eq box12112_16_gram113_checked box12112_16_gram114_checked

private def box12112_16_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram111_right.bind (run row12112Orientation.signs 24 0xa8b5b832b532a285b263b372a8b5b873b263b372b832b532b263b372b263b1635163b372b27676837283816353828632))).map Grid.toRows)
private def box12112_16_gram115_run0 : Option (Grid 12) := box12112_16_gram115_run0Rows.map Grid.ofRows
private theorem box12112_16_gram115_run0_eq : (box12112_16_gram111_right.bind (run row12112Orientation.signs 24 0xa8b5b832b532a285b263b372a8b5b873b263b372b832b532b263b372b263b1635163b372b27676837283816353828632)) = box12112_16_gram115_run0 := by decide +kernel

private theorem box12112_16_gram115_run : box12112_16_gram111_right.bind (run row12112Orientation.signs 24 0xa8b5b832b532a285b263b372a8b5b873b263b372b832b532b263b372b263b1635163b372b27676837283816353828632) = box12112_16_gram115_run0 :=
  box12112_16_gram115_run0_eq

private def box12112_16_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram115_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram115_left : Option (Grid 12) := box12112_16_gram115_leftRows.map Grid.ofRows
private theorem box12112_16_gram115_left_eq : splitChild? row12112Orientation.signs box12112_16_gram115_run0 0 0 2 3 (29170061174128) false = box12112_16_gram115_left := by decide +kernel

private def box12112_16_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram115_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram115_right : Option (Grid 12) := box12112_16_gram115_rightRows.map Grid.ofRows
private theorem box12112_16_gram115_right_eq : splitChild? row12112Orientation.signs box12112_16_gram115_run0 0 0 2 3 (29170061174128) true = box12112_16_gram115_right := by decide +kernel

private def box12112_16_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram115_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5b873b56351635382a182b372b832b5326532b132813261322130))).map Grid.toRows)
private def box12112_16_gram116_run0 : Option (Grid 12) := box12112_16_gram116_run0Rows.map Grid.ofRows
private theorem box12112_16_gram116_run0_eq : (box12112_16_gram115_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5b873b56351635382a182b372b832b5326532b132813261322130)) = box12112_16_gram116_run0 := by decide +kernel

private theorem box12112_16_gram116_run : box12112_16_gram115_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5b873b56351635382a182b372b832b5326532b132813261322130) = box12112_16_gram116_run0 :=
  box12112_16_gram116_run0_eq

def box12112_16_gram116 : Tree 12 := .close 17 0x51baa1b8a8b5b1a5b873b56351635382a182b372b832b5326532b132813261322130
private theorem box12112_16_gram116_checked : box12112_16_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram116_run (by decide +kernel)

private def box12112_16_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram115_right.bind (run row12112Orientation.signs 6 0xb1a5a182b132813251322130))).map Grid.toRows)
private def box12112_16_gram117_run0 : Option (Grid 12) := box12112_16_gram117_run0Rows.map Grid.ofRows
private theorem box12112_16_gram117_run0_eq : (box12112_16_gram115_right.bind (run row12112Orientation.signs 6 0xb1a5a182b132813251322130)) = box12112_16_gram117_run0 := by decide +kernel

private theorem box12112_16_gram117_run : box12112_16_gram115_right.bind (run row12112Orientation.signs 6 0xb1a5a182b132813251322130) = box12112_16_gram117_run0 :=
  box12112_16_gram117_run0_eq

def box12112_16_gram117 : Tree 12 := .close 6 0xb1a5a182b132813251322130
private theorem box12112_16_gram117_checked : box12112_16_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram117_run (by decide +kernel)

def box12112_16_gram115 : Tree 12 := .split 24 0xa8b5b832b532a285b263b372a8b5b873b263b372b832b532b263b372b263b1635163b372b27676837283816353828632 2 3 (29170061174128) box12112_16_gram116 box12112_16_gram117
private theorem box12112_16_gram115_checked : box12112_16_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram115_run box12112_16_gram115_left_eq box12112_16_gram115_right_eq box12112_16_gram116_checked box12112_16_gram117_checked

def box12112_16_gram111 : Tree 12 := .split 4 0x7285753275636132 2 8 (-149210258988271) box12112_16_gram112 box12112_16_gram115
private theorem box12112_16_gram111_checked : box12112_16_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram111_run box12112_16_gram111_left_eq box12112_16_gram111_right_eq box12112_16_gram112_checked box12112_16_gram115_checked

def box12112_16_gram105 : Tree 12 := .split 6 0x768372835162865265322130 3 6 (-43758637837139) box12112_16_gram106 box12112_16_gram111
private theorem box12112_16_gram105_checked : box12112_16_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram105_run box12112_16_gram105_left_eq box12112_16_gram105_right_eq box12112_16_gram106_checked box12112_16_gram111_checked

private def box12112_16_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram104_right.bind (run row12112Orientation.signs 13 0x7285927175327132752172837263516351628632653261322130))).map Grid.toRows)
private def box12112_16_gram118_run0 : Option (Grid 12) := box12112_16_gram118_run0Rows.map Grid.ofRows
private theorem box12112_16_gram118_run0_eq : (box12112_16_gram104_right.bind (run row12112Orientation.signs 13 0x7285927175327132752172837263516351628632653261322130)) = box12112_16_gram118_run0 := by decide +kernel

private theorem box12112_16_gram118_run : box12112_16_gram104_right.bind (run row12112Orientation.signs 13 0x7285927175327132752172837263516351628632653261322130) = box12112_16_gram118_run0 :=
  box12112_16_gram118_run0_eq

private def box12112_16_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram118_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram118_left : Option (Grid 12) := box12112_16_gram118_leftRows.map Grid.ofRows
private theorem box12112_16_gram118_left_eq : splitChild? row12112Orientation.signs box12112_16_gram118_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram118_left := by decide +kernel

private def box12112_16_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram118_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram118_right : Option (Grid 12) := box12112_16_gram118_rightRows.map Grid.ofRows
private theorem box12112_16_gram118_right_eq : splitChild? row12112Orientation.signs box12112_16_gram118_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram118_right := by decide +kernel

private def box12112_16_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram118_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_16_gram119_run0 : Option (Grid 12) := box12112_16_gram119_run0Rows.map Grid.ofRows
private theorem box12112_16_gram119_run0_eq : (box12112_16_gram118_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_16_gram119_run0 := by decide +kernel

private theorem box12112_16_gram119_run : box12112_16_gram118_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_16_gram119_run0 :=
  box12112_16_gram119_run0_eq

def box12112_16_gram119 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_16_gram119_checked : box12112_16_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram119_run (by decide +kernel)

private def box12112_16_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram118_right.bind (run row12112Orientation.signs 5 0x92639362865265326032))).map Grid.toRows)
private def box12112_16_gram120_run0 : Option (Grid 12) := box12112_16_gram120_run0Rows.map Grid.ofRows
private theorem box12112_16_gram120_run0_eq : (box12112_16_gram118_right.bind (run row12112Orientation.signs 5 0x92639362865265326032)) = box12112_16_gram120_run0 := by decide +kernel

private theorem box12112_16_gram120_run : box12112_16_gram118_right.bind (run row12112Orientation.signs 5 0x92639362865265326032) = box12112_16_gram120_run0 :=
  box12112_16_gram120_run0_eq

private def box12112_16_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram120_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram120_left : Option (Grid 12) := box12112_16_gram120_leftRows.map Grid.ofRows
private theorem box12112_16_gram120_left_eq : splitChild? row12112Orientation.signs box12112_16_gram120_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram120_left := by decide +kernel

private def box12112_16_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram120_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram120_right : Option (Grid 12) := box12112_16_gram120_rightRows.map Grid.ofRows
private theorem box12112_16_gram120_right_eq : splitChild? row12112Orientation.signs box12112_16_gram120_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram120_right := by decide +kernel

private def box12112_16_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram120_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_16_gram121_run0 : Option (Grid 12) := box12112_16_gram121_run0Rows.map Grid.ofRows
private theorem box12112_16_gram121_run0_eq : (box12112_16_gram120_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_16_gram121_run0 := by decide +kernel

private theorem box12112_16_gram121_run : box12112_16_gram120_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_16_gram121_run0 :=
  box12112_16_gram121_run0_eq

def box12112_16_gram121 : Tree 12 := .close 2 0x82968632
private theorem box12112_16_gram121_checked : box12112_16_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram121_run (by decide +kernel)

private def box12112_16_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram120_right.bind (run row12112Orientation.signs 27 0x869565939563958265829362863286908296928690868692956286329071829692869183869293629062713270329286728386528132))).map Grid.toRows)
private def box12112_16_gram122_run0 : Option (Grid 12) := box12112_16_gram122_run0Rows.map Grid.ofRows
private theorem box12112_16_gram122_run0_eq : (box12112_16_gram120_right.bind (run row12112Orientation.signs 27 0x869565939563958265829362863286908296928690868692956286329071829692869183869293629062713270329286728386528132)) = box12112_16_gram122_run0 := by decide +kernel

private theorem box12112_16_gram122_run : box12112_16_gram120_right.bind (run row12112Orientation.signs 27 0x869565939563958265829362863286908296928690868692956286329071829692869183869293629062713270329286728386528132) = box12112_16_gram122_run0 :=
  box12112_16_gram122_run0_eq

def box12112_16_gram122 : Tree 12 := .close 27 0x869565939563958265829362863286908296928690868692956286329071829692869183869293629062713270329286728386528132
private theorem box12112_16_gram122_checked : box12112_16_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram122_run (by decide +kernel)

def box12112_16_gram120 : Tree 12 := .split 5 0x92639362865265326032 2 8 (-149210258988271) box12112_16_gram121 box12112_16_gram122
private theorem box12112_16_gram120_checked : box12112_16_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram120_run box12112_16_gram120_left_eq box12112_16_gram120_right_eq box12112_16_gram121_checked box12112_16_gram122_checked

def box12112_16_gram118 : Tree 12 := .split 13 0x7285927175327132752172837263516351628632653261322130 3 6 (-43758637837139) box12112_16_gram119 box12112_16_gram120
private theorem box12112_16_gram118_checked : box12112_16_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram118_run box12112_16_gram118_left_eq box12112_16_gram118_right_eq box12112_16_gram119_checked box12112_16_gram120_checked

def box12112_16_gram104 : Tree 12 := .split 0 0x0 2 3 (36109087950165) box12112_16_gram105 box12112_16_gram118
private theorem box12112_16_gram104_checked : box12112_16_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram104_run box12112_16_gram104_left_eq box12112_16_gram104_right_eq box12112_16_gram105_checked box12112_16_gram118_checked

private def box12112_16_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram103_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_16_gram123_run0 : Option (Grid 12) := box12112_16_gram123_run0Rows.map Grid.ofRows
private theorem box12112_16_gram123_run0_eq : (box12112_16_gram103_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_16_gram123_run0 := by decide +kernel

private theorem box12112_16_gram123_run : box12112_16_gram103_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_16_gram123_run0 :=
  box12112_16_gram123_run0_eq

private def box12112_16_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram123_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram123_left : Option (Grid 12) := box12112_16_gram123_leftRows.map Grid.ofRows
private theorem box12112_16_gram123_left_eq : splitChild? row12112Orientation.signs box12112_16_gram123_run0 0 0 2 3 (36109087950165) false = box12112_16_gram123_left := by decide +kernel

private def box12112_16_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram123_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram123_right : Option (Grid 12) := box12112_16_gram123_rightRows.map Grid.ofRows
private theorem box12112_16_gram123_right_eq : splitChild? row12112Orientation.signs box12112_16_gram123_run0 0 0 2 3 (36109087950165) true = box12112_16_gram123_right := by decide +kernel

private def box12112_16_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram123_left.bind (run row12112Orientation.signs 26 0x76b3b263b372b263b372b263b372b263b372b263b372b263b37281324210b276b165768372838163516351628632613250322130))).map Grid.toRows)
private def box12112_16_gram124_run0 : Option (Grid 12) := box12112_16_gram124_run0Rows.map Grid.ofRows
private theorem box12112_16_gram124_run0_eq : (box12112_16_gram123_left.bind (run row12112Orientation.signs 26 0x76b3b263b372b263b372b263b372b263b372b263b372b263b37281324210b276b165768372838163516351628632613250322130)) = box12112_16_gram124_run0 := by decide +kernel

private theorem box12112_16_gram124_run : box12112_16_gram123_left.bind (run row12112Orientation.signs 26 0x76b3b263b372b263b372b263b372b263b372b263b372b263b37281324210b276b165768372838163516351628632613250322130) = box12112_16_gram124_run0 :=
  box12112_16_gram124_run0_eq

private def box12112_16_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram124_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram124_left : Option (Grid 12) := box12112_16_gram124_leftRows.map Grid.ofRows
private theorem box12112_16_gram124_left_eq : splitChild? row12112Orientation.signs box12112_16_gram124_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram124_left := by decide +kernel

private def box12112_16_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram124_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram124_right : Option (Grid 12) := box12112_16_gram124_rightRows.map Grid.ofRows
private theorem box12112_16_gram124_right_eq : splitChild? row12112Orientation.signs box12112_16_gram124_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram124_right := by decide +kernel

private def box12112_16_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram124_left.bind (run row12112Orientation.signs 11 0x867376b392639283b372936292867683b26386326532))).map Grid.toRows)
private def box12112_16_gram125_run0 : Option (Grid 12) := box12112_16_gram125_run0Rows.map Grid.ofRows
private theorem box12112_16_gram125_run0_eq : (box12112_16_gram124_left.bind (run row12112Orientation.signs 11 0x867376b392639283b372936292867683b26386326532)) = box12112_16_gram125_run0 := by decide +kernel

private theorem box12112_16_gram125_run : box12112_16_gram124_left.bind (run row12112Orientation.signs 11 0x867376b392639283b372936292867683b26386326532) = box12112_16_gram125_run0 :=
  box12112_16_gram125_run0_eq

private def box12112_16_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram125_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram125_left : Option (Grid 12) := box12112_16_gram125_leftRows.map Grid.ofRows
private theorem box12112_16_gram125_left_eq : splitChild? row12112Orientation.signs box12112_16_gram125_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram125_left := by decide +kernel

private def box12112_16_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram125_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram125_right : Option (Grid 12) := box12112_16_gram125_rightRows.map Grid.ofRows
private theorem box12112_16_gram125_right_eq : splitChild? row12112Orientation.signs box12112_16_gram125_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram125_right := by decide +kernel

private def box12112_16_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram125_left.bind (run row12112Orientation.signs 9 0x729692869276928572839563658253828632))).map Grid.toRows)
private def box12112_16_gram126_run0 : Option (Grid 12) := box12112_16_gram126_run0Rows.map Grid.ofRows
private theorem box12112_16_gram126_run0_eq : (box12112_16_gram125_left.bind (run row12112Orientation.signs 9 0x729692869276928572839563658253828632)) = box12112_16_gram126_run0 := by decide +kernel

private theorem box12112_16_gram126_run : box12112_16_gram125_left.bind (run row12112Orientation.signs 9 0x729692869276928572839563658253828632) = box12112_16_gram126_run0 :=
  box12112_16_gram126_run0_eq

def box12112_16_gram126 : Tree 12 := .close 9 0x729692869276928572839563658253828632
private theorem box12112_16_gram126_checked : box12112_16_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram126_run (by decide +kernel)

private def box12112_16_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram125_right.bind (run row12112Orientation.signs 6 0x829692869276768372838632))).map Grid.toRows)
private def box12112_16_gram127_run0 : Option (Grid 12) := box12112_16_gram127_run0Rows.map Grid.ofRows
private theorem box12112_16_gram127_run0_eq : (box12112_16_gram125_right.bind (run row12112Orientation.signs 6 0x829692869276768372838632)) = box12112_16_gram127_run0 := by decide +kernel

private theorem box12112_16_gram127_run : box12112_16_gram125_right.bind (run row12112Orientation.signs 6 0x829692869276768372838632) = box12112_16_gram127_run0 :=
  box12112_16_gram127_run0_eq

def box12112_16_gram127 : Tree 12 := .close 6 0x829692869276768372838632
private theorem box12112_16_gram127_checked : box12112_16_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram127_run (by decide +kernel)

def box12112_16_gram125 : Tree 12 := .split 11 0x867376b392639283b372936292867683b26386326532 2 8 (-126123127244602) box12112_16_gram126 box12112_16_gram127
private theorem box12112_16_gram125_checked : box12112_16_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram125_run box12112_16_gram125_left_eq box12112_16_gram125_right_eq box12112_16_gram126_checked box12112_16_gram127_checked

private def box12112_16_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram124_right.bind (run row12112Orientation.signs 32 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b37295629362b832653251325386928676b38673b26392637263b3726532538676b392838673b2637263b372936265325386928676b38673b2637263b372863265326132))).map Grid.toRows)
private def box12112_16_gram128_run0 : Option (Grid 12) := box12112_16_gram128_run0Rows.map Grid.ofRows
private theorem box12112_16_gram128_run0_eq : (box12112_16_gram124_right.bind (run row12112Orientation.signs 32 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b37295629362b832653251325386928676b38673b26392637263b3726532538676b392838673b2637263b372936265325386928676b38673b2637263b372863265326132)) = box12112_16_gram128_run0 := by decide +kernel

private def box12112_16_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram128_run0.bind (run row12112Orientation.signs 32 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b3729562))).map Grid.toRows)
private def box12112_16_gram128_run32 : Option (Grid 12) := box12112_16_gram128_run32Rows.map Grid.ofRows
private theorem box12112_16_gram128_run32_eq : (box12112_16_gram128_run0.bind (run row12112Orientation.signs 32 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b3729562)) = box12112_16_gram128_run32 := by decide +kernel

private def box12112_16_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram128_run32.bind (run row12112Orientation.signs 32 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132))).map Grid.toRows)
private def box12112_16_gram128_run64 : Option (Grid 12) := box12112_16_gram128_run64Rows.map Grid.ofRows
private theorem box12112_16_gram128_run64_eq : (box12112_16_gram128_run32.bind (run row12112Orientation.signs 32 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132)) = box12112_16_gram128_run64 := by decide +kernel

private def box12112_16_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram128_run64.bind (run row12112Orientation.signs 3 0x5041503154ba))).map Grid.toRows)
private def box12112_16_gram128_run96 : Option (Grid 12) := box12112_16_gram128_run96Rows.map Grid.ofRows
private theorem box12112_16_gram128_run96_eq : (box12112_16_gram128_run64.bind (run row12112Orientation.signs 3 0x5041503154ba)) = box12112_16_gram128_run96 := by decide +kernel

private theorem box12112_16_gram128_run : box12112_16_gram124_right.bind (run row12112Orientation.signs 99 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b37295629362b832653251325386928676b38673b26392637263b3726532538676b392838673b2637263b372936265325386928676b38673b2637263b372863265326132) = box12112_16_gram128_run96 :=
  run_from_eq row12112Orientation.signs 32 67 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b37295629362b832653251325386928676b38673b26392637263b3726532538676b392838673b2637263b372936265325386928676b38673b2637263b372863265326132 box12112_16_gram128_run0_eq (run_from_eq row12112Orientation.signs 32 35 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b3729562 box12112_16_gram128_run32_eq (run_from_eq row12112Orientation.signs 32 3 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132 box12112_16_gram128_run64_eq (box12112_16_gram128_run96_eq)))

def box12112_16_gram128 : Tree 12 := .close 99 0x5041503154ba51baa1b8a187a8b5b194b9839183b873b372b9629362b832b532b432b1324251431054baa7b8b38753869286a8b5b8738673b2637263b372b832b532b4325132425140514310b3875496538676b3b87386739563b26372635163b3729362b832653251324051b38754965386928676b3b87386739563b26372635163b37295629362b832653251325386928676b38673b26392637263b3726532538676b392838673b2637263b372936265325386928676b38673b2637263b372863265326132
private theorem box12112_16_gram128_checked : box12112_16_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram128_run (by decide +kernel)

def box12112_16_gram124 : Tree 12 := .split 26 0x76b3b263b372b263b372b263b372b263b372b263b372b263b37281324210b276b165768372838163516351628632613250322130 3 6 (-43758637837139) box12112_16_gram125 box12112_16_gram128
private theorem box12112_16_gram124_checked : box12112_16_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram124_run box12112_16_gram124_left_eq box12112_16_gram124_right_eq box12112_16_gram125_checked box12112_16_gram128_checked

private def box12112_16_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130))).map Grid.toRows)
private def box12112_16_gram129_run0 : Option (Grid 12) := box12112_16_gram129_run0Rows.map Grid.ofRows
private theorem box12112_16_gram129_run0_eq : (box12112_16_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130)) = box12112_16_gram129_run0 := by decide +kernel

private theorem box12112_16_gram129_run : box12112_16_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130) = box12112_16_gram129_run0 :=
  box12112_16_gram129_run0_eq

private def box12112_16_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram129_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram129_left : Option (Grid 12) := box12112_16_gram129_leftRows.map Grid.ofRows
private theorem box12112_16_gram129_left_eq : splitChild? row12112Orientation.signs box12112_16_gram129_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram129_left := by decide +kernel

private def box12112_16_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram129_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram129_right : Option (Grid 12) := box12112_16_gram129_rightRows.map Grid.ofRows
private theorem box12112_16_gram129_right_eq : splitChild? row12112Orientation.signs box12112_16_gram129_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram129_right := by decide +kernel

private def box12112_16_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram129_left.bind (run row12112Orientation.signs 18 0x829692859562865265989285956365326598539895639582956292869263936286326532))).map Grid.toRows)
private def box12112_16_gram130_run0 : Option (Grid 12) := box12112_16_gram130_run0Rows.map Grid.ofRows
private theorem box12112_16_gram130_run0_eq : (box12112_16_gram129_left.bind (run row12112Orientation.signs 18 0x829692859562865265989285956365326598539895639582956292869263936286326532)) = box12112_16_gram130_run0 := by decide +kernel

private theorem box12112_16_gram130_run : box12112_16_gram129_left.bind (run row12112Orientation.signs 18 0x829692859562865265989285956365326598539895639582956292869263936286326532) = box12112_16_gram130_run0 :=
  box12112_16_gram130_run0_eq

def box12112_16_gram130 : Tree 12 := .close 18 0x829692859562865265989285956365326598539895639582956292869263936286326532
private theorem box12112_16_gram130_checked : box12112_16_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram130_run (by decide +kernel)

private def box12112_16_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram129_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b376b16576838632))).map Grid.toRows)
private def box12112_16_gram131_run0 : Option (Grid 12) := box12112_16_gram131_run0Rows.map Grid.ofRows
private theorem box12112_16_gram131_run0_eq : (box12112_16_gram129_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b376b16576838632)) = box12112_16_gram131_run0 := by decide +kernel

private theorem box12112_16_gram131_run : box12112_16_gram129_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b376b16576838632) = box12112_16_gram131_run0 :=
  box12112_16_gram131_run0_eq

private def box12112_16_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram131_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram131_left : Option (Grid 12) := box12112_16_gram131_leftRows.map Grid.ofRows
private theorem box12112_16_gram131_left_eq : splitChild? row12112Orientation.signs box12112_16_gram131_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram131_left := by decide +kernel

private def box12112_16_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram131_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram131_right : Option (Grid 12) := box12112_16_gram131_rightRows.map Grid.ofRows
private theorem box12112_16_gram131_right_eq : splitChild? row12112Orientation.signs box12112_16_gram131_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram131_right := by decide +kernel

private def box12112_16_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram131_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632))).map Grid.toRows)
private def box12112_16_gram132_run0 : Option (Grid 12) := box12112_16_gram132_run0Rows.map Grid.ofRows
private theorem box12112_16_gram132_run0_eq : (box12112_16_gram131_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632)) = box12112_16_gram132_run0 := by decide +kernel

private theorem box12112_16_gram132_run : box12112_16_gram131_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632) = box12112_16_gram132_run0 :=
  box12112_16_gram132_run0_eq

def box12112_16_gram132 : Tree 12 := .close 16 0x21b7b1a5a194b563b263b372917265327132513292867283b2635382b3728632
private theorem box12112_16_gram132_checked : box12112_16_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram131_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram132_run (by decide +kernel)

private def box12112_16_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram131_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b3726532513292867283b2635382b37286328132))).map Grid.toRows)
private def box12112_16_gram133_run0 : Option (Grid 12) := box12112_16_gram133_run0Rows.map Grid.ofRows
private theorem box12112_16_gram133_run0_eq : (box12112_16_gram131_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b3726532513292867283b2635382b37286328132)) = box12112_16_gram133_run0 := by decide +kernel

private theorem box12112_16_gram133_run : box12112_16_gram131_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b3726532513292867283b2635382b37286328132) = box12112_16_gram133_run0 :=
  box12112_16_gram133_run0_eq

def box12112_16_gram133 : Tree 12 := .close 16 0x21b7b1a5a194b563b2639182b3726532513292867283b2635382b37286328132
private theorem box12112_16_gram133_checked : box12112_16_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram131_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram133_run (by decide +kernel)

def box12112_16_gram131 : Tree 12 := .split 9 0xb263b372b263b372b263b376b16576838632 2 8 (-126123127244602) box12112_16_gram132 box12112_16_gram133
private theorem box12112_16_gram131_checked : box12112_16_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram131_run box12112_16_gram131_left_eq box12112_16_gram131_right_eq box12112_16_gram132_checked box12112_16_gram133_checked

def box12112_16_gram129 : Tree 12 := .split 8 0x92718152713251327283516261322130 3 6 (-43758637837139) box12112_16_gram130 box12112_16_gram131
private theorem box12112_16_gram129_checked : box12112_16_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram129_run box12112_16_gram129_left_eq box12112_16_gram129_right_eq box12112_16_gram130_checked box12112_16_gram131_checked

def box12112_16_gram123 : Tree 12 := .split 1 0x8652 2 3 (36109087950165) box12112_16_gram124 box12112_16_gram129
private theorem box12112_16_gram123_checked : box12112_16_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram123_run box12112_16_gram123_left_eq box12112_16_gram123_right_eq box12112_16_gram124_checked box12112_16_gram129_checked

def box12112_16_gram103 : Tree 12 := .split 3 0x726365326130 2 8 (-137666693116436) box12112_16_gram104 box12112_16_gram123
private theorem box12112_16_gram103_checked : box12112_16_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram103_run box12112_16_gram103_left_eq box12112_16_gram103_right_eq box12112_16_gram104_checked box12112_16_gram123_checked

def box12112_16_gram89 : Tree 12 := .split 1 0x6032 3 6 (-55696100988785) box12112_16_gram90 box12112_16_gram103
private theorem box12112_16_gram89_checked : box12112_16_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram89_run box12112_16_gram89_left_eq box12112_16_gram89_right_eq box12112_16_gram90_checked box12112_16_gram103_checked

private def box12112_16_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram88_right.bind (run row12112Orientation.signs 6 0x927191726120728372632130))).map Grid.toRows)
private def box12112_16_gram134_run0 : Option (Grid 12) := box12112_16_gram134_run0Rows.map Grid.ofRows
private theorem box12112_16_gram134_run0_eq : (box12112_16_gram88_right.bind (run row12112Orientation.signs 6 0x927191726120728372632130)) = box12112_16_gram134_run0 := by decide +kernel

private theorem box12112_16_gram134_run : box12112_16_gram88_right.bind (run row12112Orientation.signs 6 0x927191726120728372632130) = box12112_16_gram134_run0 :=
  box12112_16_gram134_run0_eq

private def box12112_16_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram134_run0 0 0 3 6 (-55696100988785) false).map Grid.toRows)
private def box12112_16_gram134_left : Option (Grid 12) := box12112_16_gram134_leftRows.map Grid.ofRows
private theorem box12112_16_gram134_left_eq : splitChild? row12112Orientation.signs box12112_16_gram134_run0 0 0 3 6 (-55696100988785) false = box12112_16_gram134_left := by decide +kernel

private def box12112_16_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram134_run0 0 0 3 6 (-55696100988785) true).map Grid.toRows)
private def box12112_16_gram134_right : Option (Grid 12) := box12112_16_gram134_rightRows.map Grid.ofRows
private theorem box12112_16_gram134_right_eq : splitChild? row12112Orientation.signs box12112_16_gram134_run0 0 0 3 6 (-55696100988785) true = box12112_16_gram134_right := by decide +kernel

private def box12112_16_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram134_left.bind (run row12112Orientation.signs 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532))).map Grid.toRows)
private def box12112_16_gram135_run0 : Option (Grid 12) := box12112_16_gram135_run0Rows.map Grid.ofRows
private theorem box12112_16_gram135_run0_eq : (box12112_16_gram134_left.bind (run row12112Orientation.signs 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532)) = box12112_16_gram135_run0 := by decide +kernel

private theorem box12112_16_gram135_run : box12112_16_gram134_left.bind (run row12112Orientation.signs 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532) = box12112_16_gram135_run0 :=
  box12112_16_gram135_run0_eq

def box12112_16_gram135 : Tree 12 := .close 20 0x92859265956395826582956293626598829692869562863292718296728386328296867386326532
private theorem box12112_16_gram135_checked : box12112_16_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram135_run (by decide +kernel)

private def box12112_16_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram134_right.bind (run row12112Orientation.signs 7 0x5120867372635063936265326032))).map Grid.toRows)
private def box12112_16_gram136_run0 : Option (Grid 12) := box12112_16_gram136_run0Rows.map Grid.ofRows
private theorem box12112_16_gram136_run0_eq : (box12112_16_gram134_right.bind (run row12112Orientation.signs 7 0x5120867372635063936265326032)) = box12112_16_gram136_run0 := by decide +kernel

private theorem box12112_16_gram136_run : box12112_16_gram134_right.bind (run row12112Orientation.signs 7 0x5120867372635063936265326032) = box12112_16_gram136_run0 :=
  box12112_16_gram136_run0_eq

private def box12112_16_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram136_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram136_left : Option (Grid 12) := box12112_16_gram136_leftRows.map Grid.ofRows
private theorem box12112_16_gram136_left_eq : splitChild? row12112Orientation.signs box12112_16_gram136_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram136_left := by decide +kernel

private def box12112_16_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram136_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram136_right : Option (Grid 12) := box12112_16_gram136_rightRows.map Grid.ofRows
private theorem box12112_16_gram136_right_eq : splitChild? row12112Orientation.signs box12112_16_gram136_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram136_right := by decide +kernel

private def box12112_16_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram136_left.bind (run row12112Orientation.signs 10 0x8692863292718296729692867683918386328132))).map Grid.toRows)
private def box12112_16_gram137_run0 : Option (Grid 12) := box12112_16_gram137_run0Rows.map Grid.ofRows
private theorem box12112_16_gram137_run0_eq : (box12112_16_gram136_left.bind (run row12112Orientation.signs 10 0x8692863292718296729692867683918386328132)) = box12112_16_gram137_run0 := by decide +kernel

private theorem box12112_16_gram137_run : box12112_16_gram136_left.bind (run row12112Orientation.signs 10 0x8692863292718296729692867683918386328132) = box12112_16_gram137_run0 :=
  box12112_16_gram137_run0_eq

def box12112_16_gram137 : Tree 12 := .close 10 0x8692863292718296729692867683918386328132
private theorem box12112_16_gram137_checked : box12112_16_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram137_run (by decide +kernel)

private theorem box12112_16_gram138_run : box12112_16_gram136_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram136_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram136_right

private def box12112_16_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram136_right 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram138_left : Option (Grid 12) := box12112_16_gram138_leftRows.map Grid.ofRows
private theorem box12112_16_gram138_left_eq : splitChild? row12112Orientation.signs box12112_16_gram136_right 0 0 2 3 (63865195054313) false = box12112_16_gram138_left := by decide +kernel

private def box12112_16_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram136_right 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram138_right : Option (Grid 12) := box12112_16_gram138_rightRows.map Grid.ofRows
private theorem box12112_16_gram138_right_eq : splitChild? row12112Orientation.signs box12112_16_gram136_right 0 0 2 3 (63865195054313) true = box12112_16_gram138_right := by decide +kernel

private def box12112_16_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram138_left.bind (run row12112Orientation.signs 5 0x81528632513292712130))).map Grid.toRows)
private def box12112_16_gram139_run0 : Option (Grid 12) := box12112_16_gram139_run0Rows.map Grid.ofRows
private theorem box12112_16_gram139_run0_eq : (box12112_16_gram138_left.bind (run row12112Orientation.signs 5 0x81528632513292712130)) = box12112_16_gram139_run0 := by decide +kernel

private theorem box12112_16_gram139_run : box12112_16_gram138_left.bind (run row12112Orientation.signs 5 0x81528632513292712130) = box12112_16_gram139_run0 :=
  box12112_16_gram139_run0_eq

private def box12112_16_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram139_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram139_left : Option (Grid 12) := box12112_16_gram139_leftRows.map Grid.ofRows
private theorem box12112_16_gram139_left_eq : splitChild? row12112Orientation.signs box12112_16_gram139_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram139_left := by decide +kernel

private def box12112_16_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram139_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram139_right : Option (Grid 12) := box12112_16_gram139_rightRows.map Grid.ofRows
private theorem box12112_16_gram139_right_eq : splitChild? row12112Orientation.signs box12112_16_gram139_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram139_right := by decide +kernel

private def box12112_16_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram139_left.bind (run row12112Orientation.signs 7 0x8296928595639562926386326532))).map Grid.toRows)
private def box12112_16_gram140_run0 : Option (Grid 12) := box12112_16_gram140_run0Rows.map Grid.ofRows
private theorem box12112_16_gram140_run0_eq : (box12112_16_gram139_left.bind (run row12112Orientation.signs 7 0x8296928595639562926386326532)) = box12112_16_gram140_run0 := by decide +kernel

private theorem box12112_16_gram140_run : box12112_16_gram139_left.bind (run row12112Orientation.signs 7 0x8296928595639562926386326532) = box12112_16_gram140_run0 :=
  box12112_16_gram140_run0_eq

def box12112_16_gram140 : Tree 12 := .close 7 0x8296928595639562926386326532
private theorem box12112_16_gram140_checked : box12112_16_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram140_run (by decide +kernel)

private def box12112_16_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram139_right.bind (run row12112Orientation.signs 7 0x7063768386739062653261326032))).map Grid.toRows)
private def box12112_16_gram141_run0 : Option (Grid 12) := box12112_16_gram141_run0Rows.map Grid.ofRows
private theorem box12112_16_gram141_run0_eq : (box12112_16_gram139_right.bind (run row12112Orientation.signs 7 0x7063768386739062653261326032)) = box12112_16_gram141_run0 := by decide +kernel

private theorem box12112_16_gram141_run : box12112_16_gram139_right.bind (run row12112Orientation.signs 7 0x7063768386739062653261326032) = box12112_16_gram141_run0 :=
  box12112_16_gram141_run0_eq

private def box12112_16_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram141_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram141_left : Option (Grid 12) := box12112_16_gram141_leftRows.map Grid.ofRows
private theorem box12112_16_gram141_left_eq : splitChild? row12112Orientation.signs box12112_16_gram141_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram141_left := by decide +kernel

private def box12112_16_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram141_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram141_right : Option (Grid 12) := box12112_16_gram141_rightRows.map Grid.ofRows
private theorem box12112_16_gram141_right_eq : splitChild? row12112Orientation.signs box12112_16_gram141_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram141_right := by decide +kernel

private def box12112_16_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram141_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132))).map Grid.toRows)
private def box12112_16_gram142_run0 : Option (Grid 12) := box12112_16_gram142_run0Rows.map Grid.ofRows
private theorem box12112_16_gram142_run0_eq : (box12112_16_gram141_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132)) = box12112_16_gram142_run0 := by decide +kernel

private theorem box12112_16_gram142_run : box12112_16_gram141_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132) = box12112_16_gram142_run0 :=
  box12112_16_gram142_run0_eq

def box12112_16_gram142 : Tree 12 := .close 7 0x8296928692717283918386328132
private theorem box12112_16_gram142_checked : box12112_16_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram142_run (by decide +kernel)

private def box12112_16_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram141_right.bind (run row12112Orientation.signs 32 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398819692869086a19491839563b26386929582b3729562936290527132803250329271907161989286b276b1657683728371838063958265825382918286328132))).map Grid.toRows)
private def box12112_16_gram143_run0 : Option (Grid 12) := box12112_16_gram143_run0Rows.map Grid.ofRows
private theorem box12112_16_gram143_run0_eq : (box12112_16_gram141_right.bind (run row12112Orientation.signs 32 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398819692869086a19491839563b26386929582b3729562936290527132803250329271907161989286b276b1657683728371838063958265825382918286328132)) = box12112_16_gram143_run0 := by decide +kernel

private def box12112_16_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram143_run0.bind (run row12112Orientation.signs 18 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398))).map Grid.toRows)
private def box12112_16_gram143_run32 : Option (Grid 12) := box12112_16_gram143_run32Rows.map Grid.ofRows
private theorem box12112_16_gram143_run32_eq : (box12112_16_gram143_run0.bind (run row12112Orientation.signs 18 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398)) = box12112_16_gram143_run32 := by decide +kernel

private theorem box12112_16_gram143_run : box12112_16_gram141_right.bind (run row12112Orientation.signs 50 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398819692869086a19491839563b26386929582b3729562936290527132803250329271907161989286b276b1657683728371838063958265825382918286328132) = box12112_16_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398819692869086a19491839563b26386929582b3729562936290527132803250329271907161989286b276b1657683728371838063958265825382918286328132 box12112_16_gram143_run0_eq (box12112_16_gram143_run32_eq)

def box12112_16_gram143 : Tree 12 := .close 50 0x61b771b6b176b1a5619476836483b56386926582b372b132513284914391927186905398819692869086a19491839563b26386929582b3729562936290527132803250329271907161989286b276b1657683728371838063958265825382918286328132
private theorem box12112_16_gram143_checked : box12112_16_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram143_run (by decide +kernel)

def box12112_16_gram141 : Tree 12 := .split 7 0x7063768386739062653261326032 2 8 (-126123127244602) box12112_16_gram142 box12112_16_gram143
private theorem box12112_16_gram141_checked : box12112_16_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram141_run box12112_16_gram141_left_eq box12112_16_gram141_right_eq box12112_16_gram142_checked box12112_16_gram143_checked

def box12112_16_gram139 : Tree 12 := .split 5 0x81528632513292712130 3 6 (-43758637837139) box12112_16_gram140 box12112_16_gram141
private theorem box12112_16_gram139_checked : box12112_16_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram139_run box12112_16_gram139_left_eq box12112_16_gram139_right_eq box12112_16_gram140_checked box12112_16_gram141_checked

private def box12112_16_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram138_right.bind (run row12112Orientation.signs 10 0x9862865265988296928695628632653292712130))).map Grid.toRows)
private def box12112_16_gram144_run0 : Option (Grid 12) := box12112_16_gram144_run0Rows.map Grid.ofRows
private theorem box12112_16_gram144_run0_eq : (box12112_16_gram138_right.bind (run row12112Orientation.signs 10 0x9862865265988296928695628632653292712130)) = box12112_16_gram144_run0 := by decide +kernel

private theorem box12112_16_gram144_run : box12112_16_gram138_right.bind (run row12112Orientation.signs 10 0x9862865265988296928695628632653292712130) = box12112_16_gram144_run0 :=
  box12112_16_gram144_run0_eq

def box12112_16_gram144 : Tree 12 := .close 10 0x9862865265988296928695628632653292712130
private theorem box12112_16_gram144_checked : box12112_16_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram144_run (by decide +kernel)

def box12112_16_gram138 : Tree 12 := .split 0 0x0 2 3 (63865195054313) box12112_16_gram139 box12112_16_gram144
private theorem box12112_16_gram138_checked : box12112_16_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram138_run box12112_16_gram138_left_eq box12112_16_gram138_right_eq box12112_16_gram139_checked box12112_16_gram144_checked

def box12112_16_gram136 : Tree 12 := .split 7 0x5120867372635063936265326032 2 8 (-137666693116436) box12112_16_gram137 box12112_16_gram138
private theorem box12112_16_gram136_checked : box12112_16_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram136_run box12112_16_gram136_left_eq box12112_16_gram136_right_eq box12112_16_gram137_checked box12112_16_gram138_checked

def box12112_16_gram134 : Tree 12 := .split 6 0x927191726120728372632130 3 6 (-55696100988785) box12112_16_gram135 box12112_16_gram136
private theorem box12112_16_gram134_checked : box12112_16_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram134_run box12112_16_gram134_left_eq box12112_16_gram134_right_eq box12112_16_gram135_checked box12112_16_gram136_checked

def box12112_16_gram88 : Tree 12 := .split 0 0x0 2 3 (49987141502239) box12112_16_gram89 box12112_16_gram134
theorem box12112_16_gram88_checked : box12112_16_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram72_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram88_run box12112_16_gram88_left_eq box12112_16_gram88_right_eq box12112_16_gram89_checked box12112_16_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
