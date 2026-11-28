module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram93_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_21_gram94_run0 : Option (Grid 12) := box12112_21_gram94_run0Rows.map Grid.ofRows
private theorem box12112_21_gram94_run0_eq : (box12112_21_gram93_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_21_gram94_run0 := by decide +kernel

private theorem box12112_21_gram94_run : box12112_21_gram93_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_21_gram94_run0 :=
  box12112_21_gram94_run0_eq

private def box12112_21_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram94_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram94_left : Option (Grid 12) := box12112_21_gram94_leftRows.map Grid.ofRows
private theorem box12112_21_gram94_left_eq : splitChild? row12112Orientation.signs box12112_21_gram94_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram94_left := by decide +kernel

private def box12112_21_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram94_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram94_right : Option (Grid 12) := box12112_21_gram94_rightRows.map Grid.ofRows
private theorem box12112_21_gram94_right_eq : splitChild? row12112Orientation.signs box12112_21_gram94_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram94_right := by decide +kernel

private def box12112_21_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram94_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram95_run0 : Option (Grid 12) := box12112_21_gram95_run0Rows.map Grid.ofRows
private theorem box12112_21_gram95_run0_eq : (box12112_21_gram94_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram95_run0 := by decide +kernel

private theorem box12112_21_gram95_run : box12112_21_gram94_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram95_run0 :=
  box12112_21_gram95_run0_eq

private def box12112_21_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram95_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram95_left : Option (Grid 12) := box12112_21_gram95_leftRows.map Grid.ofRows
private theorem box12112_21_gram95_left_eq : splitChild? row12112Orientation.signs box12112_21_gram95_run0 0 0 2 3 (38160245881322) false = box12112_21_gram95_left := by decide +kernel

private def box12112_21_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram95_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram95_right : Option (Grid 12) := box12112_21_gram95_rightRows.map Grid.ofRows
private theorem box12112_21_gram95_right_eq : splitChild? row12112Orientation.signs box12112_21_gram95_run0 0 0 2 3 (38160245881322) true = box12112_21_gram95_right := by decide +kernel

private def box12112_21_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram95_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_21_gram96_run0 : Option (Grid 12) := box12112_21_gram96_run0Rows.map Grid.ofRows
private theorem box12112_21_gram96_run0_eq : (box12112_21_gram95_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_21_gram96_run0 := by decide +kernel

private theorem box12112_21_gram96_run : box12112_21_gram95_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_21_gram96_run0 :=
  box12112_21_gram96_run0_eq

private def box12112_21_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram96_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram96_left : Option (Grid 12) := box12112_21_gram96_leftRows.map Grid.ofRows
private theorem box12112_21_gram96_left_eq : splitChild? row12112Orientation.signs box12112_21_gram96_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram96_left := by decide +kernel

private def box12112_21_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram96_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram96_right : Option (Grid 12) := box12112_21_gram96_rightRows.map Grid.ofRows
private theorem box12112_21_gram96_right_eq : splitChild? row12112Orientation.signs box12112_21_gram96_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram96_right := by decide +kernel

private def box12112_21_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram96_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632))).map Grid.toRows)
private def box12112_21_gram97_run0 : Option (Grid 12) := box12112_21_gram97_run0Rows.map Grid.ofRows
private theorem box12112_21_gram97_run0_eq : (box12112_21_gram96_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632)) = box12112_21_gram97_run0 := by decide +kernel

private theorem box12112_21_gram97_run : box12112_21_gram96_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632) = box12112_21_gram97_run0 :=
  box12112_21_gram97_run0_eq

def box12112_21_gram97 : Tree 12 := .close 9 0x329692639362927192769286768372638632
private theorem box12112_21_gram97_checked : box12112_21_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram96_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram97_run (by decide +kernel)

private def box12112_21_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram96_right.bind (run row12112Orientation.signs 3 0x928686736532))).map Grid.toRows)
private def box12112_21_gram98_run0 : Option (Grid 12) := box12112_21_gram98_run0Rows.map Grid.ofRows
private theorem box12112_21_gram98_run0_eq : (box12112_21_gram96_right.bind (run row12112Orientation.signs 3 0x928686736532)) = box12112_21_gram98_run0 := by decide +kernel

private theorem box12112_21_gram98_run : box12112_21_gram96_right.bind (run row12112Orientation.signs 3 0x928686736532) = box12112_21_gram98_run0 :=
  box12112_21_gram98_run0_eq

private def box12112_21_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram98_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram98_left : Option (Grid 12) := box12112_21_gram98_leftRows.map Grid.ofRows
private theorem box12112_21_gram98_left_eq : splitChild? row12112Orientation.signs box12112_21_gram98_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram98_left := by decide +kernel

private def box12112_21_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram98_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram98_right : Option (Grid 12) := box12112_21_gram98_rightRows.map Grid.ofRows
private theorem box12112_21_gram98_right_eq : splitChild? row12112Orientation.signs box12112_21_gram98_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram98_right := by decide +kernel

private def box12112_21_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram98_left.bind (run row12112Orientation.signs 14 0x32969265659395639271539695829172936292719276768372838632))).map Grid.toRows)
private def box12112_21_gram99_run0 : Option (Grid 12) := box12112_21_gram99_run0Rows.map Grid.ofRows
private theorem box12112_21_gram99_run0_eq : (box12112_21_gram98_left.bind (run row12112Orientation.signs 14 0x32969265659395639271539695829172936292719276768372838632)) = box12112_21_gram99_run0 := by decide +kernel

private theorem box12112_21_gram99_run : box12112_21_gram98_left.bind (run row12112Orientation.signs 14 0x32969265659395639271539695829172936292719276768372838632) = box12112_21_gram99_run0 :=
  box12112_21_gram99_run0_eq

def box12112_21_gram99 : Tree 12 := .close 14 0x32969265659395639271539695829172936292719276768372838632
private theorem box12112_21_gram99_checked : box12112_21_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram99_run (by decide +kernel)

private def box12112_21_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram98_right.bind (run row12112Orientation.signs 13 0x5396659395829276936595826532927192867683728353828632))).map Grid.toRows)
private def box12112_21_gram100_run0 : Option (Grid 12) := box12112_21_gram100_run0Rows.map Grid.ofRows
private theorem box12112_21_gram100_run0_eq : (box12112_21_gram98_right.bind (run row12112Orientation.signs 13 0x5396659395829276936595826532927192867683728353828632)) = box12112_21_gram100_run0 := by decide +kernel

private theorem box12112_21_gram100_run : box12112_21_gram98_right.bind (run row12112Orientation.signs 13 0x5396659395829276936595826532927192867683728353828632) = box12112_21_gram100_run0 :=
  box12112_21_gram100_run0_eq

def box12112_21_gram100 : Tree 12 := .close 13 0x5396659395829276936595826532927192867683728353828632
private theorem box12112_21_gram100_checked : box12112_21_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram100_run (by decide +kernel)

def box12112_21_gram98 : Tree 12 := .split 3 0x928686736532 2 8 (-150695091889020) box12112_21_gram99 box12112_21_gram100
private theorem box12112_21_gram98_checked : box12112_21_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram98_run box12112_21_gram98_left_eq box12112_21_gram98_right_eq box12112_21_gram99_checked box12112_21_gram100_checked

def box12112_21_gram96 : Tree 12 := .split 2 0x86322130 3 6 (-65053678884214) box12112_21_gram97 box12112_21_gram98
private theorem box12112_21_gram96_checked : box12112_21_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram95_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram96_run box12112_21_gram96_left_eq box12112_21_gram96_right_eq box12112_21_gram97_checked box12112_21_gram98_checked

private def box12112_21_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram95_right.bind (run row12112Orientation.signs 19 0x6593956365929582956293629271829672969286768391837263936286326532813292712130))).map Grid.toRows)
private def box12112_21_gram101_run0 : Option (Grid 12) := box12112_21_gram101_run0Rows.map Grid.ofRows
private theorem box12112_21_gram101_run0_eq : (box12112_21_gram95_right.bind (run row12112Orientation.signs 19 0x6593956365929582956293629271829672969286768391837263936286326532813292712130)) = box12112_21_gram101_run0 := by decide +kernel

private theorem box12112_21_gram101_run : box12112_21_gram95_right.bind (run row12112Orientation.signs 19 0x6593956365929582956293629271829672969286768391837263936286326532813292712130) = box12112_21_gram101_run0 :=
  box12112_21_gram101_run0_eq

def box12112_21_gram101 : Tree 12 := .close 19 0x6593956365929582956293629271829672969286768391837263936286326532813292712130
private theorem box12112_21_gram101_checked : box12112_21_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram95_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram101_run (by decide +kernel)

def box12112_21_gram95 : Tree 12 := .split 1 0x7283 2 3 (38160245881322) box12112_21_gram96 box12112_21_gram101
private theorem box12112_21_gram95_checked : box12112_21_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram94_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram95_run box12112_21_gram95_left_eq box12112_21_gram95_right_eq box12112_21_gram96_checked box12112_21_gram101_checked

private theorem box12112_21_gram102_run : box12112_21_gram94_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram94_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram94_right

private def box12112_21_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram94_right 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram102_left : Option (Grid 12) := box12112_21_gram102_leftRows.map Grid.ofRows
private theorem box12112_21_gram102_left_eq : splitChild? row12112Orientation.signs box12112_21_gram94_right 0 0 2 3 (38160245881322) false = box12112_21_gram102_left := by decide +kernel

private def box12112_21_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram94_right 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram102_right : Option (Grid 12) := box12112_21_gram102_rightRows.map Grid.ofRows
private theorem box12112_21_gram102_right_eq : splitChild? row12112Orientation.signs box12112_21_gram94_right 0 0 2 3 (38160245881322) true = box12112_21_gram102_right := by decide +kernel

private def box12112_21_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram102_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram103_run0 : Option (Grid 12) := box12112_21_gram103_run0Rows.map Grid.ofRows
private theorem box12112_21_gram103_run0_eq : (box12112_21_gram102_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram103_run0 := by decide +kernel

private theorem box12112_21_gram103_run : box12112_21_gram102_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram103_run0 :=
  box12112_21_gram103_run0_eq

private def box12112_21_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram103_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram103_left : Option (Grid 12) := box12112_21_gram103_leftRows.map Grid.ofRows
private theorem box12112_21_gram103_left_eq : splitChild? row12112Orientation.signs box12112_21_gram103_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram103_left := by decide +kernel

private def box12112_21_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram103_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram103_right : Option (Grid 12) := box12112_21_gram103_rightRows.map Grid.ofRows
private theorem box12112_21_gram103_right_eq : splitChild? row12112Orientation.signs box12112_21_gram103_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram103_right := by decide +kernel

private def box12112_21_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram103_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_21_gram104_run0 : Option (Grid 12) := box12112_21_gram104_run0Rows.map Grid.ofRows
private theorem box12112_21_gram104_run0_eq : (box12112_21_gram103_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_21_gram104_run0 := by decide +kernel

private theorem box12112_21_gram104_run : box12112_21_gram103_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_21_gram104_run0 :=
  box12112_21_gram104_run0_eq

private def box12112_21_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram104_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram104_left : Option (Grid 12) := box12112_21_gram104_leftRows.map Grid.ofRows
private theorem box12112_21_gram104_left_eq : splitChild? row12112Orientation.signs box12112_21_gram104_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram104_left := by decide +kernel

private def box12112_21_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram104_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram104_right : Option (Grid 12) := box12112_21_gram104_rightRows.map Grid.ofRows
private theorem box12112_21_gram104_right_eq : splitChild? row12112Orientation.signs box12112_21_gram104_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram104_right := by decide +kernel

private def box12112_21_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram104_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_21_gram105_run0 : Option (Grid 12) := box12112_21_gram105_run0Rows.map Grid.ofRows
private theorem box12112_21_gram105_run0_eq : (box12112_21_gram104_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_21_gram105_run0 := by decide +kernel

private theorem box12112_21_gram105_run : box12112_21_gram104_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_21_gram105_run0 :=
  box12112_21_gram105_run0_eq

def box12112_21_gram105 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_21_gram105_checked : box12112_21_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram105_run (by decide +kernel)

private def box12112_21_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram104_right.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632))).map Grid.toRows)
private def box12112_21_gram106_run0 : Option (Grid 12) := box12112_21_gram106_run0Rows.map Grid.ofRows
private theorem box12112_21_gram106_run0_eq : (box12112_21_gram104_right.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632)) = box12112_21_gram106_run0 := by decide +kernel

private theorem box12112_21_gram106_run : box12112_21_gram104_right.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632) = box12112_21_gram106_run0 :=
  box12112_21_gram106_run0_eq

def box12112_21_gram106 : Tree 12 := .close 8 0x92869276928576839563658253828632
private theorem box12112_21_gram106_checked : box12112_21_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram106_run (by decide +kernel)

def box12112_21_gram104 : Tree 12 := .split 2 0x92868632 2 8 (-127832457398718) box12112_21_gram105 box12112_21_gram106
private theorem box12112_21_gram104_checked : box12112_21_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram104_run box12112_21_gram104_left_eq box12112_21_gram104_right_eq box12112_21_gram105_checked box12112_21_gram106_checked

private def box12112_21_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram103_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3729365b263b3729586b276768386326532))).map Grid.toRows)
private def box12112_21_gram107_run0 : Option (Grid 12) := box12112_21_gram107_run0Rows.map Grid.ofRows
private theorem box12112_21_gram107_run0_eq : (box12112_21_gram103_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3729365b263b3729586b276768386326532)) = box12112_21_gram107_run0 := by decide +kernel

private theorem box12112_21_gram107_run : box12112_21_gram103_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3729365b263b3729586b276768386326532) = box12112_21_gram107_run0 :=
  box12112_21_gram107_run0_eq

private def box12112_21_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram107_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram107_left : Option (Grid 12) := box12112_21_gram107_leftRows.map Grid.ofRows
private theorem box12112_21_gram107_left_eq : splitChild? row12112Orientation.signs box12112_21_gram107_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram107_left := by decide +kernel

private def box12112_21_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram107_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram107_right : Option (Grid 12) := box12112_21_gram107_rightRows.map Grid.ofRows
private theorem box12112_21_gram107_right_eq : splitChild? row12112Orientation.signs box12112_21_gram107_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram107_right := by decide +kernel

private def box12112_21_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram107_left.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632))).map Grid.toRows)
private def box12112_21_gram108_run0 : Option (Grid 12) := box12112_21_gram108_run0Rows.map Grid.ofRows
private theorem box12112_21_gram108_run0_eq : (box12112_21_gram107_left.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632)) = box12112_21_gram108_run0 := by decide +kernel

private theorem box12112_21_gram108_run : box12112_21_gram107_left.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632) = box12112_21_gram108_run0 :=
  box12112_21_gram108_run0_eq

def box12112_21_gram108 : Tree 12 := .close 8 0x92869276928576839563658253828632
private theorem box12112_21_gram108_checked : box12112_21_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram108_run (by decide +kernel)

private def box12112_21_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram107_right.bind (run row12112Orientation.signs 11 0x829692869276928576b37283956365825382b3728632))).map Grid.toRows)
private def box12112_21_gram109_run0 : Option (Grid 12) := box12112_21_gram109_run0Rows.map Grid.ofRows
private theorem box12112_21_gram109_run0_eq : (box12112_21_gram107_right.bind (run row12112Orientation.signs 11 0x829692869276928576b37283956365825382b3728632)) = box12112_21_gram109_run0 := by decide +kernel

private theorem box12112_21_gram109_run : box12112_21_gram107_right.bind (run row12112Orientation.signs 11 0x829692869276928576b37283956365825382b3728632) = box12112_21_gram109_run0 :=
  box12112_21_gram109_run0_eq

def box12112_21_gram109 : Tree 12 := .close 11 0x829692869276928576b37283956365825382b3728632
private theorem box12112_21_gram109_checked : box12112_21_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram109_run (by decide +kernel)

def box12112_21_gram107 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b3729365b263b3729586b276768386326532 2 8 (-127832457398718) box12112_21_gram108 box12112_21_gram109
private theorem box12112_21_gram107_checked : box12112_21_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram107_run box12112_21_gram107_left_eq box12112_21_gram107_right_eq box12112_21_gram108_checked box12112_21_gram109_checked

def box12112_21_gram103 : Tree 12 := .split 1 0x7283 3 6 (-65053678884214) box12112_21_gram104 box12112_21_gram107
private theorem box12112_21_gram103_checked : box12112_21_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram103_run box12112_21_gram103_left_eq box12112_21_gram103_right_eq box12112_21_gram104_checked box12112_21_gram107_checked

private def box12112_21_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram102_right.bind (run row12112Orientation.signs 5 0x92719172728386322130))).map Grid.toRows)
private def box12112_21_gram110_run0 : Option (Grid 12) := box12112_21_gram110_run0Rows.map Grid.ofRows
private theorem box12112_21_gram110_run0_eq : (box12112_21_gram102_right.bind (run row12112Orientation.signs 5 0x92719172728386322130)) = box12112_21_gram110_run0 := by decide +kernel

private theorem box12112_21_gram110_run : box12112_21_gram102_right.bind (run row12112Orientation.signs 5 0x92719172728386322130) = box12112_21_gram110_run0 :=
  box12112_21_gram110_run0_eq

private def box12112_21_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram110_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram110_left : Option (Grid 12) := box12112_21_gram110_leftRows.map Grid.ofRows
private theorem box12112_21_gram110_left_eq : splitChild? row12112Orientation.signs box12112_21_gram110_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram110_left := by decide +kernel

private def box12112_21_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram110_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram110_right : Option (Grid 12) := box12112_21_gram110_rightRows.map Grid.ofRows
private theorem box12112_21_gram110_right_eq : splitChild? row12112Orientation.signs box12112_21_gram110_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram110_right := by decide +kernel

private def box12112_21_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram110_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632))).map Grid.toRows)
private def box12112_21_gram111_run0 : Option (Grid 12) := box12112_21_gram111_run0Rows.map Grid.ofRows
private theorem box12112_21_gram111_run0_eq : (box12112_21_gram110_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632)) = box12112_21_gram111_run0 := by decide +kernel

private theorem box12112_21_gram111_run : box12112_21_gram110_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632) = box12112_21_gram111_run0 :=
  box12112_21_gram111_run0_eq

def box12112_21_gram111 : Tree 12 := .close 6 0x928692767683926393628632
private theorem box12112_21_gram111_checked : box12112_21_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram111_run (by decide +kernel)

private def box12112_21_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram110_right.bind (run row12112Orientation.signs 9 0x928692859563956286328296926393626532))).map Grid.toRows)
private def box12112_21_gram112_run0 : Option (Grid 12) := box12112_21_gram112_run0Rows.map Grid.ofRows
private theorem box12112_21_gram112_run0_eq : (box12112_21_gram110_right.bind (run row12112Orientation.signs 9 0x928692859563956286328296926393626532)) = box12112_21_gram112_run0 := by decide +kernel

private theorem box12112_21_gram112_run : box12112_21_gram110_right.bind (run row12112Orientation.signs 9 0x928692859563956286328296926393626532) = box12112_21_gram112_run0 :=
  box12112_21_gram112_run0_eq

def box12112_21_gram112 : Tree 12 := .close 9 0x928692859563956286328296926393626532
private theorem box12112_21_gram112_checked : box12112_21_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram112_run (by decide +kernel)

def box12112_21_gram110 : Tree 12 := .split 5 0x92719172728386322130 3 6 (-65053678884214) box12112_21_gram111 box12112_21_gram112
private theorem box12112_21_gram110_checked : box12112_21_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram110_run box12112_21_gram110_left_eq box12112_21_gram110_right_eq box12112_21_gram111_checked box12112_21_gram112_checked

def box12112_21_gram102 : Tree 12 := .split 0 0x0 2 3 (38160245881322) box12112_21_gram103 box12112_21_gram110
private theorem box12112_21_gram102_checked : box12112_21_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram102_run box12112_21_gram102_left_eq box12112_21_gram102_right_eq box12112_21_gram103_checked box12112_21_gram110_checked

def box12112_21_gram94 : Tree 12 := .split 2 0x86737263 2 8 (-139263774643869) box12112_21_gram95 box12112_21_gram102
theorem box12112_21_gram94_checked : box12112_21_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram94_run box12112_21_gram94_left_eq box12112_21_gram94_right_eq box12112_21_gram95_checked box12112_21_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
