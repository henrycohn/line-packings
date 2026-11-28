module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_24_gram120_run : box12112_24_gram119_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram119_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram119_left

private def box12112_24_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram119_left 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram120_left : Option (Grid 12) := box12112_24_gram120_leftRows.map Grid.ofRows
private theorem box12112_24_gram120_left_eq : splitChild? row12112Orientation.signs box12112_24_gram119_left 0 0 2 3 (39387517609917) false = box12112_24_gram120_left := by decide +kernel

private def box12112_24_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram119_left 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram120_right : Option (Grid 12) := box12112_24_gram120_rightRows.map Grid.ofRows
private theorem box12112_24_gram120_right_eq : splitChild? row12112Orientation.signs box12112_24_gram119_left 0 0 2 3 (39387517609917) true = box12112_24_gram120_right := by decide +kernel

private theorem box12112_24_gram121_run : box12112_24_gram120_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram120_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram120_left

private def box12112_24_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram120_left 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram121_left : Option (Grid 12) := box12112_24_gram121_leftRows.map Grid.ofRows
private theorem box12112_24_gram121_left_eq : splitChild? row12112Orientation.signs box12112_24_gram120_left 0 0 3 6 (-39844379883108) false = box12112_24_gram121_left := by decide +kernel

private def box12112_24_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram120_left 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram121_right : Option (Grid 12) := box12112_24_gram121_rightRows.map Grid.ofRows
private theorem box12112_24_gram121_right_eq : splitChild? row12112Orientation.signs box12112_24_gram120_left 0 0 3 6 (-39844379883108) true = box12112_24_gram121_right := by decide +kernel

private def box12112_24_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram121_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_24_gram122_run0 : Option (Grid 12) := box12112_24_gram122_run0Rows.map Grid.ofRows
private theorem box12112_24_gram122_run0_eq : (box12112_24_gram121_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_24_gram122_run0 := by decide +kernel

private theorem box12112_24_gram122_run : box12112_24_gram121_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_24_gram122_run0 :=
  box12112_24_gram122_run0_eq

private def box12112_24_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram122_run0 0 0 2 8 (-150642092792481) false).map Grid.toRows)
private def box12112_24_gram122_left : Option (Grid 12) := box12112_24_gram122_leftRows.map Grid.ofRows
private theorem box12112_24_gram122_left_eq : splitChild? row12112Orientation.signs box12112_24_gram122_run0 0 0 2 8 (-150642092792481) false = box12112_24_gram122_left := by decide +kernel

private def box12112_24_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram122_run0 0 0 2 8 (-150642092792481) true).map Grid.toRows)
private def box12112_24_gram122_right : Option (Grid 12) := box12112_24_gram122_rightRows.map Grid.ofRows
private theorem box12112_24_gram122_right_eq : splitChild? row12112Orientation.signs box12112_24_gram122_run0 0 0 2 8 (-150642092792481) true = box12112_24_gram122_right := by decide +kernel

private def box12112_24_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram122_left.bind (run row12112Orientation.signs 6 0x728591727532928672838632))).map Grid.toRows)
private def box12112_24_gram123_run0 : Option (Grid 12) := box12112_24_gram123_run0Rows.map Grid.ofRows
private theorem box12112_24_gram123_run0_eq : (box12112_24_gram122_left.bind (run row12112Orientation.signs 6 0x728591727532928672838632)) = box12112_24_gram123_run0 := by decide +kernel

private theorem box12112_24_gram123_run : box12112_24_gram122_left.bind (run row12112Orientation.signs 6 0x728591727532928672838632) = box12112_24_gram123_run0 :=
  box12112_24_gram123_run0_eq

private def box12112_24_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram123_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram123_left : Option (Grid 12) := box12112_24_gram123_leftRows.map Grid.ofRows
private theorem box12112_24_gram123_left_eq : splitChild? row12112Orientation.signs box12112_24_gram123_run0 0 0 2 3 (32987839547187) false = box12112_24_gram123_left := by decide +kernel

private def box12112_24_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram123_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram123_right : Option (Grid 12) := box12112_24_gram123_rightRows.map Grid.ofRows
private theorem box12112_24_gram123_right_eq : splitChild? row12112Orientation.signs box12112_24_gram123_run0 0 0 2 3 (32987839547187) true = box12112_24_gram123_right := by decide +kernel

private def box12112_24_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram123_left.bind (run row12112Orientation.signs 9 0x936595829271927676327132728365322130))).map Grid.toRows)
private def box12112_24_gram124_run0 : Option (Grid 12) := box12112_24_gram124_run0Rows.map Grid.ofRows
private theorem box12112_24_gram124_run0_eq : (box12112_24_gram123_left.bind (run row12112Orientation.signs 9 0x936595829271927676327132728365322130)) = box12112_24_gram124_run0 := by decide +kernel

private theorem box12112_24_gram124_run : box12112_24_gram123_left.bind (run row12112Orientation.signs 9 0x936595829271927676327132728365322130) = box12112_24_gram124_run0 :=
  box12112_24_gram124_run0_eq

private def box12112_24_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram124_run0 0 0 3 6 (-45755099213067) false).map Grid.toRows)
private def box12112_24_gram124_left : Option (Grid 12) := box12112_24_gram124_leftRows.map Grid.ofRows
private theorem box12112_24_gram124_left_eq : splitChild? row12112Orientation.signs box12112_24_gram124_run0 0 0 3 6 (-45755099213067) false = box12112_24_gram124_left := by decide +kernel

private def box12112_24_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram124_run0 0 0 3 6 (-45755099213067) true).map Grid.toRows)
private def box12112_24_gram124_right : Option (Grid 12) := box12112_24_gram124_rightRows.map Grid.ofRows
private theorem box12112_24_gram124_right_eq : splitChild? row12112Orientation.signs box12112_24_gram124_run0 0 0 3 6 (-45755099213067) true = box12112_24_gram124_right := by decide +kernel

private def box12112_24_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram124_left.bind (run row12112Orientation.signs 10 0x6321213061973296928691768693768386326132))).map Grid.toRows)
private def box12112_24_gram125_run0 : Option (Grid 12) := box12112_24_gram125_run0Rows.map Grid.ofRows
private theorem box12112_24_gram125_run0_eq : (box12112_24_gram124_left.bind (run row12112Orientation.signs 10 0x6321213061973296928691768693768386326132)) = box12112_24_gram125_run0 := by decide +kernel

private theorem box12112_24_gram125_run : box12112_24_gram124_left.bind (run row12112Orientation.signs 10 0x6321213061973296928691768693768386326132) = box12112_24_gram125_run0 :=
  box12112_24_gram125_run0_eq

def box12112_24_gram125 : Tree 12 := .close 10 0x6321213061973296928691768693768386326132
private theorem box12112_24_gram125_checked : box12112_24_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram125_run (by decide +kernel)

private def box12112_24_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram124_right.bind (run row12112Orientation.signs 20 0x31929172936271329271972172982197978392639286917686939365958292868632865265326132))).map Grid.toRows)
private def box12112_24_gram126_run0 : Option (Grid 12) := box12112_24_gram126_run0Rows.map Grid.ofRows
private theorem box12112_24_gram126_run0_eq : (box12112_24_gram124_right.bind (run row12112Orientation.signs 20 0x31929172936271329271972172982197978392639286917686939365958292868632865265326132)) = box12112_24_gram126_run0 := by decide +kernel

private theorem box12112_24_gram126_run : box12112_24_gram124_right.bind (run row12112Orientation.signs 20 0x31929172936271329271972172982197978392639286917686939365958292868632865265326132) = box12112_24_gram126_run0 :=
  box12112_24_gram126_run0_eq

def box12112_24_gram126 : Tree 12 := .close 20 0x31929172936271329271972172982197978392639286917686939365958292868632865265326132
private theorem box12112_24_gram126_checked : box12112_24_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram126_run (by decide +kernel)

def box12112_24_gram124 : Tree 12 := .split 9 0x936595829271927676327132728365322130 3 6 (-45755099213067) box12112_24_gram125 box12112_24_gram126
private theorem box12112_24_gram124_checked : box12112_24_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram124_run box12112_24_gram124_left_eq box12112_24_gram124_right_eq box12112_24_gram125_checked box12112_24_gram126_checked

private def box12112_24_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram123_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_24_gram127_run0 : Option (Grid 12) := box12112_24_gram127_run0Rows.map Grid.ofRows
private theorem box12112_24_gram127_run0_eq : (box12112_24_gram123_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_24_gram127_run0 := by decide +kernel

private theorem box12112_24_gram127_run : box12112_24_gram123_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_24_gram127_run0 :=
  box12112_24_gram127_run0_eq

def box12112_24_gram127 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_24_gram127_checked : box12112_24_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram123_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram127_run (by decide +kernel)

def box12112_24_gram123 : Tree 12 := .split 6 0x728591727532928672838632 2 3 (32987839547187) box12112_24_gram124 box12112_24_gram127
private theorem box12112_24_gram123_checked : box12112_24_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram122_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram123_run box12112_24_gram123_left_eq box12112_24_gram123_right_eq box12112_24_gram124_checked box12112_24_gram127_checked

private def box12112_24_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram122_right.bind (run row12112Orientation.signs 8 0x93659582917265327132928672838632))).map Grid.toRows)
private def box12112_24_gram128_run0 : Option (Grid 12) := box12112_24_gram128_run0Rows.map Grid.ofRows
private theorem box12112_24_gram128_run0_eq : (box12112_24_gram122_right.bind (run row12112Orientation.signs 8 0x93659582917265327132928672838632)) = box12112_24_gram128_run0 := by decide +kernel

private theorem box12112_24_gram128_run : box12112_24_gram122_right.bind (run row12112Orientation.signs 8 0x93659582917265327132928672838632) = box12112_24_gram128_run0 :=
  box12112_24_gram128_run0_eq

private def box12112_24_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram128_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram128_left : Option (Grid 12) := box12112_24_gram128_leftRows.map Grid.ofRows
private theorem box12112_24_gram128_left_eq : splitChild? row12112Orientation.signs box12112_24_gram128_run0 0 0 2 3 (32987839547187) false = box12112_24_gram128_left := by decide +kernel

private def box12112_24_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram128_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram128_right : Option (Grid 12) := box12112_24_gram128_rightRows.map Grid.ofRows
private theorem box12112_24_gram128_right_eq : splitChild? row12112Orientation.signs box12112_24_gram128_run0 0 0 2 3 (32987839547187) true = box12112_24_gram128_right := by decide +kernel

private def box12112_24_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram128_left.bind (run row12112Orientation.signs 7 0x9862863282969263928392712130))).map Grid.toRows)
private def box12112_24_gram129_run0 : Option (Grid 12) := box12112_24_gram129_run0Rows.map Grid.ofRows
private theorem box12112_24_gram129_run0_eq : (box12112_24_gram128_left.bind (run row12112Orientation.signs 7 0x9862863282969263928392712130)) = box12112_24_gram129_run0 := by decide +kernel

private theorem box12112_24_gram129_run : box12112_24_gram128_left.bind (run row12112Orientation.signs 7 0x9862863282969263928392712130) = box12112_24_gram129_run0 :=
  box12112_24_gram129_run0_eq

def box12112_24_gram129 : Tree 12 := .close 7 0x9862863282969263928392712130
private theorem box12112_24_gram129_checked : box12112_24_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram129_run (by decide +kernel)

private def box12112_24_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram128_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_24_gram130_run0 : Option (Grid 12) := box12112_24_gram130_run0Rows.map Grid.ofRows
private theorem box12112_24_gram130_run0_eq : (box12112_24_gram128_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_24_gram130_run0 := by decide +kernel

private theorem box12112_24_gram130_run : box12112_24_gram128_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_24_gram130_run0 :=
  box12112_24_gram130_run0_eq

def box12112_24_gram130 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_24_gram130_checked : box12112_24_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram130_run (by decide +kernel)

def box12112_24_gram128 : Tree 12 := .split 8 0x93659582917265327132928672838632 2 3 (32987839547187) box12112_24_gram129 box12112_24_gram130
private theorem box12112_24_gram128_checked : box12112_24_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram128_run box12112_24_gram128_left_eq box12112_24_gram128_right_eq box12112_24_gram129_checked box12112_24_gram130_checked

def box12112_24_gram122 : Tree 12 := .split 2 0x86737263 2 8 (-150642092792481) box12112_24_gram123 box12112_24_gram128
private theorem box12112_24_gram122_checked : box12112_24_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram122_run box12112_24_gram122_left_eq box12112_24_gram122_right_eq box12112_24_gram123_checked box12112_24_gram128_checked

private def box12112_24_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram121_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram131_run0 : Option (Grid 12) := box12112_24_gram131_run0Rows.map Grid.ofRows
private theorem box12112_24_gram131_run0_eq : (box12112_24_gram121_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram131_run0 := by decide +kernel

private theorem box12112_24_gram131_run : box12112_24_gram121_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram131_run0 :=
  box12112_24_gram131_run0_eq

private def box12112_24_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram131_run0 0 0 2 8 (-150642092792481) false).map Grid.toRows)
private def box12112_24_gram131_left : Option (Grid 12) := box12112_24_gram131_leftRows.map Grid.ofRows
private theorem box12112_24_gram131_left_eq : splitChild? row12112Orientation.signs box12112_24_gram131_run0 0 0 2 8 (-150642092792481) false = box12112_24_gram131_left := by decide +kernel

private def box12112_24_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram131_run0 0 0 2 8 (-150642092792481) true).map Grid.toRows)
private def box12112_24_gram131_right : Option (Grid 12) := box12112_24_gram131_rightRows.map Grid.ofRows
private theorem box12112_24_gram131_right_eq : splitChild? row12112Orientation.signs box12112_24_gram131_run0 0 0 2 8 (-150642092792481) true = box12112_24_gram131_right := by decide +kernel

private def box12112_24_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram131_left.bind (run row12112Orientation.signs 2 0x72835082))).map Grid.toRows)
private def box12112_24_gram132_run0 : Option (Grid 12) := box12112_24_gram132_run0Rows.map Grid.ofRows
private theorem box12112_24_gram132_run0_eq : (box12112_24_gram131_left.bind (run row12112Orientation.signs 2 0x72835082)) = box12112_24_gram132_run0 := by decide +kernel

private theorem box12112_24_gram132_run : box12112_24_gram131_left.bind (run row12112Orientation.signs 2 0x72835082) = box12112_24_gram132_run0 :=
  box12112_24_gram132_run0_eq

private def box12112_24_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram132_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram132_left : Option (Grid 12) := box12112_24_gram132_leftRows.map Grid.ofRows
private theorem box12112_24_gram132_left_eq : splitChild? row12112Orientation.signs box12112_24_gram132_run0 0 0 2 3 (32987839547187) false = box12112_24_gram132_left := by decide +kernel

private def box12112_24_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram132_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram132_right : Option (Grid 12) := box12112_24_gram132_rightRows.map Grid.ofRows
private theorem box12112_24_gram132_right_eq : splitChild? row12112Orientation.signs box12112_24_gram132_run0 0 0 2 3 (32987839547187) true = box12112_24_gram132_right := by decide +kernel

private def box12112_24_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram132_left.bind (run row12112Orientation.signs 5 0x71327283865265322130))).map Grid.toRows)
private def box12112_24_gram133_run0 : Option (Grid 12) := box12112_24_gram133_run0Rows.map Grid.ofRows
private theorem box12112_24_gram133_run0_eq : (box12112_24_gram132_left.bind (run row12112Orientation.signs 5 0x71327283865265322130)) = box12112_24_gram133_run0 := by decide +kernel

private theorem box12112_24_gram133_run : box12112_24_gram132_left.bind (run row12112Orientation.signs 5 0x71327283865265322130) = box12112_24_gram133_run0 :=
  box12112_24_gram133_run0_eq

private def box12112_24_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram133_run0 0 0 3 6 (-33933660553149) false).map Grid.toRows)
private def box12112_24_gram133_left : Option (Grid 12) := box12112_24_gram133_leftRows.map Grid.ofRows
private theorem box12112_24_gram133_left_eq : splitChild? row12112Orientation.signs box12112_24_gram133_run0 0 0 3 6 (-33933660553149) false = box12112_24_gram133_left := by decide +kernel

private def box12112_24_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram133_run0 0 0 3 6 (-33933660553149) true).map Grid.toRows)
private def box12112_24_gram133_right : Option (Grid 12) := box12112_24_gram133_rightRows.map Grid.ofRows
private theorem box12112_24_gram133_right_eq : splitChild? row12112Orientation.signs box12112_24_gram133_run0 0 0 3 6 (-33933660553149) true = box12112_24_gram133_right := by decide +kernel

private def box12112_24_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram133_left.bind (run row12112Orientation.signs 23 0xb263b163b3729783b263b3729365b2639582b372b263b3729271b263b372a194b26391729286b376768386326132))).map Grid.toRows)
private def box12112_24_gram134_run0 : Option (Grid 12) := box12112_24_gram134_run0Rows.map Grid.ofRows
private theorem box12112_24_gram134_run0_eq : (box12112_24_gram133_left.bind (run row12112Orientation.signs 23 0xb263b163b3729783b263b3729365b2639582b372b263b3729271b263b372a194b26391729286b376768386326132)) = box12112_24_gram134_run0 := by decide +kernel

private theorem box12112_24_gram134_run : box12112_24_gram133_left.bind (run row12112Orientation.signs 23 0xb263b163b3729783b263b3729365b2639582b372b263b3729271b263b372a194b26391729286b376768386326132) = box12112_24_gram134_run0 :=
  box12112_24_gram134_run0_eq

private def box12112_24_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram134_run0 0 0 2 8 (-156166275469592) false).map Grid.toRows)
private def box12112_24_gram134_left : Option (Grid 12) := box12112_24_gram134_leftRows.map Grid.ofRows
private theorem box12112_24_gram134_left_eq : splitChild? row12112Orientation.signs box12112_24_gram134_run0 0 0 2 8 (-156166275469592) false = box12112_24_gram134_left := by decide +kernel

private def box12112_24_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram134_run0 0 0 2 8 (-156166275469592) true).map Grid.toRows)
private def box12112_24_gram134_right : Option (Grid 12) := box12112_24_gram134_rightRows.map Grid.ofRows
private theorem box12112_24_gram134_right_eq : splitChild? row12112Orientation.signs box12112_24_gram134_run0 0 0 2 8 (-156166275469592) true = box12112_24_gram134_right := by decide +kernel

private def box12112_24_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram134_left.bind (run row12112Orientation.signs 32 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b432439140819271907142519031603142104398619793659783b2638163516321639582b37291726532713270328491619792869176936576837283b2638163958253825082b37286328032))).map Grid.toRows)
private def box12112_24_gram135_run0 : Option (Grid 12) := box12112_24_gram135_run0Rows.map Grid.ofRows
private theorem box12112_24_gram135_run0_eq : (box12112_24_gram134_left.bind (run row12112Orientation.signs 32 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b432439140819271907142519031603142104398619793659783b2638163516321639582b37291726532713270328491619792869176936576837283b2638163958253825082b37286328032)) = box12112_24_gram135_run0 := by decide +kernel

private def box12112_24_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram135_run0.bind (run row12112Orientation.signs 29 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b43243914081927190714251))).map Grid.toRows)
private def box12112_24_gram135_run32 : Option (Grid 12) := box12112_24_gram135_run32Rows.map Grid.ofRows
private theorem box12112_24_gram135_run32_eq : (box12112_24_gram135_run0.bind (run row12112Orientation.signs 29 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b43243914081927190714251)) = box12112_24_gram135_run32 := by decide +kernel

private theorem box12112_24_gram135_run : box12112_24_gram134_left.bind (run row12112Orientation.signs 61 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b432439140819271907142519031603142104398619793659783b2638163516321639582b37291726532713270328491619792869176936576837283b2638163958253825082b37286328032) = box12112_24_gram135_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b432439140819271907142519031603142104398619793659783b2638163516321639582b37291726532713270328491619792869176936576837283b2638163958253825082b37286328032 box12112_24_gram135_run0_eq (box12112_24_gram135_run32_eq)

def box12112_24_gram135 : Tree 12 := .close 61 0x217442b37483426374b243b2b432743242814361425164318490648054ba9065b2638163516321639582b372b532b432439140819271907142519031603142104398619793659783b2638163516321639582b37291726532713270328491619792869176936576837283b2638163958253825082b37286328032
private theorem box12112_24_gram135_checked : box12112_24_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram135_run (by decide +kernel)

private def box12112_24_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram134_right.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5b863b563b16381635163b3726532b13261977283b2635382b372))).map Grid.toRows)
private def box12112_24_gram136_run0 : Option (Grid 12) := box12112_24_gram136_run0Rows.map Grid.ofRows
private theorem box12112_24_gram136_run0_eq : (box12112_24_gram134_right.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5b863b563b16381635163b3726532b13261977283b2635382b372)) = box12112_24_gram136_run0 := by decide +kernel

private theorem box12112_24_gram136_run : box12112_24_gram134_right.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5b863b563b16381635163b3726532b13261977283b2635382b372) = box12112_24_gram136_run0 :=
  box12112_24_gram136_run0_eq

def box12112_24_gram136 : Tree 12 := .close 17 0x51baa1b8a8b5b1a5b863b563b16381635163b3726532b13261977283b2635382b372
private theorem box12112_24_gram136_checked : box12112_24_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram136_run (by decide +kernel)

def box12112_24_gram134 : Tree 12 := .split 23 0xb263b163b3729783b263b3729365b2639582b372b263b3729271b263b372a194b26391729286b376768386326132 2 8 (-156166275469592) box12112_24_gram135 box12112_24_gram136
private theorem box12112_24_gram134_checked : box12112_24_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram134_run box12112_24_gram134_left_eq box12112_24_gram134_right_eq box12112_24_gram135_checked box12112_24_gram136_checked

private def box12112_24_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram133_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372a0519783b263b3729365a194b263b163b372b2639582b37291729271b263a0529286b3765163506286327632653261326032))).map Grid.toRows)
private def box12112_24_gram137_run0 : Option (Grid 12) := box12112_24_gram137_run0Rows.map Grid.ofRows
private theorem box12112_24_gram137_run0_eq : (box12112_24_gram133_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372a0519783b263b3729365a194b263b163b372b2639582b37291729271b263a0529286b3765163506286327632653261326032)) = box12112_24_gram137_run0 := by decide +kernel

private theorem box12112_24_gram137_run : box12112_24_gram133_right.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372a0519783b263b3729365a194b263b163b372b2639582b37291729271b263a0529286b3765163506286327632653261326032) = box12112_24_gram137_run0 :=
  box12112_24_gram137_run0_eq

private def box12112_24_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram137_run0 0 0 2 8 (-156166275469592) false).map Grid.toRows)
private def box12112_24_gram137_left : Option (Grid 12) := box12112_24_gram137_leftRows.map Grid.ofRows
private theorem box12112_24_gram137_left_eq : splitChild? row12112Orientation.signs box12112_24_gram137_run0 0 0 2 8 (-156166275469592) false = box12112_24_gram137_left := by decide +kernel

private def box12112_24_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram137_run0 0 0 2 8 (-156166275469592) true).map Grid.toRows)
private def box12112_24_gram137_right : Option (Grid 12) := box12112_24_gram137_rightRows.map Grid.ofRows
private theorem box12112_24_gram137_right_eq : splitChild? row12112Orientation.signs box12112_24_gram137_run0 0 0 2 8 (-156166275469592) true = box12112_24_gram137_right := by decide +kernel

private def box12112_24_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram137_left.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8a3b7a8b5b1a5a285a194b56381635163b872b3729172b5326532b1327132a051a150a0b86197a8b576837283b2635163b06353825082b372b8328632b5328032))).map Grid.toRows)
private def box12112_24_gram138_run0 : Option (Grid 12) := box12112_24_gram138_run0Rows.map Grid.ofRows
private theorem box12112_24_gram138_run0_eq : (box12112_24_gram137_left.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8a3b7a8b5b1a5a285a194b56381635163b872b3729172b5326532b1327132a051a150a0b86197a8b576837283b2635163b06353825082b372b8328632b5328032)) = box12112_24_gram138_run0 := by decide +kernel

private def box12112_24_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram138_run0.bind (run row12112Orientation.signs 14 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8))).map Grid.toRows)
private def box12112_24_gram138_run32 : Option (Grid 12) := box12112_24_gram138_run32Rows.map Grid.ofRows
private theorem box12112_24_gram138_run32_eq : (box12112_24_gram138_run0.bind (run row12112Orientation.signs 14 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8)) = box12112_24_gram138_run32 := by decide +kernel

private theorem box12112_24_gram138_run : box12112_24_gram137_left.bind (run row12112Orientation.signs 46 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8a3b7a8b5b1a5a285a194b56381635163b872b3729172b5326532b1327132a051a150a0b86197a8b576837283b2635163b06353825082b372b8328632b5328032) = box12112_24_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8a3b7a8b5b1a5a285a194b56381635163b872b3729172b5326532b1327132a051a150a0b86197a8b576837283b2635163b06353825082b372b8328632b5328032 box12112_24_gram138_run0_eq (box12112_24_gram138_run32_eq)

def box12112_24_gram138 : Tree 12 := .close 46 0x10a3a063a653a3b2a372a251a051a721a321a150a31051baa1b8a0b8a3b7a8b5b1a5a285a194b56381635163b872b3729172b5326532b1327132a051a150a0b86197a8b576837283b2635163b06353825082b372b8328632b5328032
private theorem box12112_24_gram138_checked : box12112_24_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram138_run (by decide +kernel)

private def box12112_24_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram137_right.bind (run row12112Orientation.signs 19 0x31b6b1a5a19461b3b563b163b3729172653251bab1a57283b563516365825382b3728632b132))).map Grid.toRows)
private def box12112_24_gram139_run0 : Option (Grid 12) := box12112_24_gram139_run0Rows.map Grid.ofRows
private theorem box12112_24_gram139_run0_eq : (box12112_24_gram137_right.bind (run row12112Orientation.signs 19 0x31b6b1a5a19461b3b563b163b3729172653251bab1a57283b563516365825382b3728632b132)) = box12112_24_gram139_run0 := by decide +kernel

private theorem box12112_24_gram139_run : box12112_24_gram137_right.bind (run row12112Orientation.signs 19 0x31b6b1a5a19461b3b563b163b3729172653251bab1a57283b563516365825382b3728632b132) = box12112_24_gram139_run0 :=
  box12112_24_gram139_run0_eq

def box12112_24_gram139 : Tree 12 := .close 19 0x31b6b1a5a19461b3b563b163b3729172653251bab1a57283b563516365825382b3728632b132
private theorem box12112_24_gram139_checked : box12112_24_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram139_run (by decide +kernel)

def box12112_24_gram137 : Tree 12 := .split 31 0xb263b372b263b372b263b372a0519783b263b3729365a194b263b163b372b2639582b37291729271b263a0529286b3765163506286327632653261326032 2 8 (-156166275469592) box12112_24_gram138 box12112_24_gram139
private theorem box12112_24_gram137_checked : box12112_24_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram137_run box12112_24_gram137_left_eq box12112_24_gram137_right_eq box12112_24_gram138_checked box12112_24_gram139_checked

def box12112_24_gram133 : Tree 12 := .split 5 0x71327283865265322130 3 6 (-33933660553149) box12112_24_gram134 box12112_24_gram137
private theorem box12112_24_gram133_checked : box12112_24_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram133_run box12112_24_gram133_left_eq box12112_24_gram133_right_eq box12112_24_gram134_checked box12112_24_gram137_checked

private def box12112_24_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130))).map Grid.toRows)
private def box12112_24_gram140_run0 : Option (Grid 12) := box12112_24_gram140_run0Rows.map Grid.ofRows
private theorem box12112_24_gram140_run0_eq : (box12112_24_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130)) = box12112_24_gram140_run0 := by decide +kernel

private theorem box12112_24_gram140_run : box12112_24_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130) = box12112_24_gram140_run0 :=
  box12112_24_gram140_run0_eq

def box12112_24_gram140 : Tree 12 := .close 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130
private theorem box12112_24_gram140_checked : box12112_24_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram140_run (by decide +kernel)

def box12112_24_gram132 : Tree 12 := .split 2 0x72835082 2 3 (32987839547187) box12112_24_gram133 box12112_24_gram140
private theorem box12112_24_gram132_checked : box12112_24_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram132_run box12112_24_gram132_left_eq box12112_24_gram132_right_eq box12112_24_gram133_checked box12112_24_gram140_checked

private def box12112_24_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram131_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3729286b276b16576838632728353828652))).map Grid.toRows)
private def box12112_24_gram141_run0 : Option (Grid 12) := box12112_24_gram141_run0Rows.map Grid.ofRows
private theorem box12112_24_gram141_run0_eq : (box12112_24_gram131_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3729286b276b16576838632728353828652)) = box12112_24_gram141_run0 := by decide +kernel

private theorem box12112_24_gram141_run : box12112_24_gram131_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3729286b276b16576838632728353828652) = box12112_24_gram141_run0 :=
  box12112_24_gram141_run0_eq

private def box12112_24_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram141_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram141_left : Option (Grid 12) := box12112_24_gram141_leftRows.map Grid.ofRows
private theorem box12112_24_gram141_left_eq : splitChild? row12112Orientation.signs box12112_24_gram141_run0 0 0 2 3 (32987839547187) false = box12112_24_gram141_left := by decide +kernel

private def box12112_24_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram141_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram141_right : Option (Grid 12) := box12112_24_gram141_rightRows.map Grid.ofRows
private theorem box12112_24_gram141_right_eq : splitChild? row12112Orientation.signs box12112_24_gram141_run0 0 0 2 3 (32987839547187) true = box12112_24_gram141_right := by decide +kernel

private def box12112_24_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram141_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b532b132b2635163b372917275327132513292867283b26381635382b372b832863261322130))).map Grid.toRows)
private def box12112_24_gram142_run0 : Option (Grid 12) := box12112_24_gram142_run0Rows.map Grid.ofRows
private theorem box12112_24_gram142_run0_eq : (box12112_24_gram141_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b532b132b2635163b372917275327132513292867283b26381635382b372b832863261322130)) = box12112_24_gram142_run0 := by decide +kernel

private theorem box12112_24_gram142_run : box12112_24_gram141_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b532b132b2635163b372917275327132513292867283b26381635382b372b832863261322130) = box12112_24_gram142_run0 :=
  box12112_24_gram142_run0_eq

def box12112_24_gram142 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b532b132b2635163b372917275327132513292867283b26381635382b372b832863261322130
private theorem box12112_24_gram142_checked : box12112_24_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram142_run (by decide +kernel)

private def box12112_24_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram141_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b3729172b1327132b32151bab1a5a1947283b563b2635382b3729172b5326532b132713251322130))).map Grid.toRows)
private def box12112_24_gram143_run0 : Option (Grid 12) := box12112_24_gram143_run0Rows.map Grid.ofRows
private theorem box12112_24_gram143_run0_eq : (box12112_24_gram141_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b3729172b1327132b32151bab1a5a1947283b563b2635382b3729172b5326532b132713251322130)) = box12112_24_gram143_run0 := by decide +kernel

private theorem box12112_24_gram143_run : box12112_24_gram141_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b3729172b1327132b32151bab1a5a1947283b563b2635382b3729172b5326532b132713251322130) = box12112_24_gram143_run0 :=
  box12112_24_gram143_run0_eq

def box12112_24_gram143 : Tree 12 := .close 23 0xb1a5a194b563b3729172b1327132b32151bab1a5a1947283b563b2635382b3729172b5326532b132713251322130
private theorem box12112_24_gram143_checked : box12112_24_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram143_run (by decide +kernel)

def box12112_24_gram141 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b3729286b276b16576838632728353828652 2 3 (32987839547187) box12112_24_gram142 box12112_24_gram143
private theorem box12112_24_gram141_checked : box12112_24_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram141_run box12112_24_gram141_left_eq box12112_24_gram141_right_eq box12112_24_gram142_checked box12112_24_gram143_checked

def box12112_24_gram131 : Tree 12 := .split 1 0x6532 2 8 (-150642092792481) box12112_24_gram132 box12112_24_gram141
private theorem box12112_24_gram131_checked : box12112_24_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram131_run box12112_24_gram131_left_eq box12112_24_gram131_right_eq box12112_24_gram132_checked box12112_24_gram141_checked

def box12112_24_gram121 : Tree 12 := .split 0 0x0 3 6 (-39844379883108) box12112_24_gram122 box12112_24_gram131
private theorem box12112_24_gram121_checked : box12112_24_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram120_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram121_run box12112_24_gram121_left_eq box12112_24_gram121_right_eq box12112_24_gram122_checked box12112_24_gram131_checked

private def box12112_24_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram120_right.bind (run row12112Orientation.signs 14 0x75327132927172859183936275329271752172838632813251322130))).map Grid.toRows)
private def box12112_24_gram144_run0 : Option (Grid 12) := box12112_24_gram144_run0Rows.map Grid.ofRows
private theorem box12112_24_gram144_run0_eq : (box12112_24_gram120_right.bind (run row12112Orientation.signs 14 0x75327132927172859183936275329271752172838632813251322130)) = box12112_24_gram144_run0 := by decide +kernel

private theorem box12112_24_gram144_run : box12112_24_gram120_right.bind (run row12112Orientation.signs 14 0x75327132927172859183936275329271752172838632813251322130) = box12112_24_gram144_run0 :=
  box12112_24_gram144_run0_eq

private def box12112_24_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram144_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram144_left : Option (Grid 12) := box12112_24_gram144_leftRows.map Grid.ofRows
private theorem box12112_24_gram144_left_eq : splitChild? row12112Orientation.signs box12112_24_gram144_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram144_left := by decide +kernel

private def box12112_24_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram144_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram144_right : Option (Grid 12) := box12112_24_gram144_rightRows.map Grid.ofRows
private theorem box12112_24_gram144_right_eq : splitChild? row12112Orientation.signs box12112_24_gram144_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram144_right := by decide +kernel

private def box12112_24_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram144_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_24_gram145_run0 : Option (Grid 12) := box12112_24_gram145_run0Rows.map Grid.ofRows
private theorem box12112_24_gram145_run0_eq : (box12112_24_gram144_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_24_gram145_run0 := by decide +kernel

private theorem box12112_24_gram145_run : box12112_24_gram144_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_24_gram145_run0 :=
  box12112_24_gram145_run0_eq

def box12112_24_gram145 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_24_gram145_checked : box12112_24_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram145_run (by decide +kernel)

private def box12112_24_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram144_right.bind (run row12112Orientation.signs 7 0x9362906292719286867361326032))).map Grid.toRows)
private def box12112_24_gram146_run0 : Option (Grid 12) := box12112_24_gram146_run0Rows.map Grid.ofRows
private theorem box12112_24_gram146_run0_eq : (box12112_24_gram144_right.bind (run row12112Orientation.signs 7 0x9362906292719286867361326032)) = box12112_24_gram146_run0 := by decide +kernel

private theorem box12112_24_gram146_run : box12112_24_gram144_right.bind (run row12112Orientation.signs 7 0x9362906292719286867361326032) = box12112_24_gram146_run0 :=
  box12112_24_gram146_run0_eq

private def box12112_24_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram146_run0 0 0 2 8 (-150642092792481) false).map Grid.toRows)
private def box12112_24_gram146_left : Option (Grid 12) := box12112_24_gram146_leftRows.map Grid.ofRows
private theorem box12112_24_gram146_left_eq : splitChild? row12112Orientation.signs box12112_24_gram146_run0 0 0 2 8 (-150642092792481) false = box12112_24_gram146_left := by decide +kernel

private def box12112_24_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram146_run0 0 0 2 8 (-150642092792481) true).map Grid.toRows)
private def box12112_24_gram146_right : Option (Grid 12) := box12112_24_gram146_rightRows.map Grid.ofRows
private theorem box12112_24_gram146_right_eq : splitChild? row12112Orientation.signs box12112_24_gram146_run0 0 0 2 8 (-150642092792481) true = box12112_24_gram146_right := by decide +kernel

private def box12112_24_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram146_left.bind (run row12112Orientation.signs 4 0x7196768391838632))).map Grid.toRows)
private def box12112_24_gram147_run0 : Option (Grid 12) := box12112_24_gram147_run0Rows.map Grid.ofRows
private theorem box12112_24_gram147_run0_eq : (box12112_24_gram146_left.bind (run row12112Orientation.signs 4 0x7196768391838632)) = box12112_24_gram147_run0 := by decide +kernel

private theorem box12112_24_gram147_run : box12112_24_gram146_left.bind (run row12112Orientation.signs 4 0x7196768391838632) = box12112_24_gram147_run0 :=
  box12112_24_gram147_run0_eq

def box12112_24_gram147 : Tree 12 := .close 4 0x7196768391838632
private theorem box12112_24_gram147_checked : box12112_24_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram147_run (by decide +kernel)

private def box12112_24_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram146_right.bind (run row12112Orientation.signs 30 0x619464818690648061988196908680638692849192719071403161988196928672858193918386929362753271327032439192719286728591838132))).map Grid.toRows)
private def box12112_24_gram148_run0 : Option (Grid 12) := box12112_24_gram148_run0Rows.map Grid.ofRows
private theorem box12112_24_gram148_run0_eq : (box12112_24_gram146_right.bind (run row12112Orientation.signs 30 0x619464818690648061988196908680638692849192719071403161988196928672858193918386929362753271327032439192719286728591838132)) = box12112_24_gram148_run0 := by decide +kernel

private theorem box12112_24_gram148_run : box12112_24_gram146_right.bind (run row12112Orientation.signs 30 0x619464818690648061988196908680638692849192719071403161988196928672858193918386929362753271327032439192719286728591838132) = box12112_24_gram148_run0 :=
  box12112_24_gram148_run0_eq

def box12112_24_gram148 : Tree 12 := .close 30 0x619464818690648061988196908680638692849192719071403161988196928672858193918386929362753271327032439192719286728591838132
private theorem box12112_24_gram148_checked : box12112_24_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram148_run (by decide +kernel)

def box12112_24_gram146 : Tree 12 := .split 7 0x9362906292719286867361326032 2 8 (-150642092792481) box12112_24_gram147 box12112_24_gram148
private theorem box12112_24_gram146_checked : box12112_24_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram146_run box12112_24_gram146_left_eq box12112_24_gram146_right_eq box12112_24_gram147_checked box12112_24_gram148_checked

def box12112_24_gram144 : Tree 12 := .split 14 0x75327132927172859183936275329271752172838632813251322130 3 6 (-39844379883108) box12112_24_gram145 box12112_24_gram146
private theorem box12112_24_gram144_checked : box12112_24_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram144_run box12112_24_gram144_left_eq box12112_24_gram144_right_eq box12112_24_gram145_checked box12112_24_gram146_checked

def box12112_24_gram120 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram121 box12112_24_gram144
theorem box12112_24_gram120_checked : box12112_24_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram120_run box12112_24_gram120_left_eq box12112_24_gram120_right_eq box12112_24_gram121_checked box12112_24_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
