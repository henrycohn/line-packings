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
private def box12112_24_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram224_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_24_gram284_run0 : Option (Grid 12) := box12112_24_gram284_run0Rows.map Grid.ofRows
private theorem box12112_24_gram284_run0_eq : (box12112_24_gram224_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_24_gram284_run0 := by decide +kernel

private theorem box12112_24_gram284_run : box12112_24_gram224_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_24_gram284_run0 :=
  box12112_24_gram284_run0_eq

private def box12112_24_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram284_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram284_left : Option (Grid 12) := box12112_24_gram284_leftRows.map Grid.ofRows
private theorem box12112_24_gram284_left_eq : splitChild? row12112Orientation.signs box12112_24_gram284_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram284_left := by decide +kernel

private def box12112_24_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram284_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram284_right : Option (Grid 12) := box12112_24_gram284_rightRows.map Grid.ofRows
private theorem box12112_24_gram284_right_eq : splitChild? row12112Orientation.signs box12112_24_gram284_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram284_right := by decide +kernel

private theorem box12112_24_gram285_run : box12112_24_gram284_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram284_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram284_left

private def box12112_24_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram284_left 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram285_left : Option (Grid 12) := box12112_24_gram285_leftRows.map Grid.ofRows
private theorem box12112_24_gram285_left_eq : splitChild? row12112Orientation.signs box12112_24_gram284_left 0 0 2 3 (39387517609917) false = box12112_24_gram285_left := by decide +kernel

private def box12112_24_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram284_left 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram285_right : Option (Grid 12) := box12112_24_gram285_rightRows.map Grid.ofRows
private theorem box12112_24_gram285_right_eq : splitChild? row12112Orientation.signs box12112_24_gram284_left 0 0 2 3 (39387517609917) true = box12112_24_gram285_right := by decide +kernel

private def box12112_24_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram285_left.bind (run row12112Orientation.signs 3 0x768372832130))).map Grid.toRows)
private def box12112_24_gram286_run0 : Option (Grid 12) := box12112_24_gram286_run0Rows.map Grid.ofRows
private theorem box12112_24_gram286_run0_eq : (box12112_24_gram285_left.bind (run row12112Orientation.signs 3 0x768372832130)) = box12112_24_gram286_run0 := by decide +kernel

private theorem box12112_24_gram286_run : box12112_24_gram285_left.bind (run row12112Orientation.signs 3 0x768372832130) = box12112_24_gram286_run0 :=
  box12112_24_gram286_run0_eq

private def box12112_24_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram286_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram286_left : Option (Grid 12) := box12112_24_gram286_leftRows.map Grid.ofRows
private theorem box12112_24_gram286_left_eq : splitChild? row12112Orientation.signs box12112_24_gram286_run0 0 0 3 6 (7441374756564) false = box12112_24_gram286_left := by decide +kernel

private def box12112_24_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram286_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram286_right : Option (Grid 12) := box12112_24_gram286_rightRows.map Grid.ofRows
private theorem box12112_24_gram286_right_eq : splitChild? row12112Orientation.signs box12112_24_gram286_run0 0 0 3 6 (7441374756564) true = box12112_24_gram286_right := by decide +kernel

private def box12112_24_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram286_left.bind (run row12112Orientation.signs 4 0x72857563b2637632))).map Grid.toRows)
private def box12112_24_gram287_run0 : Option (Grid 12) := box12112_24_gram287_run0Rows.map Grid.ofRows
private theorem box12112_24_gram287_run0_eq : (box12112_24_gram286_left.bind (run row12112Orientation.signs 4 0x72857563b2637632)) = box12112_24_gram287_run0 := by decide +kernel

private theorem box12112_24_gram287_run : box12112_24_gram286_left.bind (run row12112Orientation.signs 4 0x72857563b2637632) = box12112_24_gram287_run0 :=
  box12112_24_gram287_run0_eq

private def box12112_24_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram287_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram287_left : Option (Grid 12) := box12112_24_gram287_leftRows.map Grid.ofRows
private theorem box12112_24_gram287_left_eq : splitChild? row12112Orientation.signs box12112_24_gram287_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram287_left := by decide +kernel

private def box12112_24_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram287_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram287_right : Option (Grid 12) := box12112_24_gram287_rightRows.map Grid.ofRows
private theorem box12112_24_gram287_right_eq : splitChild? row12112Orientation.signs box12112_24_gram287_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram287_right := by decide +kernel

private def box12112_24_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram287_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b37275327285753272835082))).map Grid.toRows)
private def box12112_24_gram288_run0 : Option (Grid 12) := box12112_24_gram288_run0Rows.map Grid.ofRows
private theorem box12112_24_gram288_run0_eq : (box12112_24_gram287_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b37275327285753272835082)) = box12112_24_gram288_run0 := by decide +kernel

private theorem box12112_24_gram288_run : box12112_24_gram287_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b37275327285753272835082) = box12112_24_gram288_run0 :=
  box12112_24_gram288_run0_eq

private def box12112_24_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram288_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram288_left : Option (Grid 12) := box12112_24_gram288_leftRows.map Grid.ofRows
private theorem box12112_24_gram288_left_eq : splitChild? row12112Orientation.signs box12112_24_gram288_run0 0 0 2 3 (32987839547187) false = box12112_24_gram288_left := by decide +kernel

private def box12112_24_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram288_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram288_right : Option (Grid 12) := box12112_24_gram288_rightRows.map Grid.ofRows
private theorem box12112_24_gram288_right_eq : splitChild? row12112Orientation.signs box12112_24_gram288_run0 0 0 2 3 (32987839547187) true = box12112_24_gram288_right := by decide +kernel

private def box12112_24_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram288_left.bind (run row12112Orientation.signs 31 0x51bab1a4a15454bab432b1324251431054bab263b43242514051431054bab563b372b43242514051421054ba7283b563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_24_gram289_run0 : Option (Grid 12) := box12112_24_gram289_run0Rows.map Grid.ofRows
private theorem box12112_24_gram289_run0_eq : (box12112_24_gram288_left.bind (run row12112Orientation.signs 31 0x51bab1a4a15454bab432b1324251431054bab263b43242514051431054bab563b372b43242514051421054ba7283b563b2635163b3726532613251322130)) = box12112_24_gram289_run0 := by decide +kernel

private theorem box12112_24_gram289_run : box12112_24_gram288_left.bind (run row12112Orientation.signs 31 0x51bab1a4a15454bab432b1324251431054bab263b43242514051431054bab563b372b43242514051421054ba7283b563b2635163b3726532613251322130) = box12112_24_gram289_run0 :=
  box12112_24_gram289_run0_eq

def box12112_24_gram289 : Tree 12 := .close 31 0x51bab1a4a15454bab432b1324251431054bab263b43242514051431054bab563b372b43242514051421054ba7283b563b2635163b3726532613251322130
private theorem box12112_24_gram289_checked : box12112_24_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram289_run (by decide +kernel)

private def box12112_24_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram288_right.bind (run row12112Orientation.signs 27 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a65393625062b8326532b13281325132b0328032603292712130))).map Grid.toRows)
private def box12112_24_gram290_run0 : Option (Grid 12) := box12112_24_gram290_run0Rows.map Grid.ofRows
private theorem box12112_24_gram290_run0_eq : (box12112_24_gram288_right.bind (run row12112Orientation.signs 27 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a65393625062b8326532b13281325132b0328032603292712130)) = box12112_24_gram290_run0 := by decide +kernel

private theorem box12112_24_gram290_run : box12112_24_gram288_right.bind (run row12112Orientation.signs 27 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a65393625062b8326532b13281325132b0328032603292712130) = box12112_24_gram290_run0 :=
  box12112_24_gram290_run0_eq

def box12112_24_gram290 : Tree 12 := .close 27 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a65393625062b8326532b13281325132b0328032603292712130
private theorem box12112_24_gram290_checked : box12112_24_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram290_run (by decide +kernel)

def box12112_24_gram288 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b165b263b37275327285753272835082 2 3 (32987839547187) box12112_24_gram289 box12112_24_gram290
private theorem box12112_24_gram288_checked : box12112_24_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram288_run box12112_24_gram288_left_eq box12112_24_gram288_right_eq box12112_24_gram289_checked box12112_24_gram290_checked

private def box12112_24_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram287_right.bind (run row12112Orientation.signs 17 0xa253b372a3b5a285b563b263a3b6b372b263b163b372b263b3729172653272835382))).map Grid.toRows)
private def box12112_24_gram291_run0 : Option (Grid 12) := box12112_24_gram291_run0Rows.map Grid.ofRows
private theorem box12112_24_gram291_run0_eq : (box12112_24_gram287_right.bind (run row12112Orientation.signs 17 0xa253b372a3b5a285b563b263a3b6b372b263b163b372b263b3729172653272835382)) = box12112_24_gram291_run0 := by decide +kernel

private theorem box12112_24_gram291_run : box12112_24_gram287_right.bind (run row12112Orientation.signs 17 0xa253b372a3b5a285b563b263a3b6b372b263b163b372b263b3729172653272835382) = box12112_24_gram291_run0 :=
  box12112_24_gram291_run0_eq

private def box12112_24_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram291_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram291_left : Option (Grid 12) := box12112_24_gram291_leftRows.map Grid.ofRows
private theorem box12112_24_gram291_left_eq : splitChild? row12112Orientation.signs box12112_24_gram291_run0 0 0 2 3 (32987839547187) false = box12112_24_gram291_left := by decide +kernel

private def box12112_24_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram291_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram291_right : Option (Grid 12) := box12112_24_gram291_rightRows.map Grid.ofRows
private theorem box12112_24_gram291_right_eq : splitChild? row12112Orientation.signs box12112_24_gram291_run0 0 0 2 3 (32987839547187) true = box12112_24_gram291_right := by decide +kernel

private def box12112_24_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram291_left.bind (run row12112Orientation.signs 14 0xb1a5b53251bab563b26351635382b372a1526532b132613251322130))).map Grid.toRows)
private def box12112_24_gram292_run0 : Option (Grid 12) := box12112_24_gram292_run0Rows.map Grid.ofRows
private theorem box12112_24_gram292_run0_eq : (box12112_24_gram291_left.bind (run row12112Orientation.signs 14 0xb1a5b53251bab563b26351635382b372a1526532b132613251322130)) = box12112_24_gram292_run0 := by decide +kernel

private theorem box12112_24_gram292_run : box12112_24_gram291_left.bind (run row12112Orientation.signs 14 0xb1a5b53251bab563b26351635382b372a1526532b132613251322130) = box12112_24_gram292_run0 :=
  box12112_24_gram292_run0_eq

def box12112_24_gram292 : Tree 12 := .close 14 0xb1a5b53251bab563b26351635382b372a1526532b132613251322130
private theorem box12112_24_gram292_checked : box12112_24_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram292_run (by decide +kernel)

private def box12112_24_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram291_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram293_run0 : Option (Grid 12) := box12112_24_gram293_run0Rows.map Grid.ofRows
private theorem box12112_24_gram293_run0_eq : (box12112_24_gram291_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130)) = box12112_24_gram293_run0 := by decide +kernel

private theorem box12112_24_gram293_run : box12112_24_gram291_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130) = box12112_24_gram293_run0 :=
  box12112_24_gram293_run0_eq

def box12112_24_gram293 : Tree 12 := .close 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130
private theorem box12112_24_gram293_checked : box12112_24_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram293_run (by decide +kernel)

def box12112_24_gram291 : Tree 12 := .split 17 0xa253b372a3b5a285b563b263a3b6b372b263b163b372b263b3729172653272835382 2 3 (32987839547187) box12112_24_gram292 box12112_24_gram293
private theorem box12112_24_gram291_checked : box12112_24_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram291_run box12112_24_gram291_left_eq box12112_24_gram291_right_eq box12112_24_gram292_checked box12112_24_gram293_checked

def box12112_24_gram287 : Tree 12 := .split 4 0x72857563b2637632 2 8 (-151587809946826) box12112_24_gram288 box12112_24_gram291
private theorem box12112_24_gram287_checked : box12112_24_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram287_run box12112_24_gram287_left_eq box12112_24_gram287_right_eq box12112_24_gram288_checked box12112_24_gram291_checked

private def box12112_24_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram286_right.bind (run row12112Orientation.signs 4 0x7285b16575636532))).map Grid.toRows)
private def box12112_24_gram294_run0 : Option (Grid 12) := box12112_24_gram294_run0Rows.map Grid.ofRows
private theorem box12112_24_gram294_run0_eq : (box12112_24_gram286_right.bind (run row12112Orientation.signs 4 0x7285b16575636532)) = box12112_24_gram294_run0 := by decide +kernel

private theorem box12112_24_gram294_run : box12112_24_gram286_right.bind (run row12112Orientation.signs 4 0x7285b16575636532) = box12112_24_gram294_run0 :=
  box12112_24_gram294_run0_eq

private def box12112_24_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram294_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram294_left : Option (Grid 12) := box12112_24_gram294_leftRows.map Grid.ofRows
private theorem box12112_24_gram294_left_eq : splitChild? row12112Orientation.signs box12112_24_gram294_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram294_left := by decide +kernel

private def box12112_24_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram294_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram294_right : Option (Grid 12) := box12112_24_gram294_rightRows.map Grid.ofRows
private theorem box12112_24_gram294_right_eq : splitChild? row12112Orientation.signs box12112_24_gram294_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram294_right := by decide +kernel

private def box12112_24_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram294_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3729172713272857532728575327283b2635082))).map Grid.toRows)
private def box12112_24_gram295_run0 : Option (Grid 12) := box12112_24_gram295_run0Rows.map Grid.ofRows
private theorem box12112_24_gram295_run0_eq : (box12112_24_gram294_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3729172713272857532728575327283b2635082)) = box12112_24_gram295_run0 := by decide +kernel

private theorem box12112_24_gram295_run : box12112_24_gram294_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3729172713272857532728575327283b2635082) = box12112_24_gram295_run0 :=
  box12112_24_gram295_run0_eq

private def box12112_24_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram295_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram295_left : Option (Grid 12) := box12112_24_gram295_leftRows.map Grid.ofRows
private theorem box12112_24_gram295_left_eq : splitChild? row12112Orientation.signs box12112_24_gram295_run0 0 0 2 3 (32987839547187) false = box12112_24_gram295_left := by decide +kernel

private def box12112_24_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram295_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram295_right : Option (Grid 12) := box12112_24_gram295_rightRows.map Grid.ofRows
private theorem box12112_24_gram295_right_eq : splitChild? row12112Orientation.signs box12112_24_gram295_run0 0 0 2 3 (32987839547187) true = box12112_24_gram295_right := by decide +kernel

private def box12112_24_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram295_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054bab563b263b372b43242514051421054ba7283b563b2635163b37250626532613251322130))).map Grid.toRows)
private def box12112_24_gram296_run0 : Option (Grid 12) := box12112_24_gram296_run0Rows.map Grid.ofRows
private theorem box12112_24_gram296_run0_eq : (box12112_24_gram295_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054bab563b263b372b43242514051421054ba7283b563b2635163b37250626532613251322130)) = box12112_24_gram296_run0 := by decide +kernel

private theorem box12112_24_gram296_run : box12112_24_gram295_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054bab563b263b372b43242514051421054ba7283b563b2635163b37250626532613251322130) = box12112_24_gram296_run0 :=
  box12112_24_gram296_run0_eq

def box12112_24_gram296 : Tree 12 := .close 32 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054bab563b263b372b43242514051421054ba7283b563b2635163b37250626532613251322130
private theorem box12112_24_gram296_checked : box12112_24_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram296_run (by decide +kernel)

private def box12112_24_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram295_right.bind (run row12112Orientation.signs 13 0xb231b1a5a1949183b563b263b372936265328132513292712130))).map Grid.toRows)
private def box12112_24_gram297_run0 : Option (Grid 12) := box12112_24_gram297_run0Rows.map Grid.ofRows
private theorem box12112_24_gram297_run0_eq : (box12112_24_gram295_right.bind (run row12112Orientation.signs 13 0xb231b1a5a1949183b563b263b372936265328132513292712130)) = box12112_24_gram297_run0 := by decide +kernel

private theorem box12112_24_gram297_run : box12112_24_gram295_right.bind (run row12112Orientation.signs 13 0xb231b1a5a1949183b563b263b372936265328132513292712130) = box12112_24_gram297_run0 :=
  box12112_24_gram297_run0_eq

def box12112_24_gram297 : Tree 12 := .close 13 0xb231b1a5a1949183b563b263b372936265328132513292712130
private theorem box12112_24_gram297_checked : box12112_24_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram297_run (by decide +kernel)

def box12112_24_gram295 : Tree 12 := .split 15 0xb263b372b263b372b263b3729172713272857532728575327283b2635082 2 3 (32987839547187) box12112_24_gram296 box12112_24_gram297
private theorem box12112_24_gram295_checked : box12112_24_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram295_run box12112_24_gram295_left_eq box12112_24_gram295_right_eq box12112_24_gram296_checked box12112_24_gram297_checked

private def box12112_24_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram294_right.bind (run row12112Orientation.signs 17 0xa6b2a2b8a8b5b873b372b563b263b372b832b263b372b263b3727283b26353828652))).map Grid.toRows)
private def box12112_24_gram298_run0 : Option (Grid 12) := box12112_24_gram298_run0Rows.map Grid.ofRows
private theorem box12112_24_gram298_run0_eq : (box12112_24_gram294_right.bind (run row12112Orientation.signs 17 0xa6b2a2b8a8b5b873b372b563b263b372b832b263b372b263b3727283b26353828652)) = box12112_24_gram298_run0 := by decide +kernel

private theorem box12112_24_gram298_run : box12112_24_gram294_right.bind (run row12112Orientation.signs 17 0xa6b2a2b8a8b5b873b372b563b263b372b832b263b372b263b3727283b26353828652) = box12112_24_gram298_run0 :=
  box12112_24_gram298_run0_eq

private def box12112_24_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram298_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram298_left : Option (Grid 12) := box12112_24_gram298_leftRows.map Grid.ofRows
private theorem box12112_24_gram298_left_eq : splitChild? row12112Orientation.signs box12112_24_gram298_run0 0 0 2 3 (32987839547187) false = box12112_24_gram298_left := by decide +kernel

private def box12112_24_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram298_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram298_right : Option (Grid 12) := box12112_24_gram298_rightRows.map Grid.ofRows
private theorem box12112_24_gram298_right_eq : splitChild? row12112Orientation.signs box12112_24_gram298_run0 0 0 2 3 (32987839547187) true = box12112_24_gram298_right := by decide +kernel

private def box12112_24_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram298_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130))).map Grid.toRows)
private def box12112_24_gram299_run0 : Option (Grid 12) := box12112_24_gram299_run0Rows.map Grid.ofRows
private theorem box12112_24_gram299_run0_eq : (box12112_24_gram298_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130)) = box12112_24_gram299_run0 := by decide +kernel

private theorem box12112_24_gram299_run : box12112_24_gram298_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130) = box12112_24_gram299_run0 :=
  box12112_24_gram299_run0_eq

def box12112_24_gram299 : Tree 12 := .close 19 0x51baa1b8a186a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130
private theorem box12112_24_gram299_checked : box12112_24_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram299_run (by decide +kernel)

private def box12112_24_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram298_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130))).map Grid.toRows)
private def box12112_24_gram300_run0 : Option (Grid 12) := box12112_24_gram300_run0Rows.map Grid.ofRows
private theorem box12112_24_gram300_run0_eq : (box12112_24_gram298_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130)) = box12112_24_gram300_run0 := by decide +kernel

private theorem box12112_24_gram300_run : box12112_24_gram298_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130) = box12112_24_gram300_run0 :=
  box12112_24_gram300_run0_eq

def box12112_24_gram300 : Tree 12 := .close 8 0xb1a5b5635382a1526532b13251322130
private theorem box12112_24_gram300_checked : box12112_24_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram300_run (by decide +kernel)

def box12112_24_gram298 : Tree 12 := .split 17 0xa6b2a2b8a8b5b873b372b563b263b372b832b263b372b263b3727283b26353828652 2 3 (32987839547187) box12112_24_gram299 box12112_24_gram300
private theorem box12112_24_gram298_checked : box12112_24_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram298_run box12112_24_gram298_left_eq box12112_24_gram298_right_eq box12112_24_gram299_checked box12112_24_gram300_checked

def box12112_24_gram294 : Tree 12 := .split 4 0x7285b16575636532 2 8 (-151587809946826) box12112_24_gram295 box12112_24_gram298
private theorem box12112_24_gram294_checked : box12112_24_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram294_run box12112_24_gram294_left_eq box12112_24_gram294_right_eq box12112_24_gram295_checked box12112_24_gram298_checked

def box12112_24_gram286 : Tree 12 := .split 3 0x768372832130 3 6 (7441374756564) box12112_24_gram287 box12112_24_gram294
private theorem box12112_24_gram286_checked : box12112_24_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram286_run box12112_24_gram286_left_eq box12112_24_gram286_right_eq box12112_24_gram287_checked box12112_24_gram294_checked

private def box12112_24_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram285_right.bind (run row12112Orientation.signs 17 0x728575327285753272857532728575327285752172837263b1628632613251322130))).map Grid.toRows)
private def box12112_24_gram301_run0 : Option (Grid 12) := box12112_24_gram301_run0Rows.map Grid.ofRows
private theorem box12112_24_gram301_run0_eq : (box12112_24_gram285_right.bind (run row12112Orientation.signs 17 0x728575327285753272857532728575327285752172837263b1628632613251322130)) = box12112_24_gram301_run0 := by decide +kernel

private theorem box12112_24_gram301_run : box12112_24_gram285_right.bind (run row12112Orientation.signs 17 0x728575327285753272857532728575327285752172837263b1628632613251322130) = box12112_24_gram301_run0 :=
  box12112_24_gram301_run0_eq

private def box12112_24_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram301_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram301_left : Option (Grid 12) := box12112_24_gram301_leftRows.map Grid.ofRows
private theorem box12112_24_gram301_left_eq : splitChild? row12112Orientation.signs box12112_24_gram301_run0 0 0 3 6 (7441374756564) false = box12112_24_gram301_left := by decide +kernel

private def box12112_24_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram301_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram301_right : Option (Grid 12) := box12112_24_gram301_rightRows.map Grid.ofRows
private theorem box12112_24_gram301_right_eq : splitChild? row12112Orientation.signs box12112_24_gram301_run0 0 0 3 6 (7441374756564) true = box12112_24_gram301_right := by decide +kernel

private def box12112_24_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram301_left.bind (run row12112Orientation.signs 4 0x8673506361326032))).map Grid.toRows)
private def box12112_24_gram302_run0 : Option (Grid 12) := box12112_24_gram302_run0Rows.map Grid.ofRows
private theorem box12112_24_gram302_run0_eq : (box12112_24_gram301_left.bind (run row12112Orientation.signs 4 0x8673506361326032)) = box12112_24_gram302_run0 := by decide +kernel

private theorem box12112_24_gram302_run : box12112_24_gram301_left.bind (run row12112Orientation.signs 4 0x8673506361326032) = box12112_24_gram302_run0 :=
  box12112_24_gram302_run0_eq

private def box12112_24_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram302_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram302_left : Option (Grid 12) := box12112_24_gram302_leftRows.map Grid.ofRows
private theorem box12112_24_gram302_left_eq : splitChild? row12112Orientation.signs box12112_24_gram302_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram302_left := by decide +kernel

private def box12112_24_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram302_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram302_right : Option (Grid 12) := box12112_24_gram302_rightRows.map Grid.ofRows
private theorem box12112_24_gram302_right_eq : splitChild? row12112Orientation.signs box12112_24_gram302_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram302_right := by decide +kernel

private def box12112_24_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram302_left.bind (run row12112Orientation.signs 24 0x619464818690619881968691849190716198819691838673706393629062805276329271928672837183815286328132))).map Grid.toRows)
private def box12112_24_gram303_run0 : Option (Grid 12) := box12112_24_gram303_run0Rows.map Grid.ofRows
private theorem box12112_24_gram303_run0_eq : (box12112_24_gram302_left.bind (run row12112Orientation.signs 24 0x619464818690619881968691849190716198819691838673706393629062805276329271928672837183815286328132)) = box12112_24_gram303_run0 := by decide +kernel

private theorem box12112_24_gram303_run : box12112_24_gram302_left.bind (run row12112Orientation.signs 24 0x619464818690619881968691849190716198819691838673706393629062805276329271928672837183815286328132) = box12112_24_gram303_run0 :=
  box12112_24_gram303_run0_eq

def box12112_24_gram303 : Tree 12 := .close 24 0x619464818690619881968691849190716198819691838673706393629062805276329271928672837183815286328132
private theorem box12112_24_gram303_checked : box12112_24_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram303_run (by decide +kernel)

private def box12112_24_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram302_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b063b372b263b372b263b372b263b372b263b3727285b263753272855082))).map Grid.toRows)
private def box12112_24_gram304_run0 : Option (Grid 12) := box12112_24_gram304_run0Rows.map Grid.ofRows
private theorem box12112_24_gram304_run0_eq : (box12112_24_gram302_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b063b372b263b372b263b372b263b372b263b3727285b263753272855082)) = box12112_24_gram304_run0 := by decide +kernel

private theorem box12112_24_gram304_run : box12112_24_gram302_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b063b372b263b372b263b372b263b372b263b3727285b263753272855082) = box12112_24_gram304_run0 :=
  box12112_24_gram304_run0_eq

private def box12112_24_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram304_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram304_left : Option (Grid 12) := box12112_24_gram304_leftRows.map Grid.ofRows
private theorem box12112_24_gram304_left_eq : splitChild? row12112Orientation.signs box12112_24_gram304_run0 0 0 2 3 (45787195672647) false = box12112_24_gram304_left := by decide +kernel

private def box12112_24_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram304_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram304_right : Option (Grid 12) := box12112_24_gram304_rightRows.map Grid.ofRows
private theorem box12112_24_gram304_right_eq : splitChild? row12112Orientation.signs box12112_24_gram304_run0 0 0 2 3 (45787195672647) true = box12112_24_gram304_right := by decide +kernel

private def box12112_24_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram304_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram305_run0 : Option (Grid 12) := box12112_24_gram305_run0Rows.map Grid.ofRows
private theorem box12112_24_gram305_run0_eq : (box12112_24_gram304_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_24_gram305_run0 := by decide +kernel

private theorem box12112_24_gram305_run : box12112_24_gram304_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_24_gram305_run0 :=
  box12112_24_gram305_run0_eq

def box12112_24_gram305 : Tree 12 := .close 19 0xa0525032a2b1a051532151bab1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_24_gram305_checked : box12112_24_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram305_run (by decide +kernel)

private def box12112_24_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram304_right.bind (run row12112Orientation.signs 23 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b2639362a0528052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_24_gram306_run0 : Option (Grid 12) := box12112_24_gram306_run0Rows.map Grid.ofRows
private theorem box12112_24_gram306_run0_eq : (box12112_24_gram304_right.bind (run row12112Orientation.signs 23 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b2639362a0528052b8326532b13281325132b032503292712130)) = box12112_24_gram306_run0 := by decide +kernel

private theorem box12112_24_gram306_run : box12112_24_gram304_right.bind (run row12112Orientation.signs 23 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b2639362a0528052b8326532b13281325132b032503292712130) = box12112_24_gram306_run0 :=
  box12112_24_gram306_run0_eq

def box12112_24_gram306 : Tree 12 := .close 23 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b2639362a0528052b8326532b13281325132b032503292712130
private theorem box12112_24_gram306_checked : box12112_24_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram306_run (by decide +kernel)

def box12112_24_gram304 : Tree 12 := .split 19 0xb372b263b372b263b063b372b263b372b263b372b263b372b263b3727285b263753272855082 2 3 (45787195672647) box12112_24_gram305 box12112_24_gram306
private theorem box12112_24_gram304_checked : box12112_24_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram304_run box12112_24_gram304_left_eq box12112_24_gram304_right_eq box12112_24_gram305_checked box12112_24_gram306_checked

def box12112_24_gram302 : Tree 12 := .split 4 0x8673506361326032 2 8 (-151587809946826) box12112_24_gram303 box12112_24_gram304
private theorem box12112_24_gram302_checked : box12112_24_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram301_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram302_run box12112_24_gram302_left_eq box12112_24_gram302_right_eq box12112_24_gram303_checked box12112_24_gram304_checked

private def box12112_24_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram301_right.bind (run row12112Orientation.signs 29 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263b372b263b372936250329271b263506365326032))).map Grid.toRows)
private def box12112_24_gram307_run0 : Option (Grid 12) := box12112_24_gram307_run0Rows.map Grid.ofRows
private theorem box12112_24_gram307_run0_eq : (box12112_24_gram301_right.bind (run row12112Orientation.signs 29 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263b372b263b372936250329271b263506365326032)) = box12112_24_gram307_run0 := by decide +kernel

private theorem box12112_24_gram307_run : box12112_24_gram301_right.bind (run row12112Orientation.signs 29 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263b372b263b372936250329271b263506365326032) = box12112_24_gram307_run0 :=
  box12112_24_gram307_run0_eq

private def box12112_24_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram307_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram307_left : Option (Grid 12) := box12112_24_gram307_leftRows.map Grid.ofRows
private theorem box12112_24_gram307_left_eq : splitChild? row12112Orientation.signs box12112_24_gram307_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram307_left := by decide +kernel

private def box12112_24_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram307_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram307_right : Option (Grid 12) := box12112_24_gram307_rightRows.map Grid.ofRows
private theorem box12112_24_gram307_right_eq : splitChild? row12112Orientation.signs box12112_24_gram307_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram307_right := by decide +kernel

private def box12112_24_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram307_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b563b263b872b372a172a05280526532b1327132b032a2b1a0515120b1a5a2857285a19472839183b2635382b0825082b372b832b1328132))).map Grid.toRows)
private def box12112_24_gram308_run0 : Option (Grid 12) := box12112_24_gram308_run0Rows.map Grid.ofRows
private theorem box12112_24_gram308_run0_eq : (box12112_24_gram307_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b563b263b872b372a172a05280526532b1327132b032a2b1a0515120b1a5a2857285a19472839183b2635382b0825082b372b832b1328132)) = box12112_24_gram308_run0 := by decide +kernel

private def box12112_24_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram308_run0.bind (run row12112Orientation.signs 6 0xa0525032a2b1a0515321a150))).map Grid.toRows)
private def box12112_24_gram308_run32 : Option (Grid 12) := box12112_24_gram308_run32Rows.map Grid.ofRows
private theorem box12112_24_gram308_run32_eq : (box12112_24_gram308_run0.bind (run row12112Orientation.signs 6 0xa0525032a2b1a0515321a150)) = box12112_24_gram308_run32 := by decide +kernel

private theorem box12112_24_gram308_run : box12112_24_gram307_left.bind (run row12112Orientation.signs 38 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b563b263b872b372a172a05280526532b1327132b032a2b1a0515120b1a5a2857285a19472839183b2635382b0825082b372b832b1328132) = box12112_24_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b563b263b872b372a172a05280526532b1327132b032a2b1a0515120b1a5a2857285a19472839183b2635382b0825082b372b832b1328132 box12112_24_gram308_run0_eq (box12112_24_gram308_run32_eq)

def box12112_24_gram308 : Tree 12 := .close 38 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b563b263b872b372a172a05280526532b1327132b032a2b1a0515120b1a5a2857285a19472839183b2635382b0825082b372b832b1328132
private theorem box12112_24_gram308_checked : box12112_24_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram308_run (by decide +kernel)

private def box12112_24_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram307_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_24_gram309_run0 : Option (Grid 12) := box12112_24_gram309_run0Rows.map Grid.ofRows
private theorem box12112_24_gram309_run0_eq : (box12112_24_gram307_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_24_gram309_run0 := by decide +kernel

private theorem box12112_24_gram309_run : box12112_24_gram307_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_24_gram309_run0 :=
  box12112_24_gram309_run0_eq

private def box12112_24_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram309_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram309_left : Option (Grid 12) := box12112_24_gram309_leftRows.map Grid.ofRows
private theorem box12112_24_gram309_left_eq : splitChild? row12112Orientation.signs box12112_24_gram309_run0 0 0 2 3 (45787195672647) false = box12112_24_gram309_left := by decide +kernel

private def box12112_24_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram309_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram309_right : Option (Grid 12) := box12112_24_gram309_rightRows.map Grid.ofRows
private theorem box12112_24_gram309_right_eq : splitChild? row12112Orientation.signs box12112_24_gram309_run0 0 0 2 3 (45787195672647) true = box12112_24_gram309_right := by decide +kernel

private def box12112_24_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram309_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_24_gram310_run0 : Option (Grid 12) := box12112_24_gram310_run0Rows.map Grid.ofRows
private theorem box12112_24_gram310_run0_eq : (box12112_24_gram309_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130)) = box12112_24_gram310_run0 := by decide +kernel

private theorem box12112_24_gram310_run : box12112_24_gram309_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130) = box12112_24_gram310_run0 :=
  box12112_24_gram310_run0_eq

def box12112_24_gram310 : Tree 12 := .close 12 0x51bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_24_gram310_checked : box12112_24_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram310_run (by decide +kernel)

private def box12112_24_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram309_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_24_gram311_run0 : Option (Grid 12) := box12112_24_gram311_run0Rows.map Grid.ofRows
private theorem box12112_24_gram311_run0_eq : (box12112_24_gram309_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130)) = box12112_24_gram311_run0 := by decide +kernel

private theorem box12112_24_gram311_run : box12112_24_gram309_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130) = box12112_24_gram311_run0 :=
  box12112_24_gram311_run0_eq

def box12112_24_gram311 : Tree 12 := .close 9 0xb1a5a1949183b5636532b132813251322130
private theorem box12112_24_gram311_checked : box12112_24_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram311_run (by decide +kernel)

def box12112_24_gram309 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (45787195672647) box12112_24_gram310 box12112_24_gram311
private theorem box12112_24_gram309_checked : box12112_24_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram309_run box12112_24_gram309_left_eq box12112_24_gram309_right_eq box12112_24_gram310_checked box12112_24_gram311_checked

def box12112_24_gram307 : Tree 12 := .split 29 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b063b372b263b372b263b372b263b372b263b372936250329271b263506365326032 2 8 (-151587809946826) box12112_24_gram308 box12112_24_gram309
private theorem box12112_24_gram307_checked : box12112_24_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram301_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram307_run box12112_24_gram307_left_eq box12112_24_gram307_right_eq box12112_24_gram308_checked box12112_24_gram309_checked

def box12112_24_gram301 : Tree 12 := .split 17 0x728575327285753272857532728575327285752172837263b1628632613251322130 3 6 (7441374756564) box12112_24_gram302 box12112_24_gram307
private theorem box12112_24_gram301_checked : box12112_24_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram301_run box12112_24_gram301_left_eq box12112_24_gram301_right_eq box12112_24_gram302_checked box12112_24_gram307_checked

def box12112_24_gram285 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram286 box12112_24_gram301
private theorem box12112_24_gram285_checked : box12112_24_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram285_run box12112_24_gram285_left_eq box12112_24_gram285_right_eq box12112_24_gram286_checked box12112_24_gram301_checked

private def box12112_24_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram284_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_24_gram312_run0 : Option (Grid 12) := box12112_24_gram312_run0Rows.map Grid.ofRows
private theorem box12112_24_gram312_run0_eq : (box12112_24_gram284_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_24_gram312_run0 := by decide +kernel

private theorem box12112_24_gram312_run : box12112_24_gram284_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_24_gram312_run0 :=
  box12112_24_gram312_run0_eq

private def box12112_24_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram312_run0 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram312_left : Option (Grid 12) := box12112_24_gram312_leftRows.map Grid.ofRows
private theorem box12112_24_gram312_left_eq : splitChild? row12112Orientation.signs box12112_24_gram312_run0 0 0 2 3 (39387517609917) false = box12112_24_gram312_left := by decide +kernel

private def box12112_24_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram312_run0 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram312_right : Option (Grid 12) := box12112_24_gram312_rightRows.map Grid.ofRows
private theorem box12112_24_gram312_right_eq : splitChild? row12112Orientation.signs box12112_24_gram312_run0 0 0 2 3 (39387517609917) true = box12112_24_gram312_right := by decide +kernel

private def box12112_24_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram312_left.bind (run row12112Orientation.signs 29 0x5132a2b85386a8b5b873b563b263b372b2635163b372b8326532b263b3725386b173b263b372653281327283b263726381635382863261322130))).map Grid.toRows)
private def box12112_24_gram313_run0 : Option (Grid 12) := box12112_24_gram313_run0Rows.map Grid.ofRows
private theorem box12112_24_gram313_run0_eq : (box12112_24_gram312_left.bind (run row12112Orientation.signs 29 0x5132a2b85386a8b5b873b563b263b372b2635163b372b8326532b263b3725386b173b263b372653281327283b263726381635382863261322130)) = box12112_24_gram313_run0 := by decide +kernel

private theorem box12112_24_gram313_run : box12112_24_gram312_left.bind (run row12112Orientation.signs 29 0x5132a2b85386a8b5b873b563b263b372b2635163b372b8326532b263b3725386b173b263b372653281327283b263726381635382863261322130) = box12112_24_gram313_run0 :=
  box12112_24_gram313_run0_eq

private def box12112_24_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram313_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram313_left : Option (Grid 12) := box12112_24_gram313_leftRows.map Grid.ofRows
private theorem box12112_24_gram313_left_eq : splitChild? row12112Orientation.signs box12112_24_gram313_run0 0 0 3 6 (7441374756564) false = box12112_24_gram313_left := by decide +kernel

private def box12112_24_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram313_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram313_right : Option (Grid 12) := box12112_24_gram313_rightRows.map Grid.ofRows
private theorem box12112_24_gram313_right_eq : splitChild? row12112Orientation.signs box12112_24_gram313_run0 0 0 3 6 (7441374756564) true = box12112_24_gram313_right := by decide +kernel

private def box12112_24_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram313_left.bind (run row12112Orientation.signs 9 0x51baa1b8b1a5b5635163a152b13251325386))).map Grid.toRows)
private def box12112_24_gram314_run0 : Option (Grid 12) := box12112_24_gram314_run0Rows.map Grid.ofRows
private theorem box12112_24_gram314_run0_eq : (box12112_24_gram313_left.bind (run row12112Orientation.signs 9 0x51baa1b8b1a5b5635163a152b13251325386)) = box12112_24_gram314_run0 := by decide +kernel

private theorem box12112_24_gram314_run : box12112_24_gram313_left.bind (run row12112Orientation.signs 9 0x51baa1b8b1a5b5635163a152b13251325386) = box12112_24_gram314_run0 :=
  box12112_24_gram314_run0_eq

def box12112_24_gram314 : Tree 12 := .close 9 0x51baa1b8b1a5b5635163a152b13251325386
private theorem box12112_24_gram314_checked : box12112_24_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram314_run (by decide +kernel)

private def box12112_24_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram313_right.bind (run row12112Orientation.signs 15 0x51baa1b8a186a8b5b1a5b56381635163a152b832a63286326532b1326132))).map Grid.toRows)
private def box12112_24_gram315_run0 : Option (Grid 12) := box12112_24_gram315_run0Rows.map Grid.ofRows
private theorem box12112_24_gram315_run0_eq : (box12112_24_gram313_right.bind (run row12112Orientation.signs 15 0x51baa1b8a186a8b5b1a5b56381635163a152b832a63286326532b1326132)) = box12112_24_gram315_run0 := by decide +kernel

private theorem box12112_24_gram315_run : box12112_24_gram313_right.bind (run row12112Orientation.signs 15 0x51baa1b8a186a8b5b1a5b56381635163a152b832a63286326532b1326132) = box12112_24_gram315_run0 :=
  box12112_24_gram315_run0_eq

def box12112_24_gram315 : Tree 12 := .close 15 0x51baa1b8a186a8b5b1a5b56381635163a152b832a63286326532b1326132
private theorem box12112_24_gram315_checked : box12112_24_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram315_run (by decide +kernel)

def box12112_24_gram313 : Tree 12 := .split 29 0x5132a2b85386a8b5b873b563b263b372b2635163b372b8326532b263b3725386b173b263b372653281327283b263726381635382863261322130 3 6 (7441374756564) box12112_24_gram314 box12112_24_gram315
private theorem box12112_24_gram313_checked : box12112_24_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram313_run box12112_24_gram313_left_eq box12112_24_gram313_right_eq box12112_24_gram314_checked box12112_24_gram315_checked

private def box12112_24_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram312_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_24_gram316_run0 : Option (Grid 12) := box12112_24_gram316_run0Rows.map Grid.ofRows
private theorem box12112_24_gram316_run0_eq : (box12112_24_gram312_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram316_run0 := by decide +kernel

private theorem box12112_24_gram316_run : box12112_24_gram312_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram316_run0 :=
  box12112_24_gram316_run0_eq

private def box12112_24_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram316_run0 0 0 3 6 (7441374756564) false).map Grid.toRows)
private def box12112_24_gram316_left : Option (Grid 12) := box12112_24_gram316_leftRows.map Grid.ofRows
private theorem box12112_24_gram316_left_eq : splitChild? row12112Orientation.signs box12112_24_gram316_run0 0 0 3 6 (7441374756564) false = box12112_24_gram316_left := by decide +kernel

private def box12112_24_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram316_run0 0 0 3 6 (7441374756564) true).map Grid.toRows)
private def box12112_24_gram316_right : Option (Grid 12) := box12112_24_gram316_rightRows.map Grid.ofRows
private theorem box12112_24_gram316_right_eq : splitChild? row12112Orientation.signs box12112_24_gram316_run0 0 0 3 6 (7441374756564) true = box12112_24_gram316_right := by decide +kernel

private def box12112_24_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram316_left.bind (run row12112Orientation.signs 13 0xb372b263b372b263b163b3727283b26372637683816365326132))).map Grid.toRows)
private def box12112_24_gram317_run0 : Option (Grid 12) := box12112_24_gram317_run0Rows.map Grid.ofRows
private theorem box12112_24_gram317_run0_eq : (box12112_24_gram316_left.bind (run row12112Orientation.signs 13 0xb372b263b372b263b163b3727283b26372637683816365326132)) = box12112_24_gram317_run0 := by decide +kernel

private theorem box12112_24_gram317_run : box12112_24_gram316_left.bind (run row12112Orientation.signs 13 0xb372b263b372b263b163b3727283b26372637683816365326132) = box12112_24_gram317_run0 :=
  box12112_24_gram317_run0_eq

private def box12112_24_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram317_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram317_left : Option (Grid 12) := box12112_24_gram317_leftRows.map Grid.ofRows
private theorem box12112_24_gram317_left_eq : splitChild? row12112Orientation.signs box12112_24_gram317_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram317_left := by decide +kernel

private def box12112_24_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram317_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram317_right : Option (Grid 12) := box12112_24_gram317_rightRows.map Grid.ofRows
private theorem box12112_24_gram317_right_eq : splitChild? row12112Orientation.signs box12112_24_gram317_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram317_right := by decide +kernel

private def box12112_24_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram317_left.bind (run row12112Orientation.signs 7 0xa8b5a285b873b563b263b3727283))).map Grid.toRows)
private def box12112_24_gram318_run0 : Option (Grid 12) := box12112_24_gram318_run0Rows.map Grid.ofRows
private theorem box12112_24_gram318_run0_eq : (box12112_24_gram317_left.bind (run row12112Orientation.signs 7 0xa8b5a285b873b563b263b3727283)) = box12112_24_gram318_run0 := by decide +kernel

private theorem box12112_24_gram318_run : box12112_24_gram317_left.bind (run row12112Orientation.signs 7 0xa8b5a285b873b563b263b3727283) = box12112_24_gram318_run0 :=
  box12112_24_gram318_run0_eq

private def box12112_24_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram318_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram318_left : Option (Grid 12) := box12112_24_gram318_leftRows.map Grid.ofRows
private theorem box12112_24_gram318_left_eq : splitChild? row12112Orientation.signs box12112_24_gram318_run0 0 0 2 3 (45787195672647) false = box12112_24_gram318_left := by decide +kernel

private def box12112_24_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram318_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram318_right : Option (Grid 12) := box12112_24_gram318_rightRows.map Grid.ofRows
private theorem box12112_24_gram318_right_eq : splitChild? row12112Orientation.signs box12112_24_gram318_run0 0 0 2 3 (45787195672647) true = box12112_24_gram318_right := by decide +kernel

private def box12112_24_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram318_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram319_run0 : Option (Grid 12) := box12112_24_gram319_run0Rows.map Grid.ofRows
private theorem box12112_24_gram319_run0_eq : (box12112_24_gram318_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130)) = box12112_24_gram319_run0 := by decide +kernel

private theorem box12112_24_gram319_run : box12112_24_gram318_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130) = box12112_24_gram319_run0 :=
  box12112_24_gram319_run0_eq

def box12112_24_gram319 : Tree 12 := .close 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130
private theorem box12112_24_gram319_checked : box12112_24_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram319_run (by decide +kernel)

private def box12112_24_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram318_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram320_run0 : Option (Grid 12) := box12112_24_gram320_run0Rows.map Grid.ofRows
private theorem box12112_24_gram320_run0_eq : (box12112_24_gram318_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_24_gram320_run0 := by decide +kernel

private theorem box12112_24_gram320_run : box12112_24_gram318_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_24_gram320_run0 :=
  box12112_24_gram320_run0_eq

def box12112_24_gram320 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_24_gram320_checked : box12112_24_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram320_run (by decide +kernel)

def box12112_24_gram318 : Tree 12 := .split 7 0xa8b5a285b873b563b263b3727283 2 3 (45787195672647) box12112_24_gram319 box12112_24_gram320
private theorem box12112_24_gram318_checked : box12112_24_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram318_run box12112_24_gram318_left_eq box12112_24_gram318_right_eq box12112_24_gram319_checked box12112_24_gram320_checked

private def box12112_24_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram317_right.bind (run row12112Orientation.signs 21 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b563b26365825382b83286328132))).map Grid.toRows)
private def box12112_24_gram321_run0 : Option (Grid 12) := box12112_24_gram321_run0Rows.map Grid.ofRows
private theorem box12112_24_gram321_run0_eq : (box12112_24_gram317_right.bind (run row12112Orientation.signs 21 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b563b26365825382b83286328132)) = box12112_24_gram321_run0 := by decide +kernel

private theorem box12112_24_gram321_run : box12112_24_gram317_right.bind (run row12112Orientation.signs 21 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b563b26365825382b83286328132) = box12112_24_gram321_run0 :=
  box12112_24_gram321_run0_eq

def box12112_24_gram321 : Tree 12 := .close 21 0x21b7b1a5b563b263a182b3726532713251325386a8b5a2857283b873b563b26365825382b83286328132
private theorem box12112_24_gram321_checked : box12112_24_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram321_run (by decide +kernel)

def box12112_24_gram317 : Tree 12 := .split 13 0xb372b263b372b263b163b3727283b26372637683816365326132 2 8 (-128860601135486) box12112_24_gram318 box12112_24_gram321
private theorem box12112_24_gram317_checked : box12112_24_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram317_run box12112_24_gram317_left_eq box12112_24_gram317_right_eq box12112_24_gram318_checked box12112_24_gram321_checked

private def box12112_24_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram316_right.bind (run row12112Orientation.signs 14 0xb263b372b873b263b372b263b163b372728372637683b26386526532))).map Grid.toRows)
private def box12112_24_gram322_run0 : Option (Grid 12) := box12112_24_gram322_run0Rows.map Grid.ofRows
private theorem box12112_24_gram322_run0_eq : (box12112_24_gram316_right.bind (run row12112Orientation.signs 14 0xb263b372b873b263b372b263b163b372728372637683b26386526532)) = box12112_24_gram322_run0 := by decide +kernel

private theorem box12112_24_gram322_run : box12112_24_gram316_right.bind (run row12112Orientation.signs 14 0xb263b372b873b263b372b263b163b372728372637683b26386526532) = box12112_24_gram322_run0 :=
  box12112_24_gram322_run0_eq

private def box12112_24_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram322_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram322_left : Option (Grid 12) := box12112_24_gram322_leftRows.map Grid.ofRows
private theorem box12112_24_gram322_left_eq : splitChild? row12112Orientation.signs box12112_24_gram322_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram322_left := by decide +kernel

private def box12112_24_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram322_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram322_right : Option (Grid 12) := box12112_24_gram322_rightRows.map Grid.ofRows
private theorem box12112_24_gram322_right_eq : splitChild? row12112Orientation.signs box12112_24_gram322_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram322_right := by decide +kernel

private def box12112_24_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram322_left.bind (run row12112Orientation.signs 5 0xb263b372713272835382))).map Grid.toRows)
private def box12112_24_gram323_run0 : Option (Grid 12) := box12112_24_gram323_run0Rows.map Grid.ofRows
private theorem box12112_24_gram323_run0_eq : (box12112_24_gram322_left.bind (run row12112Orientation.signs 5 0xb263b372713272835382)) = box12112_24_gram323_run0 := by decide +kernel

private theorem box12112_24_gram323_run : box12112_24_gram322_left.bind (run row12112Orientation.signs 5 0xb263b372713272835382) = box12112_24_gram323_run0 :=
  box12112_24_gram323_run0_eq

private def box12112_24_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram323_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram323_left : Option (Grid 12) := box12112_24_gram323_leftRows.map Grid.ofRows
private theorem box12112_24_gram323_left_eq : splitChild? row12112Orientation.signs box12112_24_gram323_run0 0 0 2 3 (45787195672647) false = box12112_24_gram323_left := by decide +kernel

private def box12112_24_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram323_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram323_right : Option (Grid 12) := box12112_24_gram323_rightRows.map Grid.ofRows
private theorem box12112_24_gram323_right_eq : splitChild? row12112Orientation.signs box12112_24_gram323_run0 0 0 2 3 (45787195672647) true = box12112_24_gram323_right := by decide +kernel

private def box12112_24_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram323_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram324_run0 : Option (Grid 12) := box12112_24_gram324_run0Rows.map Grid.ofRows
private theorem box12112_24_gram324_run0_eq : (box12112_24_gram323_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130)) = box12112_24_gram324_run0 := by decide +kernel

private theorem box12112_24_gram324_run : box12112_24_gram323_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130) = box12112_24_gram324_run0 :=
  box12112_24_gram324_run0_eq

def box12112_24_gram324 : Tree 12 := .close 12 0xb1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_24_gram324_checked : box12112_24_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram324_run (by decide +kernel)

private def box12112_24_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram323_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram325_run0 : Option (Grid 12) := box12112_24_gram325_run0Rows.map Grid.ofRows
private theorem box12112_24_gram325_run0_eq : (box12112_24_gram323_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_24_gram325_run0 := by decide +kernel

private theorem box12112_24_gram325_run : box12112_24_gram323_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_24_gram325_run0 :=
  box12112_24_gram325_run0_eq

def box12112_24_gram325 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_24_gram325_checked : box12112_24_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram325_run (by decide +kernel)

def box12112_24_gram323 : Tree 12 := .split 5 0xb263b372713272835382 2 3 (45787195672647) box12112_24_gram324 box12112_24_gram325
private theorem box12112_24_gram323_checked : box12112_24_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram323_run box12112_24_gram323_left_eq box12112_24_gram323_right_eq box12112_24_gram324_checked box12112_24_gram325_checked

private def box12112_24_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram322_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632))).map Grid.toRows)
private def box12112_24_gram326_run0 : Option (Grid 12) := box12112_24_gram326_run0Rows.map Grid.ofRows
private theorem box12112_24_gram326_run0_eq : (box12112_24_gram322_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632)) = box12112_24_gram326_run0 := by decide +kernel

private theorem box12112_24_gram326_run : box12112_24_gram322_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632) = box12112_24_gram326_run0 :=
  box12112_24_gram326_run0_eq

def box12112_24_gram326 : Tree 12 := .close 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632
private theorem box12112_24_gram326_checked : box12112_24_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram326_run (by decide +kernel)

def box12112_24_gram322 : Tree 12 := .split 14 0xb263b372b873b263b372b263b163b372728372637683b26386526532 2 8 (-128860601135486) box12112_24_gram323 box12112_24_gram326
private theorem box12112_24_gram322_checked : box12112_24_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram322_run box12112_24_gram322_left_eq box12112_24_gram322_right_eq box12112_24_gram323_checked box12112_24_gram326_checked

def box12112_24_gram316 : Tree 12 := .split 1 0x2130 3 6 (7441374756564) box12112_24_gram317 box12112_24_gram322
private theorem box12112_24_gram316_checked : box12112_24_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram316_run box12112_24_gram316_left_eq box12112_24_gram316_right_eq box12112_24_gram317_checked box12112_24_gram322_checked

def box12112_24_gram312 : Tree 12 := .split 1 0x8652 2 3 (39387517609917) box12112_24_gram313 box12112_24_gram316
private theorem box12112_24_gram312_checked : box12112_24_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram312_run box12112_24_gram312_left_eq box12112_24_gram312_right_eq box12112_24_gram313_checked box12112_24_gram316_checked

def box12112_24_gram284 : Tree 12 := .split 4 0x5163516265326132 2 8 (-140224205541156) box12112_24_gram285 box12112_24_gram312
theorem box12112_24_gram284_checked : box12112_24_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram284_run box12112_24_gram284_left_eq box12112_24_gram284_right_eq box12112_24_gram285_checked box12112_24_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
