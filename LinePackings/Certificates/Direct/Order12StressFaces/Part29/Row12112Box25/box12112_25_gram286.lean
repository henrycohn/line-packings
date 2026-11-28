module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram222_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_25_gram286_run0 : Option (Grid 12) := box12112_25_gram286_run0Rows.map Grid.ofRows
private theorem box12112_25_gram286_run0_eq : (box12112_25_gram222_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_25_gram286_run0 := by decide +kernel

private theorem box12112_25_gram286_run : box12112_25_gram222_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_25_gram286_run0 :=
  box12112_25_gram286_run0_eq

private def box12112_25_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram286_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram286_left : Option (Grid 12) := box12112_25_gram286_leftRows.map Grid.ofRows
private theorem box12112_25_gram286_left_eq : splitChild? row12112Orientation.signs box12112_25_gram286_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram286_left := by decide +kernel

private def box12112_25_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram286_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram286_right : Option (Grid 12) := box12112_25_gram286_rightRows.map Grid.ofRows
private theorem box12112_25_gram286_right_eq : splitChild? row12112Orientation.signs box12112_25_gram286_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram286_right := by decide +kernel

private theorem box12112_25_gram287_run : box12112_25_gram286_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram286_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram286_left

private def box12112_25_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram286_left 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram287_left : Option (Grid 12) := box12112_25_gram287_leftRows.map Grid.ofRows
private theorem box12112_25_gram287_left_eq : splitChild? row12112Orientation.signs box12112_25_gram286_left 0 0 2 3 (39795909543796) false = box12112_25_gram287_left := by decide +kernel

private def box12112_25_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram286_left 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram287_right : Option (Grid 12) := box12112_25_gram287_rightRows.map Grid.ofRows
private theorem box12112_25_gram287_right_eq : splitChild? row12112Orientation.signs box12112_25_gram286_left 0 0 2 3 (39795909543796) true = box12112_25_gram287_right := by decide +kernel

private def box12112_25_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram287_left.bind (run row12112Orientation.signs 3 0x768372832130))).map Grid.toRows)
private def box12112_25_gram288_run0 : Option (Grid 12) := box12112_25_gram288_run0Rows.map Grid.ofRows
private theorem box12112_25_gram288_run0_eq : (box12112_25_gram287_left.bind (run row12112Orientation.signs 3 0x768372832130)) = box12112_25_gram288_run0 := by decide +kernel

private theorem box12112_25_gram288_run : box12112_25_gram287_left.bind (run row12112Orientation.signs 3 0x768372832130) = box12112_25_gram288_run0 :=
  box12112_25_gram288_run0_eq

private def box12112_25_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram288_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram288_left : Option (Grid 12) := box12112_25_gram288_leftRows.map Grid.ofRows
private theorem box12112_25_gram288_left_eq : splitChild? row12112Orientation.signs box12112_25_gram288_run0 0 0 3 6 (7877775931097) false = box12112_25_gram288_left := by decide +kernel

private def box12112_25_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram288_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram288_right : Option (Grid 12) := box12112_25_gram288_rightRows.map Grid.ofRows
private theorem box12112_25_gram288_right_eq : splitChild? row12112Orientation.signs box12112_25_gram288_run0 0 0 3 6 (7877775931097) true = box12112_25_gram288_right := by decide +kernel

private def box12112_25_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram288_left.bind (run row12112Orientation.signs 4 0x72857563b2637632))).map Grid.toRows)
private def box12112_25_gram289_run0 : Option (Grid 12) := box12112_25_gram289_run0Rows.map Grid.ofRows
private theorem box12112_25_gram289_run0_eq : (box12112_25_gram288_left.bind (run row12112Orientation.signs 4 0x72857563b2637632)) = box12112_25_gram289_run0 := by decide +kernel

private theorem box12112_25_gram289_run : box12112_25_gram288_left.bind (run row12112Orientation.signs 4 0x72857563b2637632) = box12112_25_gram289_run0 :=
  box12112_25_gram289_run0_eq

private def box12112_25_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram289_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram289_left : Option (Grid 12) := box12112_25_gram289_leftRows.map Grid.ofRows
private theorem box12112_25_gram289_left_eq : splitChild? row12112Orientation.signs box12112_25_gram289_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram289_left := by decide +kernel

private def box12112_25_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram289_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram289_right : Option (Grid 12) := box12112_25_gram289_rightRows.map Grid.ofRows
private theorem box12112_25_gram289_right_eq : splitChild? row12112Orientation.signs box12112_25_gram289_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram289_right := by decide +kernel

private def box12112_25_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram289_left.bind (run row12112Orientation.signs 25 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b165b263b37271327285b2637532b3877283b86350828632))).map Grid.toRows)
private def box12112_25_gram290_run0 : Option (Grid 12) := box12112_25_gram290_run0Rows.map Grid.ofRows
private theorem box12112_25_gram290_run0_eq : (box12112_25_gram289_left.bind (run row12112Orientation.signs 25 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b165b263b37271327285b2637532b3877283b86350828632)) = box12112_25_gram290_run0 := by decide +kernel

private theorem box12112_25_gram290_run : box12112_25_gram289_left.bind (run row12112Orientation.signs 25 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b165b263b37271327285b2637532b3877283b86350828632) = box12112_25_gram290_run0 :=
  box12112_25_gram290_run0_eq

private def box12112_25_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram290_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram290_left : Option (Grid 12) := box12112_25_gram290_leftRows.map Grid.ofRows
private theorem box12112_25_gram290_left_eq : splitChild? row12112Orientation.signs box12112_25_gram290_run0 0 0 2 3 (33465446947437) false = box12112_25_gram290_left := by decide +kernel

private def box12112_25_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram290_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram290_right : Option (Grid 12) := box12112_25_gram290_rightRows.map Grid.ofRows
private theorem box12112_25_gram290_right_eq : splitChild? row12112Orientation.signs box12112_25_gram290_run0 0 0 2 3 (33465446947437) true = box12112_25_gram290_right := by decide +kernel

private def box12112_25_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram290_left.bind (run row12112Orientation.signs 32 0x51bab1a4a15454bab43243104251405154bab372b432b1324251431054bab563b263b372405154bab563b263b37242107285b2635163b37275326532613251322130))).map Grid.toRows)
private def box12112_25_gram291_run0 : Option (Grid 12) := box12112_25_gram291_run0Rows.map Grid.ofRows
private theorem box12112_25_gram291_run0_eq : (box12112_25_gram290_left.bind (run row12112Orientation.signs 32 0x51bab1a4a15454bab43243104251405154bab372b432b1324251431054bab563b263b372405154bab563b263b37242107285b2635163b37275326532613251322130)) = box12112_25_gram291_run0 := by decide +kernel

private def box12112_25_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram291_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_25_gram291_run32 : Option (Grid 12) := box12112_25_gram291_run32Rows.map Grid.ofRows
private theorem box12112_25_gram291_run32_eq : (box12112_25_gram291_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_25_gram291_run32 := by decide +kernel

private theorem box12112_25_gram291_run : box12112_25_gram290_left.bind (run row12112Orientation.signs 33 0x51bab1a4a15454bab43243104251405154bab372b432b1324251431054bab563b263b372405154bab563b263b37242107285b2635163b37275326532613251322130) = box12112_25_gram291_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a4a15454bab43243104251405154bab372b432b1324251431054bab563b263b372405154bab563b263b37242107285b2635163b37275326532613251322130 box12112_25_gram291_run0_eq (box12112_25_gram291_run32_eq)

def box12112_25_gram291 : Tree 12 := .close 33 0x51bab1a4a15454bab43243104251405154bab372b432b1324251431054bab563b263b372405154bab563b263b37242107285b2635163b37275326532613251322130
private theorem box12112_25_gram291_checked : box12112_25_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram290_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram291_run (by decide +kernel)

private def box12112_25_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram290_right.bind (run row12112Orientation.signs 28 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130))).map Grid.toRows)
private def box12112_25_gram292_run0 : Option (Grid 12) := box12112_25_gram292_run0Rows.map Grid.ofRows
private theorem box12112_25_gram292_run0_eq : (box12112_25_gram290_right.bind (run row12112Orientation.signs 28 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130)) = box12112_25_gram292_run0 := by decide +kernel

private theorem box12112_25_gram292_run : box12112_25_gram290_right.bind (run row12112Orientation.signs 28 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130) = box12112_25_gram292_run0 :=
  box12112_25_gram292_run0_eq

def box12112_25_gram292 : Tree 12 := .close 28 0xa052a2b1a0515021a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130
private theorem box12112_25_gram292_checked : box12112_25_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram292_run (by decide +kernel)

def box12112_25_gram290 : Tree 12 := .split 25 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b165b263b37271327285b2637532b3877283b86350828632 2 3 (33465446947437) box12112_25_gram291 box12112_25_gram292
private theorem box12112_25_gram290_checked : box12112_25_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram290_run box12112_25_gram290_left_eq box12112_25_gram290_right_eq box12112_25_gram291_checked box12112_25_gram292_checked

private def box12112_25_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram289_right.bind (run row12112Orientation.signs 19 0xa253a3b5b563b372a3b6a285b263a653b372b263b372b263b163b372b263b372653272835382))).map Grid.toRows)
private def box12112_25_gram293_run0 : Option (Grid 12) := box12112_25_gram293_run0Rows.map Grid.ofRows
private theorem box12112_25_gram293_run0_eq : (box12112_25_gram289_right.bind (run row12112Orientation.signs 19 0xa253a3b5b563b372a3b6a285b263a653b372b263b372b263b163b372b263b372653272835382)) = box12112_25_gram293_run0 := by decide +kernel

private theorem box12112_25_gram293_run : box12112_25_gram289_right.bind (run row12112Orientation.signs 19 0xa253a3b5b563b372a3b6a285b263a653b372b263b372b263b163b372b263b372653272835382) = box12112_25_gram293_run0 :=
  box12112_25_gram293_run0_eq

private def box12112_25_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram293_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram293_left : Option (Grid 12) := box12112_25_gram293_leftRows.map Grid.ofRows
private theorem box12112_25_gram293_left_eq : splitChild? row12112Orientation.signs box12112_25_gram293_run0 0 0 2 3 (33465446947437) false = box12112_25_gram293_left := by decide +kernel

private def box12112_25_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram293_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram293_right : Option (Grid 12) := box12112_25_gram293_rightRows.map Grid.ofRows
private theorem box12112_25_gram293_right_eq : splitChild? row12112Orientation.signs box12112_25_gram293_run0 0 0 2 3 (33465446947437) true = box12112_25_gram293_right := by decide +kernel

private def box12112_25_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram293_left.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372a1526532b1325132a2b8a8b57283b873b563b26351635382b372b832653261322130))).map Grid.toRows)
private def box12112_25_gram294_run0 : Option (Grid 12) := box12112_25_gram294_run0Rows.map Grid.ofRows
private theorem box12112_25_gram294_run0_eq : (box12112_25_gram293_left.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372a1526532b1325132a2b8a8b57283b873b563b26351635382b372b832653261322130)) = box12112_25_gram294_run0 := by decide +kernel

private theorem box12112_25_gram294_run : box12112_25_gram293_left.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372a1526532b1325132a2b8a8b57283b873b563b26351635382b372b832653261322130) = box12112_25_gram294_run0 :=
  box12112_25_gram294_run0_eq

def box12112_25_gram294 : Tree 12 := .close 21 0x51bab1a5b563b372a1526532b1325132a2b8a8b57283b873b563b26351635382b372b832653261322130
private theorem box12112_25_gram294_checked : box12112_25_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram294_run (by decide +kernel)

private def box12112_25_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram293_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_25_gram295_run0 : Option (Grid 12) := box12112_25_gram295_run0Rows.map Grid.ofRows
private theorem box12112_25_gram295_run0_eq : (box12112_25_gram293_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_25_gram295_run0 := by decide +kernel

private theorem box12112_25_gram295_run : box12112_25_gram293_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_25_gram295_run0 :=
  box12112_25_gram295_run0_eq

def box12112_25_gram295 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_25_gram295_checked : box12112_25_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram295_run (by decide +kernel)

def box12112_25_gram293 : Tree 12 := .split 19 0xa253a3b5b563b372a3b6a285b263a653b372b263b372b263b163b372b263b372653272835382 2 3 (33465446947437) box12112_25_gram294 box12112_25_gram295
private theorem box12112_25_gram293_checked : box12112_25_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram293_run box12112_25_gram293_left_eq box12112_25_gram293_right_eq box12112_25_gram294_checked box12112_25_gram295_checked

def box12112_25_gram289 : Tree 12 := .split 4 0x72857563b2637632 2 8 (-151885685685653) box12112_25_gram290 box12112_25_gram293
private theorem box12112_25_gram289_checked : box12112_25_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram289_run box12112_25_gram289_left_eq box12112_25_gram289_right_eq box12112_25_gram290_checked box12112_25_gram293_checked

private def box12112_25_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram288_right.bind (run row12112Orientation.signs 17 0xb263b163b372b263b3727285b263b37275327285753272857563b263a63265326132))).map Grid.toRows)
private def box12112_25_gram296_run0 : Option (Grid 12) := box12112_25_gram296_run0Rows.map Grid.ofRows
private theorem box12112_25_gram296_run0_eq : (box12112_25_gram288_right.bind (run row12112Orientation.signs 17 0xb263b163b372b263b3727285b263b37275327285753272857563b263a63265326132)) = box12112_25_gram296_run0 := by decide +kernel

private theorem box12112_25_gram296_run : box12112_25_gram288_right.bind (run row12112Orientation.signs 17 0xb263b163b372b263b3727285b263b37275327285753272857563b263a63265326132) = box12112_25_gram296_run0 :=
  box12112_25_gram296_run0_eq

private def box12112_25_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram296_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram296_left : Option (Grid 12) := box12112_25_gram296_leftRows.map Grid.ofRows
private theorem box12112_25_gram296_left_eq : splitChild? row12112Orientation.signs box12112_25_gram296_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram296_left := by decide +kernel

private def box12112_25_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram296_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram296_right : Option (Grid 12) := box12112_25_gram296_rightRows.map Grid.ofRows
private theorem box12112_25_gram296_right_eq : splitChild? row12112Orientation.signs box12112_25_gram296_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram296_right := by decide +kernel

private def box12112_25_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram296_left.bind (run row12112Orientation.signs 13 0xb263b37271327285b263b37275327285b263b372753272835082))).map Grid.toRows)
private def box12112_25_gram297_run0 : Option (Grid 12) := box12112_25_gram297_run0Rows.map Grid.ofRows
private theorem box12112_25_gram297_run0_eq : (box12112_25_gram296_left.bind (run row12112Orientation.signs 13 0xb263b37271327285b263b37275327285b263b372753272835082)) = box12112_25_gram297_run0 := by decide +kernel

private theorem box12112_25_gram297_run : box12112_25_gram296_left.bind (run row12112Orientation.signs 13 0xb263b37271327285b263b37275327285b263b372753272835082) = box12112_25_gram297_run0 :=
  box12112_25_gram297_run0_eq

private def box12112_25_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram297_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram297_left : Option (Grid 12) := box12112_25_gram297_leftRows.map Grid.ofRows
private theorem box12112_25_gram297_left_eq : splitChild? row12112Orientation.signs box12112_25_gram297_run0 0 0 2 3 (33465446947437) false = box12112_25_gram297_left := by decide +kernel

private def box12112_25_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram297_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram297_right : Option (Grid 12) := box12112_25_gram297_rightRows.map Grid.ofRows
private theorem box12112_25_gram297_right_eq : splitChild? row12112Orientation.signs box12112_25_gram297_run0 0 0 2 3 (33465446947437) true = box12112_25_gram297_right := by decide +kernel

private def box12112_25_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram297_left.bind (run row12112Orientation.signs 32 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b563b263b3727532b43242514051421054ba72857283b563b2635163b37275326532613251322130))).map Grid.toRows)
private def box12112_25_gram298_run0 : Option (Grid 12) := box12112_25_gram298_run0Rows.map Grid.ofRows
private theorem box12112_25_gram298_run0_eq : (box12112_25_gram297_left.bind (run row12112Orientation.signs 32 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b563b263b3727532b43242514051421054ba72857283b563b2635163b37275326532613251322130)) = box12112_25_gram298_run0 := by decide +kernel

private def box12112_25_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram298_run0.bind (run row12112Orientation.signs 6 0x51bab1a4a154b563b372b432))).map Grid.toRows)
private def box12112_25_gram298_run32 : Option (Grid 12) := box12112_25_gram298_run32Rows.map Grid.ofRows
private theorem box12112_25_gram298_run32_eq : (box12112_25_gram298_run0.bind (run row12112Orientation.signs 6 0x51bab1a4a154b563b372b432)) = box12112_25_gram298_run32 := by decide +kernel

private theorem box12112_25_gram298_run : box12112_25_gram297_left.bind (run row12112Orientation.signs 38 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b563b263b3727532b43242514051421054ba72857283b563b2635163b37275326532613251322130) = box12112_25_gram298_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b563b263b3727532b43242514051421054ba72857283b563b2635163b37275326532613251322130 box12112_25_gram298_run0_eq (box12112_25_gram298_run32_eq)

def box12112_25_gram298 : Tree 12 := .close 38 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b563b263b3727532b43242514051421054ba72857283b563b2635163b37275326532613251322130
private theorem box12112_25_gram298_checked : box12112_25_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram298_run (by decide +kernel)

private def box12112_25_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram297_right.bind (run row12112Orientation.signs 12 0x805151bab1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram299_run0 : Option (Grid 12) := box12112_25_gram299_run0Rows.map Grid.ofRows
private theorem box12112_25_gram299_run0_eq : (box12112_25_gram297_right.bind (run row12112Orientation.signs 12 0x805151bab1a5a1949183b5639362b1328132513292712130)) = box12112_25_gram299_run0 := by decide +kernel

private theorem box12112_25_gram299_run : box12112_25_gram297_right.bind (run row12112Orientation.signs 12 0x805151bab1a5a1949183b5639362b1328132513292712130) = box12112_25_gram299_run0 :=
  box12112_25_gram299_run0_eq

def box12112_25_gram299 : Tree 12 := .close 12 0x805151bab1a5a1949183b5639362b1328132513292712130
private theorem box12112_25_gram299_checked : box12112_25_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram299_run (by decide +kernel)

def box12112_25_gram297 : Tree 12 := .split 13 0xb263b37271327285b263b37275327285b263b372753272835082 2 3 (33465446947437) box12112_25_gram298 box12112_25_gram299
private theorem box12112_25_gram297_checked : box12112_25_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram296_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram297_run box12112_25_gram297_left_eq box12112_25_gram297_right_eq box12112_25_gram298_checked box12112_25_gram299_checked

private def box12112_25_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram296_right.bind (run row12112Orientation.signs 18 0xb263a253b372a3b5b563b263b372a3b69286b2638163b37286327283b2635382b3728652))).map Grid.toRows)
private def box12112_25_gram300_run0 : Option (Grid 12) := box12112_25_gram300_run0Rows.map Grid.ofRows
private theorem box12112_25_gram300_run0_eq : (box12112_25_gram296_right.bind (run row12112Orientation.signs 18 0xb263a253b372a3b5b563b263b372a3b69286b2638163b37286327283b2635382b3728652)) = box12112_25_gram300_run0 := by decide +kernel

private theorem box12112_25_gram300_run : box12112_25_gram296_right.bind (run row12112Orientation.signs 18 0xb263a253b372a3b5b563b263b372a3b69286b2638163b37286327283b2635382b3728652) = box12112_25_gram300_run0 :=
  box12112_25_gram300_run0_eq

private def box12112_25_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram300_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram300_left : Option (Grid 12) := box12112_25_gram300_leftRows.map Grid.ofRows
private theorem box12112_25_gram300_left_eq : splitChild? row12112Orientation.signs box12112_25_gram300_run0 0 0 2 3 (33465446947437) false = box12112_25_gram300_left := by decide +kernel

private def box12112_25_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram300_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram300_right : Option (Grid 12) := box12112_25_gram300_rightRows.map Grid.ofRows
private theorem box12112_25_gram300_right_eq : splitChild? row12112Orientation.signs box12112_25_gram300_run0 0 0 2 3 (33465446947437) true = box12112_25_gram300_right := by decide +kernel

private def box12112_25_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram300_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b873b56381635163a6535382b372b83286326532b132813261322130))).map Grid.toRows)
private def box12112_25_gram301_run0 : Option (Grid 12) := box12112_25_gram301_run0Rows.map Grid.ofRows
private theorem box12112_25_gram301_run0_eq : (box12112_25_gram300_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b873b56381635163a6535382b372b83286326532b132813261322130)) = box12112_25_gram301_run0 := by decide +kernel

private theorem box12112_25_gram301_run : box12112_25_gram300_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b873b56381635163a6535382b372b83286326532b132813261322130) = box12112_25_gram301_run0 :=
  box12112_25_gram301_run0_eq

def box12112_25_gram301 : Tree 12 := .close 18 0x51baa1b8a186a8b5b873b56381635163a6535382b372b83286326532b132813261322130
private theorem box12112_25_gram301_checked : box12112_25_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram301_run (by decide +kernel)

private def box12112_25_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram300_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362a152b132813251322130))).map Grid.toRows)
private def box12112_25_gram302_run0 : Option (Grid 12) := box12112_25_gram302_run0Rows.map Grid.ofRows
private theorem box12112_25_gram302_run0_eq : (box12112_25_gram300_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362a152b132813251322130)) = box12112_25_gram302_run0 := by decide +kernel

private theorem box12112_25_gram302_run : box12112_25_gram300_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362a152b132813251322130) = box12112_25_gram302_run0 :=
  box12112_25_gram302_run0_eq

def box12112_25_gram302 : Tree 12 := .close 9 0xb1a5a19491839362a152b132813251322130
private theorem box12112_25_gram302_checked : box12112_25_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram302_run (by decide +kernel)

def box12112_25_gram300 : Tree 12 := .split 18 0xb263a253b372a3b5b563b263b372a3b69286b2638163b37286327283b2635382b3728652 2 3 (33465446947437) box12112_25_gram301 box12112_25_gram302
private theorem box12112_25_gram300_checked : box12112_25_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram296_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram300_run box12112_25_gram300_left_eq box12112_25_gram300_right_eq box12112_25_gram301_checked box12112_25_gram302_checked

def box12112_25_gram296 : Tree 12 := .split 17 0xb263b163b372b263b3727285b263b37275327285753272857563b263a63265326132 2 8 (-151885685685653) box12112_25_gram297 box12112_25_gram300
private theorem box12112_25_gram296_checked : box12112_25_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram296_run box12112_25_gram296_left_eq box12112_25_gram296_right_eq box12112_25_gram297_checked box12112_25_gram300_checked

def box12112_25_gram288 : Tree 12 := .split 3 0x768372832130 3 6 (7877775931097) box12112_25_gram289 box12112_25_gram296
private theorem box12112_25_gram288_checked : box12112_25_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram288_run box12112_25_gram288_left_eq box12112_25_gram288_right_eq box12112_25_gram289_checked box12112_25_gram296_checked

private def box12112_25_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram287_right.bind (run row12112Orientation.signs 15 0x75329271728575327285753271327285756376327283b162613251322130))).map Grid.toRows)
private def box12112_25_gram303_run0 : Option (Grid 12) := box12112_25_gram303_run0Rows.map Grid.ofRows
private theorem box12112_25_gram303_run0_eq : (box12112_25_gram287_right.bind (run row12112Orientation.signs 15 0x75329271728575327285753271327285756376327283b162613251322130)) = box12112_25_gram303_run0 := by decide +kernel

private theorem box12112_25_gram303_run : box12112_25_gram287_right.bind (run row12112Orientation.signs 15 0x75329271728575327285753271327285756376327283b162613251322130) = box12112_25_gram303_run0 :=
  box12112_25_gram303_run0_eq

private def box12112_25_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram303_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram303_left : Option (Grid 12) := box12112_25_gram303_leftRows.map Grid.ofRows
private theorem box12112_25_gram303_left_eq : splitChild? row12112Orientation.signs box12112_25_gram303_run0 0 0 3 6 (7877775931097) false = box12112_25_gram303_left := by decide +kernel

private def box12112_25_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram303_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram303_right : Option (Grid 12) := box12112_25_gram303_rightRows.map Grid.ofRows
private theorem box12112_25_gram303_right_eq : splitChild? row12112Orientation.signs box12112_25_gram303_run0 0 0 3 6 (7877775931097) true = box12112_25_gram303_right := by decide +kernel

private def box12112_25_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram303_left.bind (run row12112Orientation.signs 6 0x867350639362763261326032))).map Grid.toRows)
private def box12112_25_gram304_run0 : Option (Grid 12) := box12112_25_gram304_run0Rows.map Grid.ofRows
private theorem box12112_25_gram304_run0_eq : (box12112_25_gram303_left.bind (run row12112Orientation.signs 6 0x867350639362763261326032)) = box12112_25_gram304_run0 := by decide +kernel

private theorem box12112_25_gram304_run : box12112_25_gram303_left.bind (run row12112Orientation.signs 6 0x867350639362763261326032) = box12112_25_gram304_run0 :=
  box12112_25_gram304_run0_eq

private def box12112_25_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram304_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram304_left : Option (Grid 12) := box12112_25_gram304_leftRows.map Grid.ofRows
private theorem box12112_25_gram304_left_eq : splitChild? row12112Orientation.signs box12112_25_gram304_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram304_left := by decide +kernel

private def box12112_25_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram304_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram304_right : Option (Grid 12) := box12112_25_gram304_rightRows.map Grid.ofRows
private theorem box12112_25_gram304_right_eq : splitChild? row12112Orientation.signs box12112_25_gram304_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram304_right := by decide +kernel

private def box12112_25_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram304_left.bind (run row12112Orientation.signs 32 0x9461649064806198609881969086918393628052863281326132603250328691849193814081927190712130329861988196928691838673936276327132703284919271928672857283918371835382815286328132))).map Grid.toRows)
private def box12112_25_gram305_run0 : Option (Grid 12) := box12112_25_gram305_run0Rows.map Grid.ofRows
private theorem box12112_25_gram305_run0_eq : (box12112_25_gram304_left.bind (run row12112Orientation.signs 32 0x9461649064806198609881969086918393628052863281326132603250328691849193814081927190712130329861988196928691838673936276327132703284919271928672857283918371835382815286328132)) = box12112_25_gram305_run0 := by decide +kernel

private def box12112_25_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram305_run0.bind (run row12112Orientation.signs 11 0x94616490648061986098819690869183936280528632))).map Grid.toRows)
private def box12112_25_gram305_run32 : Option (Grid 12) := box12112_25_gram305_run32Rows.map Grid.ofRows
private theorem box12112_25_gram305_run32_eq : (box12112_25_gram305_run0.bind (run row12112Orientation.signs 11 0x94616490648061986098819690869183936280528632)) = box12112_25_gram305_run32 := by decide +kernel

private theorem box12112_25_gram305_run : box12112_25_gram304_left.bind (run row12112Orientation.signs 43 0x9461649064806198609881969086918393628052863281326132603250328691849193814081927190712130329861988196928691838673936276327132703284919271928672857283918371835382815286328132) = box12112_25_gram305_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x9461649064806198609881969086918393628052863281326132603250328691849193814081927190712130329861988196928691838673936276327132703284919271928672857283918371835382815286328132 box12112_25_gram305_run0_eq (box12112_25_gram305_run32_eq)

def box12112_25_gram305 : Tree 12 := .close 43 0x9461649064806198609881969086918393628052863281326132603250328691849193814081927190712130329861988196928691838673936276327132703284919271928672857283918371835382815286328132
private theorem box12112_25_gram305_checked : box12112_25_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram305_run (by decide +kernel)

private def box12112_25_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram304_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b063b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_25_gram306_run0 : Option (Grid 12) := box12112_25_gram306_run0Rows.map Grid.ofRows
private theorem box12112_25_gram306_run0_eq : (box12112_25_gram304_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b063b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_25_gram306_run0 := by decide +kernel

private theorem box12112_25_gram306_run : box12112_25_gram304_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b063b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_25_gram306_run0 :=
  box12112_25_gram306_run0_eq

private def box12112_25_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram306_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram306_left : Option (Grid 12) := box12112_25_gram306_leftRows.map Grid.ofRows
private theorem box12112_25_gram306_left_eq : splitChild? row12112Orientation.signs box12112_25_gram306_run0 0 0 2 3 (46126372140155) false = box12112_25_gram306_left := by decide +kernel

private def box12112_25_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram306_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram306_right : Option (Grid 12) := box12112_25_gram306_rightRows.map Grid.ofRows
private theorem box12112_25_gram306_right_eq : splitChild? row12112Orientation.signs box12112_25_gram306_run0 0 0 2 3 (46126372140155) true = box12112_25_gram306_right := by decide +kernel

private def box12112_25_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram306_left.bind (run row12112Orientation.signs 27 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a052805286326532b13281325132b03250322130))).map Grid.toRows)
private def box12112_25_gram307_run0 : Option (Grid 12) := box12112_25_gram307_run0Rows.map Grid.ofRows
private theorem box12112_25_gram307_run0_eq : (box12112_25_gram306_left.bind (run row12112Orientation.signs 27 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a052805286326532b13281325132b03250322130)) = box12112_25_gram307_run0 := by decide +kernel

private theorem box12112_25_gram307_run : box12112_25_gram306_left.bind (run row12112Orientation.signs 27 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a052805286326532b13281325132b03250322130) = box12112_25_gram307_run0 :=
  box12112_25_gram307_run0_eq

def box12112_25_gram307 : Tree 12 := .close 27 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a052805286326532b13281325132b03250322130
private theorem box12112_25_gram307_checked : box12112_25_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram306_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram307_run (by decide +kernel)

private def box12112_25_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram306_right.bind (run row12112Orientation.signs 23 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b8326532b13281325132b03250322130))).map Grid.toRows)
private def box12112_25_gram308_run0 : Option (Grid 12) := box12112_25_gram308_run0Rows.map Grid.ofRows
private theorem box12112_25_gram308_run0_eq : (box12112_25_gram306_right.bind (run row12112Orientation.signs 23 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b8326532b13281325132b03250322130)) = box12112_25_gram308_run0 := by decide +kernel

private theorem box12112_25_gram308_run : box12112_25_gram306_right.bind (run row12112Orientation.signs 23 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b8326532b13281325132b03250322130) = box12112_25_gram308_run0 :=
  box12112_25_gram308_run0_eq

def box12112_25_gram308 : Tree 12 := .close 23 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b8326532b13281325132b03250322130
private theorem box12112_25_gram308_checked : box12112_25_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram308_run (by decide +kernel)

def box12112_25_gram306 : Tree 12 := .split 19 0xb263b372b263b372b263b063b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (46126372140155) box12112_25_gram307 box12112_25_gram308
private theorem box12112_25_gram306_checked : box12112_25_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram304_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram306_run box12112_25_gram306_left_eq box12112_25_gram306_right_eq box12112_25_gram307_checked box12112_25_gram308_checked

def box12112_25_gram304 : Tree 12 := .split 6 0x867350639362763261326032 2 8 (-151885685685653) box12112_25_gram305 box12112_25_gram306
private theorem box12112_25_gram304_checked : box12112_25_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram303_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram304_run box12112_25_gram304_left_eq box12112_25_gram304_right_eq box12112_25_gram305_checked box12112_25_gram306_checked

private def box12112_25_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram303_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2639362))).map Grid.toRows)
private def box12112_25_gram309_run0 : Option (Grid 12) := box12112_25_gram309_run0Rows.map Grid.ofRows
private theorem box12112_25_gram309_run0_eq : (box12112_25_gram303_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2639362)) = box12112_25_gram309_run0 := by decide +kernel

private theorem box12112_25_gram309_run : box12112_25_gram303_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2639362) = box12112_25_gram309_run0 :=
  box12112_25_gram309_run0_eq

private def box12112_25_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram309_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram309_left : Option (Grid 12) := box12112_25_gram309_leftRows.map Grid.ofRows
private theorem box12112_25_gram309_left_eq : splitChild? row12112Orientation.signs box12112_25_gram309_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram309_left := by decide +kernel

private def box12112_25_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram309_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram309_right : Option (Grid 12) := box12112_25_gram309_rightRows.map Grid.ofRows
private theorem box12112_25_gram309_right_eq : splitChild? row12112Orientation.signs box12112_25_gram309_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram309_right := by decide +kernel

private def box12112_25_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram309_left.bind (run row12112Orientation.signs 22 0x51baa152a2b1b1a5b563b263b372a1726532b13271325120a2857285a19472839183b26353825082b3728132))).map Grid.toRows)
private def box12112_25_gram310_run0 : Option (Grid 12) := box12112_25_gram310_run0Rows.map Grid.ofRows
private theorem box12112_25_gram310_run0_eq : (box12112_25_gram309_left.bind (run row12112Orientation.signs 22 0x51baa152a2b1b1a5b563b263b372a1726532b13271325120a2857285a19472839183b26353825082b3728132)) = box12112_25_gram310_run0 := by decide +kernel

private theorem box12112_25_gram310_run : box12112_25_gram309_left.bind (run row12112Orientation.signs 22 0x51baa152a2b1b1a5b563b263b372a1726532b13271325120a2857285a19472839183b26353825082b3728132) = box12112_25_gram310_run0 :=
  box12112_25_gram310_run0_eq

def box12112_25_gram310 : Tree 12 := .close 22 0x51baa152a2b1b1a5b563b263b372a1726532b13271325120a2857285a19472839183b26353825082b3728132
private theorem box12112_25_gram310_checked : box12112_25_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram310_run (by decide +kernel)

private def box12112_25_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram309_right.bind (run row12112Orientation.signs 6 0xb372b263b372b263b3727285))).map Grid.toRows)
private def box12112_25_gram311_run0 : Option (Grid 12) := box12112_25_gram311_run0Rows.map Grid.ofRows
private theorem box12112_25_gram311_run0_eq : (box12112_25_gram309_right.bind (run row12112Orientation.signs 6 0xb372b263b372b263b3727285)) = box12112_25_gram311_run0 := by decide +kernel

private theorem box12112_25_gram311_run : box12112_25_gram309_right.bind (run row12112Orientation.signs 6 0xb372b263b372b263b3727285) = box12112_25_gram311_run0 :=
  box12112_25_gram311_run0_eq

private def box12112_25_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram311_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram311_left : Option (Grid 12) := box12112_25_gram311_leftRows.map Grid.ofRows
private theorem box12112_25_gram311_left_eq : splitChild? row12112Orientation.signs box12112_25_gram311_run0 0 0 2 3 (46126372140155) false = box12112_25_gram311_left := by decide +kernel

private def box12112_25_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram311_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram311_right : Option (Grid 12) := box12112_25_gram311_rightRows.map Grid.ofRows
private theorem box12112_25_gram311_right_eq : splitChild? row12112Orientation.signs box12112_25_gram311_run0 0 0 2 3 (46126372140155) true = box12112_25_gram311_right := by decide +kernel

private def box12112_25_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram311_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram312_run0 : Option (Grid 12) := box12112_25_gram312_run0Rows.map Grid.ofRows
private theorem box12112_25_gram312_run0_eq : (box12112_25_gram311_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_25_gram312_run0 := by decide +kernel

private theorem box12112_25_gram312_run : box12112_25_gram311_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_25_gram312_run0 :=
  box12112_25_gram312_run0_eq

def box12112_25_gram312 : Tree 12 := .close 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_25_gram312_checked : box12112_25_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram312_run (by decide +kernel)

private def box12112_25_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram311_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_25_gram313_run0 : Option (Grid 12) := box12112_25_gram313_run0Rows.map Grid.ofRows
private theorem box12112_25_gram313_run0_eq : (box12112_25_gram311_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130)) = box12112_25_gram313_run0 := by decide +kernel

private theorem box12112_25_gram313_run : box12112_25_gram311_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130) = box12112_25_gram313_run0 :=
  box12112_25_gram313_run0_eq

def box12112_25_gram313 : Tree 12 := .close 10 0x51bab1a5a1949183b5636532b132813251322130
private theorem box12112_25_gram313_checked : box12112_25_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram313_run (by decide +kernel)

def box12112_25_gram311 : Tree 12 := .split 6 0xb372b263b372b263b3727285 2 3 (46126372140155) box12112_25_gram312 box12112_25_gram313
private theorem box12112_25_gram311_checked : box12112_25_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram311_run box12112_25_gram311_left_eq box12112_25_gram311_right_eq box12112_25_gram312_checked box12112_25_gram313_checked

def box12112_25_gram309 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b372b2639362 2 8 (-151885685685653) box12112_25_gram310 box12112_25_gram311
private theorem box12112_25_gram309_checked : box12112_25_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram303_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram309_run box12112_25_gram309_left_eq box12112_25_gram309_right_eq box12112_25_gram310_checked box12112_25_gram311_checked

def box12112_25_gram303 : Tree 12 := .split 15 0x75329271728575327285753271327285756376327283b162613251322130 3 6 (7877775931097) box12112_25_gram304 box12112_25_gram309
private theorem box12112_25_gram303_checked : box12112_25_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram303_run box12112_25_gram303_left_eq box12112_25_gram303_right_eq box12112_25_gram304_checked box12112_25_gram309_checked

def box12112_25_gram287 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram288 box12112_25_gram303
private theorem box12112_25_gram287_checked : box12112_25_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram287_run box12112_25_gram287_left_eq box12112_25_gram287_right_eq box12112_25_gram288_checked box12112_25_gram303_checked

private theorem box12112_25_gram314_run : box12112_25_gram286_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram286_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram286_right

private def box12112_25_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram286_right 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram314_left : Option (Grid 12) := box12112_25_gram314_leftRows.map Grid.ofRows
private theorem box12112_25_gram314_left_eq : splitChild? row12112Orientation.signs box12112_25_gram286_right 0 0 2 3 (39795909543796) false = box12112_25_gram314_left := by decide +kernel

private def box12112_25_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram286_right 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram314_right : Option (Grid 12) := box12112_25_gram314_rightRows.map Grid.ofRows
private theorem box12112_25_gram314_right_eq : splitChild? row12112Orientation.signs box12112_25_gram286_right 0 0 2 3 (39795909543796) true = box12112_25_gram314_right := by decide +kernel

private def box12112_25_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram314_left.bind (run row12112Orientation.signs 20 0xa2b85386a8b576b3b873b563b372b832b263b372b263b3728632b1657283b2637263865265322130))).map Grid.toRows)
private def box12112_25_gram315_run0 : Option (Grid 12) := box12112_25_gram315_run0Rows.map Grid.ofRows
private theorem box12112_25_gram315_run0_eq : (box12112_25_gram314_left.bind (run row12112Orientation.signs 20 0xa2b85386a8b576b3b873b563b372b832b263b372b263b3728632b1657283b2637263865265322130)) = box12112_25_gram315_run0 := by decide +kernel

private theorem box12112_25_gram315_run : box12112_25_gram314_left.bind (run row12112Orientation.signs 20 0xa2b85386a8b576b3b873b563b372b832b263b372b263b3728632b1657283b2637263865265322130) = box12112_25_gram315_run0 :=
  box12112_25_gram315_run0_eq

private def box12112_25_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram315_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram315_left : Option (Grid 12) := box12112_25_gram315_leftRows.map Grid.ofRows
private theorem box12112_25_gram315_left_eq : splitChild? row12112Orientation.signs box12112_25_gram315_run0 0 0 3 6 (7877775931097) false = box12112_25_gram315_left := by decide +kernel

private def box12112_25_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram315_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram315_right : Option (Grid 12) := box12112_25_gram315_rightRows.map Grid.ofRows
private theorem box12112_25_gram315_right_eq : splitChild? row12112Orientation.signs box12112_25_gram315_run0 0 0 3 6 (7877775931097) true = box12112_25_gram315_right := by decide +kernel

private def box12112_25_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram315_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a15275326532b1325132a2b85386a8b576b3b563b263816365326132))).map Grid.toRows)
private def box12112_25_gram316_run0 : Option (Grid 12) := box12112_25_gram316_run0Rows.map Grid.ofRows
private theorem box12112_25_gram316_run0_eq : (box12112_25_gram315_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a15275326532b1325132a2b85386a8b576b3b563b263816365326132)) = box12112_25_gram316_run0 := by decide +kernel

private theorem box12112_25_gram316_run : box12112_25_gram315_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a15275326532b1325132a2b85386a8b576b3b563b263816365326132) = box12112_25_gram316_run0 :=
  box12112_25_gram316_run0_eq

def box12112_25_gram316 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a15275326532b1325132a2b85386a8b576b3b563b263816365326132
private theorem box12112_25_gram316_checked : box12112_25_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram316_run (by decide +kernel)

private def box12112_25_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram315_right.bind (run row12112Orientation.signs 18 0x51baa1b8b1a5b873b5635163b372b1325386a186a8b5b56372638163a632863265326132))).map Grid.toRows)
private def box12112_25_gram317_run0 : Option (Grid 12) := box12112_25_gram317_run0Rows.map Grid.ofRows
private theorem box12112_25_gram317_run0_eq : (box12112_25_gram315_right.bind (run row12112Orientation.signs 18 0x51baa1b8b1a5b873b5635163b372b1325386a186a8b5b56372638163a632863265326132)) = box12112_25_gram317_run0 := by decide +kernel

private theorem box12112_25_gram317_run : box12112_25_gram315_right.bind (run row12112Orientation.signs 18 0x51baa1b8b1a5b873b5635163b372b1325386a186a8b5b56372638163a632863265326132) = box12112_25_gram317_run0 :=
  box12112_25_gram317_run0_eq

def box12112_25_gram317 : Tree 12 := .close 18 0x51baa1b8b1a5b873b5635163b372b1325386a186a8b5b56372638163a632863265326132
private theorem box12112_25_gram317_checked : box12112_25_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram317_run (by decide +kernel)

def box12112_25_gram315 : Tree 12 := .split 20 0xa2b85386a8b576b3b873b563b372b832b263b372b263b3728632b1657283b2637263865265322130 3 6 (7877775931097) box12112_25_gram316 box12112_25_gram317
private theorem box12112_25_gram315_checked : box12112_25_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram315_run box12112_25_gram315_left_eq box12112_25_gram315_right_eq box12112_25_gram316_checked box12112_25_gram317_checked

private def box12112_25_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram314_right.bind (run row12112Orientation.signs 4 0xb162865261322130))).map Grid.toRows)
private def box12112_25_gram318_run0 : Option (Grid 12) := box12112_25_gram318_run0Rows.map Grid.ofRows
private theorem box12112_25_gram318_run0_eq : (box12112_25_gram314_right.bind (run row12112Orientation.signs 4 0xb162865261322130)) = box12112_25_gram318_run0 := by decide +kernel

private theorem box12112_25_gram318_run : box12112_25_gram314_right.bind (run row12112Orientation.signs 4 0xb162865261322130) = box12112_25_gram318_run0 :=
  box12112_25_gram318_run0_eq

private def box12112_25_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram318_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram318_left : Option (Grid 12) := box12112_25_gram318_leftRows.map Grid.ofRows
private theorem box12112_25_gram318_left_eq : splitChild? row12112Orientation.signs box12112_25_gram318_run0 0 0 3 6 (7877775931097) false = box12112_25_gram318_left := by decide +kernel

private def box12112_25_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram318_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram318_right : Option (Grid 12) := box12112_25_gram318_rightRows.map Grid.ofRows
private theorem box12112_25_gram318_right_eq : splitChild? row12112Orientation.signs box12112_25_gram318_run0 0 0 3 6 (7877775931097) true = box12112_25_gram318_right := by decide +kernel

private def box12112_25_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram318_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372728372637683b263816365326132))).map Grid.toRows)
private def box12112_25_gram319_run0 : Option (Grid 12) := box12112_25_gram319_run0Rows.map Grid.ofRows
private theorem box12112_25_gram319_run0_eq : (box12112_25_gram318_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372728372637683b263816365326132)) = box12112_25_gram319_run0 := by decide +kernel

private theorem box12112_25_gram319_run : box12112_25_gram318_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372728372637683b263816365326132) = box12112_25_gram319_run0 :=
  box12112_25_gram319_run0_eq

private def box12112_25_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram319_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram319_left : Option (Grid 12) := box12112_25_gram319_leftRows.map Grid.ofRows
private theorem box12112_25_gram319_left_eq : splitChild? row12112Orientation.signs box12112_25_gram319_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram319_left := by decide +kernel

private def box12112_25_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram319_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram319_right : Option (Grid 12) := box12112_25_gram319_rightRows.map Grid.ofRows
private theorem box12112_25_gram319_right_eq : splitChild? row12112Orientation.signs box12112_25_gram319_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram319_right := by decide +kernel

private def box12112_25_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram319_left.bind (run row12112Orientation.signs 10 0xa8b5a285b873b563b263b372b832b263b3727283))).map Grid.toRows)
private def box12112_25_gram320_run0 : Option (Grid 12) := box12112_25_gram320_run0Rows.map Grid.ofRows
private theorem box12112_25_gram320_run0_eq : (box12112_25_gram319_left.bind (run row12112Orientation.signs 10 0xa8b5a285b873b563b263b372b832b263b3727283)) = box12112_25_gram320_run0 := by decide +kernel

private theorem box12112_25_gram320_run : box12112_25_gram319_left.bind (run row12112Orientation.signs 10 0xa8b5a285b873b563b263b372b832b263b3727283) = box12112_25_gram320_run0 :=
  box12112_25_gram320_run0_eq

private def box12112_25_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram320_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram320_left : Option (Grid 12) := box12112_25_gram320_leftRows.map Grid.ofRows
private theorem box12112_25_gram320_left_eq : splitChild? row12112Orientation.signs box12112_25_gram320_run0 0 0 2 3 (46126372140155) false = box12112_25_gram320_left := by decide +kernel

private def box12112_25_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram320_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram320_right : Option (Grid 12) := box12112_25_gram320_rightRows.map Grid.ofRows
private theorem box12112_25_gram320_right_eq : splitChild? row12112Orientation.signs box12112_25_gram320_run0 0 0 2 3 (46126372140155) true = box12112_25_gram320_right := by decide +kernel

private def box12112_25_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram320_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram321_run0 : Option (Grid 12) := box12112_25_gram321_run0Rows.map Grid.ofRows
private theorem box12112_25_gram321_run0_eq : (box12112_25_gram320_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130)) = box12112_25_gram321_run0 := by decide +kernel

private theorem box12112_25_gram321_run : box12112_25_gram320_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130) = box12112_25_gram321_run0 :=
  box12112_25_gram321_run0_eq

def box12112_25_gram321 : Tree 12 := .close 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130
private theorem box12112_25_gram321_checked : box12112_25_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram320_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram321_run (by decide +kernel)

private def box12112_25_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram320_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram322_run0 : Option (Grid 12) := box12112_25_gram322_run0Rows.map Grid.ofRows
private theorem box12112_25_gram322_run0_eq : (box12112_25_gram320_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_25_gram322_run0 := by decide +kernel

private theorem box12112_25_gram322_run : box12112_25_gram320_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_25_gram322_run0 :=
  box12112_25_gram322_run0_eq

def box12112_25_gram322 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_25_gram322_checked : box12112_25_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram320_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram322_run (by decide +kernel)

def box12112_25_gram320 : Tree 12 := .split 10 0xa8b5a285b873b563b263b372b832b263b3727283 2 3 (46126372140155) box12112_25_gram321 box12112_25_gram322
private theorem box12112_25_gram320_checked : box12112_25_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram319_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram320_run box12112_25_gram320_left_eq box12112_25_gram320_right_eq box12112_25_gram321_checked box12112_25_gram322_checked

private def box12112_25_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram319_right.bind (run row12112Orientation.signs 28 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b3726532b1325132a3b65386a8b5a2857283b873b563b26365825382b372b83286328132))).map Grid.toRows)
private def box12112_25_gram323_run0 : Option (Grid 12) := box12112_25_gram323_run0Rows.map Grid.ofRows
private theorem box12112_25_gram323_run0_eq : (box12112_25_gram319_right.bind (run row12112Orientation.signs 28 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b3726532b1325132a3b65386a8b5a2857283b873b563b26365825382b372b83286328132)) = box12112_25_gram323_run0 := by decide +kernel

private theorem box12112_25_gram323_run : box12112_25_gram319_right.bind (run row12112Orientation.signs 28 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b3726532b1325132a3b65386a8b5a2857283b873b563b26365825382b372b83286328132) = box12112_25_gram323_run0 :=
  box12112_25_gram323_run0_eq

def box12112_25_gram323 : Tree 12 := .close 28 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b3726532b1325132a3b65386a8b5a2857283b873b563b26365825382b372b83286328132
private theorem box12112_25_gram323_checked : box12112_25_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram323_run (by decide +kernel)

def box12112_25_gram319 : Tree 12 := .split 11 0xb263b372b263b372728372637683b263816365326132 2 8 (-129203739988457) box12112_25_gram320 box12112_25_gram323
private theorem box12112_25_gram319_checked : box12112_25_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram318_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram319_run box12112_25_gram319_left_eq box12112_25_gram319_right_eq box12112_25_gram320_checked box12112_25_gram323_checked

private def box12112_25_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram318_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372728372637683b26386526532))).map Grid.toRows)
private def box12112_25_gram324_run0 : Option (Grid 12) := box12112_25_gram324_run0Rows.map Grid.ofRows
private theorem box12112_25_gram324_run0_eq : (box12112_25_gram318_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372728372637683b26386526532)) = box12112_25_gram324_run0 := by decide +kernel

private theorem box12112_25_gram324_run : box12112_25_gram318_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372728372637683b26386526532) = box12112_25_gram324_run0 :=
  box12112_25_gram324_run0_eq

private def box12112_25_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram324_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram324_left : Option (Grid 12) := box12112_25_gram324_leftRows.map Grid.ofRows
private theorem box12112_25_gram324_left_eq : splitChild? row12112Orientation.signs box12112_25_gram324_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram324_left := by decide +kernel

private def box12112_25_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram324_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram324_right : Option (Grid 12) := box12112_25_gram324_rightRows.map Grid.ofRows
private theorem box12112_25_gram324_right_eq : splitChild? row12112Orientation.signs box12112_25_gram324_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram324_right := by decide +kernel

private def box12112_25_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram324_left.bind (run row12112Orientation.signs 8 0xa285a8b5b873b563b263b37271327283))).map Grid.toRows)
private def box12112_25_gram325_run0 : Option (Grid 12) := box12112_25_gram325_run0Rows.map Grid.ofRows
private theorem box12112_25_gram325_run0_eq : (box12112_25_gram324_left.bind (run row12112Orientation.signs 8 0xa285a8b5b873b563b263b37271327283)) = box12112_25_gram325_run0 := by decide +kernel

private theorem box12112_25_gram325_run : box12112_25_gram324_left.bind (run row12112Orientation.signs 8 0xa285a8b5b873b563b263b37271327283) = box12112_25_gram325_run0 :=
  box12112_25_gram325_run0_eq

private def box12112_25_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram325_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram325_left : Option (Grid 12) := box12112_25_gram325_leftRows.map Grid.ofRows
private theorem box12112_25_gram325_left_eq : splitChild? row12112Orientation.signs box12112_25_gram325_run0 0 0 2 3 (46126372140155) false = box12112_25_gram325_left := by decide +kernel

private def box12112_25_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram325_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram325_right : Option (Grid 12) := box12112_25_gram325_rightRows.map Grid.ofRows
private theorem box12112_25_gram325_right_eq : splitChild? row12112Orientation.signs box12112_25_gram325_run0 0 0 2 3 (46126372140155) true = box12112_25_gram325_right := by decide +kernel

private def box12112_25_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram325_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram326_run0 : Option (Grid 12) := box12112_25_gram326_run0Rows.map Grid.ofRows
private theorem box12112_25_gram326_run0_eq : (box12112_25_gram325_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130)) = box12112_25_gram326_run0 := by decide +kernel

private theorem box12112_25_gram326_run : box12112_25_gram325_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130) = box12112_25_gram326_run0 :=
  box12112_25_gram326_run0_eq

def box12112_25_gram326 : Tree 12 := .close 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130
private theorem box12112_25_gram326_checked : box12112_25_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram325_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram326_run (by decide +kernel)

private def box12112_25_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram325_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram327_run0 : Option (Grid 12) := box12112_25_gram327_run0Rows.map Grid.ofRows
private theorem box12112_25_gram327_run0_eq : (box12112_25_gram325_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_25_gram327_run0 := by decide +kernel

private theorem box12112_25_gram327_run : box12112_25_gram325_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_25_gram327_run0 :=
  box12112_25_gram327_run0_eq

def box12112_25_gram327 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_25_gram327_checked : box12112_25_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram325_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram327_run (by decide +kernel)

def box12112_25_gram325 : Tree 12 := .split 8 0xa285a8b5b873b563b263b37271327283 2 3 (46126372140155) box12112_25_gram326 box12112_25_gram327
private theorem box12112_25_gram325_checked : box12112_25_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram324_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram325_run box12112_25_gram325_left_eq box12112_25_gram325_right_eq box12112_25_gram326_checked box12112_25_gram327_checked

private def box12112_25_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram324_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b873b5635382b372b8328632))).map Grid.toRows)
private def box12112_25_gram328_run0 : Option (Grid 12) := box12112_25_gram328_run0Rows.map Grid.ofRows
private theorem box12112_25_gram328_run0_eq : (box12112_25_gram324_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b873b5635382b372b8328632)) = box12112_25_gram328_run0 := by decide +kernel

private theorem box12112_25_gram328_run : box12112_25_gram324_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b873b5635382b372b8328632) = box12112_25_gram328_run0 :=
  box12112_25_gram328_run0_eq

def box12112_25_gram328 : Tree 12 := .close 18 0x21b7b1a5b563b372a152653271325132a2b85386a8b57283b873b5635382b372b8328632
private theorem box12112_25_gram328_checked : box12112_25_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram324_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram328_run (by decide +kernel)

def box12112_25_gram324 : Tree 12 := .split 10 0xb263b372b263b372728372637683b26386526532 2 8 (-129203739988457) box12112_25_gram325 box12112_25_gram328
private theorem box12112_25_gram324_checked : box12112_25_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram318_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram324_run box12112_25_gram324_left_eq box12112_25_gram324_right_eq box12112_25_gram325_checked box12112_25_gram328_checked

def box12112_25_gram318 : Tree 12 := .split 4 0xb162865261322130 3 6 (7877775931097) box12112_25_gram319 box12112_25_gram324
private theorem box12112_25_gram318_checked : box12112_25_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram314_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram318_run box12112_25_gram318_left_eq box12112_25_gram318_right_eq box12112_25_gram319_checked box12112_25_gram324_checked

def box12112_25_gram314 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram315 box12112_25_gram318
private theorem box12112_25_gram314_checked : box12112_25_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram314_run box12112_25_gram314_left_eq box12112_25_gram314_right_eq box12112_25_gram315_checked box12112_25_gram318_checked

def box12112_25_gram286 : Tree 12 := .split 4 0x5163516265326132 2 8 (-140544712837055) box12112_25_gram287 box12112_25_gram314
theorem box12112_25_gram286_checked : box12112_25_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram286_run box12112_25_gram286_left_eq box12112_25_gram286_right_eq box12112_25_gram287_checked box12112_25_gram314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
