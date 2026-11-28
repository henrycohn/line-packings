module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram287_run : box12112_26_gram286_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram286_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram286_left

private def box12112_26_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram286_left 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram287_left : Option (Grid 12) := box12112_26_gram287_leftRows.map Grid.ofRows
private theorem box12112_26_gram287_left_eq : splitChild? row12112Orientation.signs box12112_26_gram286_left 0 0 2 3 (40203911896087) false = box12112_26_gram287_left := by decide +kernel

private def box12112_26_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram286_left 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram287_right : Option (Grid 12) := box12112_26_gram287_rightRows.map Grid.ofRows
private theorem box12112_26_gram287_right_eq : splitChild? row12112Orientation.signs box12112_26_gram286_left 0 0 2 3 (40203911896087) true = box12112_26_gram287_right := by decide +kernel

private def box12112_26_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram287_left.bind (run row12112Orientation.signs 3 0x768372832130))).map Grid.toRows)
private def box12112_26_gram288_run0 : Option (Grid 12) := box12112_26_gram288_run0Rows.map Grid.ofRows
private theorem box12112_26_gram288_run0_eq : (box12112_26_gram287_left.bind (run row12112Orientation.signs 3 0x768372832130)) = box12112_26_gram288_run0 := by decide +kernel

private theorem box12112_26_gram288_run : box12112_26_gram287_left.bind (run row12112Orientation.signs 3 0x768372832130) = box12112_26_gram288_run0 :=
  box12112_26_gram288_run0_eq

private def box12112_26_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram288_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram288_left : Option (Grid 12) := box12112_26_gram288_leftRows.map Grid.ofRows
private theorem box12112_26_gram288_left_eq : splitChild? row12112Orientation.signs box12112_26_gram288_run0 0 0 3 6 (8315320747142) false = box12112_26_gram288_left := by decide +kernel

private def box12112_26_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram288_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram288_right : Option (Grid 12) := box12112_26_gram288_rightRows.map Grid.ofRows
private theorem box12112_26_gram288_right_eq : splitChild? row12112Orientation.signs box12112_26_gram288_run0 0 0 3 6 (8315320747142) true = box12112_26_gram288_right := by decide +kernel

private def box12112_26_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram288_left.bind (run row12112Orientation.signs 5 0x72857563763265326132))).map Grid.toRows)
private def box12112_26_gram289_run0 : Option (Grid 12) := box12112_26_gram289_run0Rows.map Grid.ofRows
private theorem box12112_26_gram289_run0_eq : (box12112_26_gram288_left.bind (run row12112Orientation.signs 5 0x72857563763265326132)) = box12112_26_gram289_run0 := by decide +kernel

private theorem box12112_26_gram289_run : box12112_26_gram288_left.bind (run row12112Orientation.signs 5 0x72857563763265326132) = box12112_26_gram289_run0 :=
  box12112_26_gram289_run0_eq

private def box12112_26_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram289_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram289_left : Option (Grid 12) := box12112_26_gram289_leftRows.map Grid.ofRows
private theorem box12112_26_gram289_left_eq : splitChild? row12112Orientation.signs box12112_26_gram289_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram289_left := by decide +kernel

private def box12112_26_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram289_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram289_right : Option (Grid 12) := box12112_26_gram289_rightRows.map Grid.ofRows
private theorem box12112_26_gram289_right_eq : splitChild? row12112Orientation.signs box12112_26_gram289_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram289_right := by decide +kernel

private def box12112_26_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram289_left.bind (run row12112Orientation.signs 27 0xa3b7b263b372b263b372b263b372b263b372b263b163b372b263b37271327285b263b37275327285b2637532b3877283b86350828632))).map Grid.toRows)
private def box12112_26_gram290_run0 : Option (Grid 12) := box12112_26_gram290_run0Rows.map Grid.ofRows
private theorem box12112_26_gram290_run0_eq : (box12112_26_gram289_left.bind (run row12112Orientation.signs 27 0xa3b7b263b372b263b372b263b372b263b372b263b163b372b263b37271327285b263b37275327285b2637532b3877283b86350828632)) = box12112_26_gram290_run0 := by decide +kernel

private theorem box12112_26_gram290_run : box12112_26_gram289_left.bind (run row12112Orientation.signs 27 0xa3b7b263b372b263b372b263b372b263b372b263b163b372b263b37271327285b263b37275327285b2637532b3877283b86350828632) = box12112_26_gram290_run0 :=
  box12112_26_gram290_run0_eq

private def box12112_26_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram290_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram290_left : Option (Grid 12) := box12112_26_gram290_leftRows.map Grid.ofRows
private theorem box12112_26_gram290_left_eq : splitChild? row12112Orientation.signs box12112_26_gram290_run0 0 0 2 3 (33943101999207) false = box12112_26_gram290_left := by decide +kernel

private def box12112_26_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram290_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram290_right : Option (Grid 12) := box12112_26_gram290_rightRows.map Grid.ofRows
private theorem box12112_26_gram290_right_eq : splitChild? row12112Orientation.signs box12112_26_gram290_run0 0 0 2 3 (33943101999207) true = box12112_26_gram290_right := by decide +kernel

private def box12112_26_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram290_left.bind (run row12112Orientation.signs 19 0x405154bab563b3727285b263b3727532421072857283b2635163b37275326532613251322130))).map Grid.toRows)
private def box12112_26_gram291_run0 : Option (Grid 12) := box12112_26_gram291_run0Rows.map Grid.ofRows
private theorem box12112_26_gram291_run0_eq : (box12112_26_gram290_left.bind (run row12112Orientation.signs 19 0x405154bab563b3727285b263b3727532421072857283b2635163b37275326532613251322130)) = box12112_26_gram291_run0 := by decide +kernel

private theorem box12112_26_gram291_run : box12112_26_gram290_left.bind (run row12112Orientation.signs 19 0x405154bab563b3727285b263b3727532421072857283b2635163b37275326532613251322130) = box12112_26_gram291_run0 :=
  box12112_26_gram291_run0_eq

private def box12112_26_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram291_run0 0 0 3 6 (2419439949055) false).map Grid.toRows)
private def box12112_26_gram291_left : Option (Grid 12) := box12112_26_gram291_leftRows.map Grid.ofRows
private theorem box12112_26_gram291_left_eq : splitChild? row12112Orientation.signs box12112_26_gram291_run0 0 0 3 6 (2419439949055) false = box12112_26_gram291_left := by decide +kernel

private def box12112_26_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram291_run0 0 0 3 6 (2419439949055) true).map Grid.toRows)
private def box12112_26_gram291_right : Option (Grid 12) := box12112_26_gram291_rightRows.map Grid.ofRows
private theorem box12112_26_gram291_right_eq : splitChild? row12112Orientation.signs box12112_26_gram291_run0 0 0 3 6 (2419439949055) true = box12112_26_gram291_right := by decide +kernel

private def box12112_26_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram291_left.bind (run row12112Orientation.signs 31 0xb1a4a154b4636453431054bab432b132423140314310b26343b2b3724251405154ba7285b263b372b432425154bab5637563b26351637632653261324310))).map Grid.toRows)
private def box12112_26_gram292_run0 : Option (Grid 12) := box12112_26_gram292_run0Rows.map Grid.ofRows
private theorem box12112_26_gram292_run0_eq : (box12112_26_gram291_left.bind (run row12112Orientation.signs 31 0xb1a4a154b4636453431054bab432b132423140314310b26343b2b3724251405154ba7285b263b372b432425154bab5637563b26351637632653261324310)) = box12112_26_gram292_run0 := by decide +kernel

private theorem box12112_26_gram292_run : box12112_26_gram291_left.bind (run row12112Orientation.signs 31 0xb1a4a154b4636453431054bab432b132423140314310b26343b2b3724251405154ba7285b263b372b432425154bab5637563b26351637632653261324310) = box12112_26_gram292_run0 :=
  box12112_26_gram292_run0_eq

def box12112_26_gram292 : Tree 12 := .close 31 0xb1a4a154b4636453431054bab432b132423140314310b26343b2b3724251405154ba7285b263b372b432425154bab5637563b26351637632653261324310
private theorem box12112_26_gram292_checked : box12112_26_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram292_run (by decide +kernel)

private def box12112_26_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram291_right.bind (run row12112Orientation.signs 32 0x51baa1b88196a8b5b1a46194917474b2a142b4327432b132743164314231431043b24251405154ba9172b432425154ba9286b863b563b2638163516350628652653261324310))).map Grid.toRows)
private def box12112_26_gram293_run0 : Option (Grid 12) := box12112_26_gram293_run0Rows.map Grid.ofRows
private theorem box12112_26_gram293_run0_eq : (box12112_26_gram291_right.bind (run row12112Orientation.signs 32 0x51baa1b88196a8b5b1a46194917474b2a142b4327432b132743164314231431043b24251405154ba9172b432425154ba9286b863b563b2638163516350628652653261324310)) = box12112_26_gram293_run0 := by decide +kernel

private def box12112_26_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram293_run0.bind (run row12112Orientation.signs 3 0x51baa1b88196))).map Grid.toRows)
private def box12112_26_gram293_run32 : Option (Grid 12) := box12112_26_gram293_run32Rows.map Grid.ofRows
private theorem box12112_26_gram293_run32_eq : (box12112_26_gram293_run0.bind (run row12112Orientation.signs 3 0x51baa1b88196)) = box12112_26_gram293_run32 := by decide +kernel

private theorem box12112_26_gram293_run : box12112_26_gram291_right.bind (run row12112Orientation.signs 35 0x51baa1b88196a8b5b1a46194917474b2a142b4327432b132743164314231431043b24251405154ba9172b432425154ba9286b863b563b2638163516350628652653261324310) = box12112_26_gram293_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa1b88196a8b5b1a46194917474b2a142b4327432b132743164314231431043b24251405154ba9172b432425154ba9286b863b563b2638163516350628652653261324310 box12112_26_gram293_run0_eq (box12112_26_gram293_run32_eq)

def box12112_26_gram293 : Tree 12 := .close 35 0x51baa1b88196a8b5b1a46194917474b2a142b4327432b132743164314231431043b24251405154ba9172b432425154ba9286b863b563b2638163516350628652653261324310
private theorem box12112_26_gram293_checked : box12112_26_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram293_run (by decide +kernel)

def box12112_26_gram291 : Tree 12 := .split 19 0x405154bab563b3727285b263b3727532421072857283b2635163b37275326532613251322130 3 6 (2419439949055) box12112_26_gram292 box12112_26_gram293
private theorem box12112_26_gram291_checked : box12112_26_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram291_run box12112_26_gram291_left_eq box12112_26_gram291_right_eq box12112_26_gram292_checked box12112_26_gram293_checked

private def box12112_26_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram290_right.bind (run row12112Orientation.signs 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a6535382b37293625062b8326532b13281325132b0328032603292712130))).map Grid.toRows)
private def box12112_26_gram294_run0 : Option (Grid 12) := box12112_26_gram294_run0Rows.map Grid.ofRows
private theorem box12112_26_gram294_run0_eq : (box12112_26_gram290_right.bind (run row12112Orientation.signs 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a6535382b37293625062b8326532b13281325132b0328032603292712130)) = box12112_26_gram294_run0 := by decide +kernel

private theorem box12112_26_gram294_run : box12112_26_gram290_right.bind (run row12112Orientation.signs 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a6535382b37293625062b8326532b13281325132b0328032603292712130) = box12112_26_gram294_run0 :=
  box12112_26_gram294_run0_eq

def box12112_26_gram294 : Tree 12 := .close 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a6535382b37293625062b8326532b13281325132b0328032603292712130
private theorem box12112_26_gram294_checked : box12112_26_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram294_run (by decide +kernel)

def box12112_26_gram290 : Tree 12 := .split 27 0xa3b7b263b372b263b372b263b372b263b372b263b163b372b263b37271327285b263b37275327285b2637532b3877283b86350828632 2 3 (33943101999207) box12112_26_gram291 box12112_26_gram294
private theorem box12112_26_gram290_checked : box12112_26_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram290_run box12112_26_gram290_left_eq box12112_26_gram290_right_eq box12112_26_gram291_checked box12112_26_gram294_checked

private def box12112_26_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram289_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b173b26381638632728350828652))).map Grid.toRows)
private def box12112_26_gram295_run0 : Option (Grid 12) := box12112_26_gram295_run0Rows.map Grid.ofRows
private theorem box12112_26_gram295_run0_eq : (box12112_26_gram289_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b173b26381638632728350828652)) = box12112_26_gram295_run0 := by decide +kernel

private theorem box12112_26_gram295_run : box12112_26_gram289_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b173b26381638632728350828652) = box12112_26_gram295_run0 :=
  box12112_26_gram295_run0_eq

private def box12112_26_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram295_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram295_left : Option (Grid 12) := box12112_26_gram295_leftRows.map Grid.ofRows
private theorem box12112_26_gram295_left_eq : splitChild? row12112Orientation.signs box12112_26_gram295_run0 0 0 2 3 (33943101999207) false = box12112_26_gram295_left := by decide +kernel

private def box12112_26_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram295_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram295_right : Option (Grid 12) := box12112_26_gram295_rightRows.map Grid.ofRows
private theorem box12112_26_gram295_right_eq : splitChild? row12112Orientation.signs box12112_26_gram295_run0 0 0 2 3 (33943101999207) true = box12112_26_gram295_right := by decide +kernel

private def box12112_26_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram295_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b8327532653272835382b132813271322130))).map Grid.toRows)
private def box12112_26_gram296_run0 : Option (Grid 12) := box12112_26_gram296_run0Rows.map Grid.ofRows
private theorem box12112_26_gram296_run0_eq : (box12112_26_gram295_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b8327532653272835382b132813271322130)) = box12112_26_gram296_run0 := by decide +kernel

private theorem box12112_26_gram296_run : box12112_26_gram295_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b8327532653272835382b132813271322130) = box12112_26_gram296_run0 :=
  box12112_26_gram296_run0_eq

def box12112_26_gram296 : Tree 12 := .close 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b8327532653272835382b132813271322130
private theorem box12112_26_gram296_checked : box12112_26_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram296_run (by decide +kernel)

private def box12112_26_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram295_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183b563b37293626532b13251329271a150a0b8a0b69286a8b57283b563b263b0635063538291728062b8328632653281327132513260322130))).map Grid.toRows)
private def box12112_26_gram297_run0 : Option (Grid 12) := box12112_26_gram297_run0Rows.map Grid.ofRows
private theorem box12112_26_gram297_run0_eq : (box12112_26_gram295_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183b563b37293626532b13251329271a150a0b8a0b69286a8b57283b563b263b0635063538291728062b8328632653281327132513260322130)) = box12112_26_gram297_run0 := by decide +kernel

private theorem box12112_26_gram297_run : box12112_26_gram295_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183b563b37293626532b13251329271a150a0b8a0b69286a8b57283b563b263b0635063538291728062b8328632653281327132513260322130) = box12112_26_gram297_run0 :=
  box12112_26_gram297_run0_eq

def box12112_26_gram297 : Tree 12 := .close 31 0xb1a5a1949183b563b37293626532b13251329271a150a0b8a0b69286a8b57283b563b263b0635063538291728062b8328632653281327132513260322130
private theorem box12112_26_gram297_checked : box12112_26_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram297_run (by decide +kernel)

def box12112_26_gram295 : Tree 12 := .split 14 0xb372b263b372b263b372b263b372b173b26381638632728350828652 2 3 (33943101999207) box12112_26_gram296 box12112_26_gram297
private theorem box12112_26_gram295_checked : box12112_26_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram295_run box12112_26_gram295_left_eq box12112_26_gram295_right_eq box12112_26_gram296_checked box12112_26_gram297_checked

def box12112_26_gram289 : Tree 12 := .split 5 0x72857563763265326132 2 8 (-152183712950926) box12112_26_gram290 box12112_26_gram295
private theorem box12112_26_gram289_checked : box12112_26_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram289_run box12112_26_gram289_left_eq box12112_26_gram289_right_eq box12112_26_gram290_checked box12112_26_gram295_checked

private def box12112_26_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram288_right.bind (run row12112Orientation.signs 12 0xb263b372728575327285b165753272857563b263a6326532))).map Grid.toRows)
private def box12112_26_gram298_run0 : Option (Grid 12) := box12112_26_gram298_run0Rows.map Grid.ofRows
private theorem box12112_26_gram298_run0_eq : (box12112_26_gram288_right.bind (run row12112Orientation.signs 12 0xb263b372728575327285b165753272857563b263a6326532)) = box12112_26_gram298_run0 := by decide +kernel

private theorem box12112_26_gram298_run : box12112_26_gram288_right.bind (run row12112Orientation.signs 12 0xb263b372728575327285b165753272857563b263a6326532) = box12112_26_gram298_run0 :=
  box12112_26_gram298_run0_eq

private def box12112_26_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram298_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram298_left : Option (Grid 12) := box12112_26_gram298_leftRows.map Grid.ofRows
private theorem box12112_26_gram298_left_eq : splitChild? row12112Orientation.signs box12112_26_gram298_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram298_left := by decide +kernel

private def box12112_26_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram298_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram298_right : Option (Grid 12) := box12112_26_gram298_rightRows.map Grid.ofRows
private theorem box12112_26_gram298_right_eq : splitChild? row12112Orientation.signs box12112_26_gram298_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram298_right := by decide +kernel

private def box12112_26_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram298_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3729172b263b37271327285b263b372753272835082))).map Grid.toRows)
private def box12112_26_gram299_run0 : Option (Grid 12) := box12112_26_gram299_run0Rows.map Grid.ofRows
private theorem box12112_26_gram299_run0_eq : (box12112_26_gram298_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3729172b263b37271327285b263b372753272835082)) = box12112_26_gram299_run0 := by decide +kernel

private theorem box12112_26_gram299_run : box12112_26_gram298_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3729172b263b37271327285b263b372753272835082) = box12112_26_gram299_run0 :=
  box12112_26_gram299_run0_eq

private def box12112_26_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram299_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram299_left : Option (Grid 12) := box12112_26_gram299_leftRows.map Grid.ofRows
private theorem box12112_26_gram299_left_eq : splitChild? row12112Orientation.signs box12112_26_gram299_run0 0 0 2 3 (33943101999207) false = box12112_26_gram299_left := by decide +kernel

private def box12112_26_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram299_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram299_right : Option (Grid 12) := box12112_26_gram299_rightRows.map Grid.ofRows
private theorem box12112_26_gram299_right_eq : splitChild? row12112Orientation.signs box12112_26_gram299_run0 0 0 2 3 (33943101999207) true = box12112_26_gram299_right := by decide +kernel

private def box12112_26_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram299_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154ba7285b563b263b3727532b4324251421054ba7283b563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_26_gram300_run0 : Option (Grid 12) := box12112_26_gram300_run0Rows.map Grid.ofRows
private theorem box12112_26_gram300_run0_eq : (box12112_26_gram299_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154ba7285b563b263b3727532b4324251421054ba7283b563b2635163b3726532613251322130)) = box12112_26_gram300_run0 := by decide +kernel

private def box12112_26_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram300_run0.bind (run row12112Orientation.signs 4 0xb1a4a154b432b132))).map Grid.toRows)
private def box12112_26_gram300_run32 : Option (Grid 12) := box12112_26_gram300_run32Rows.map Grid.ofRows
private theorem box12112_26_gram300_run32_eq : (box12112_26_gram300_run0.bind (run row12112Orientation.signs 4 0xb1a4a154b432b132)) = box12112_26_gram300_run32 := by decide +kernel

private theorem box12112_26_gram300_run : box12112_26_gram299_left.bind (run row12112Orientation.signs 36 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154ba7285b563b263b3727532b4324251421054ba7283b563b2635163b3726532613251322130) = box12112_26_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154ba7285b563b263b3727532b4324251421054ba7283b563b2635163b3726532613251322130 box12112_26_gram300_run0_eq (box12112_26_gram300_run32_eq)

def box12112_26_gram300 : Tree 12 := .close 36 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154ba7285b563b263b3727532b4324251421054ba7283b563b2635163b3726532613251322130
private theorem box12112_26_gram300_checked : box12112_26_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram300_run (by decide +kernel)

private def box12112_26_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram299_right.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram301_run0 : Option (Grid 12) := box12112_26_gram301_run0Rows.map Grid.ofRows
private theorem box12112_26_gram301_run0_eq : (box12112_26_gram299_right.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130)) = box12112_26_gram301_run0 := by decide +kernel

private theorem box12112_26_gram301_run : box12112_26_gram299_right.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130) = box12112_26_gram301_run0 :=
  box12112_26_gram301_run0_eq

def box12112_26_gram301 : Tree 12 := .close 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_26_gram301_checked : box12112_26_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram301_run (by decide +kernel)

def box12112_26_gram299 : Tree 12 := .split 14 0xb263b372b263b3729172b263b37271327285b263b372753272835082 2 3 (33943101999207) box12112_26_gram300 box12112_26_gram301
private theorem box12112_26_gram299_checked : box12112_26_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram299_run box12112_26_gram299_left_eq box12112_26_gram299_right_eq box12112_26_gram300_checked box12112_26_gram301_checked

private def box12112_26_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram298_right.bind (run row12112Orientation.signs 12 0xa253a3b5b563b372a3b6b263b372b263b3727283b263b372))).map Grid.toRows)
private def box12112_26_gram302_run0 : Option (Grid 12) := box12112_26_gram302_run0Rows.map Grid.ofRows
private theorem box12112_26_gram302_run0_eq : (box12112_26_gram298_right.bind (run row12112Orientation.signs 12 0xa253a3b5b563b372a3b6b263b372b263b3727283b263b372)) = box12112_26_gram302_run0 := by decide +kernel

private theorem box12112_26_gram302_run : box12112_26_gram298_right.bind (run row12112Orientation.signs 12 0xa253a3b5b563b372a3b6b263b372b263b3727283b263b372) = box12112_26_gram302_run0 :=
  box12112_26_gram302_run0_eq

private def box12112_26_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram302_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram302_left : Option (Grid 12) := box12112_26_gram302_leftRows.map Grid.ofRows
private theorem box12112_26_gram302_left_eq : splitChild? row12112Orientation.signs box12112_26_gram302_run0 0 0 2 3 (33943101999207) false = box12112_26_gram302_left := by decide +kernel

private def box12112_26_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram302_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram302_right : Option (Grid 12) := box12112_26_gram302_rightRows.map Grid.ofRows
private theorem box12112_26_gram302_right_eq : splitChild? row12112Orientation.signs box12112_26_gram302_run0 0 0 2 3 (33943101999207) true = box12112_26_gram302_right := by decide +kernel

private def box12112_26_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram302_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1526532b132a2b8a8b57283b873b563b26351635382b372b832653261322130))).map Grid.toRows)
private def box12112_26_gram303_run0 : Option (Grid 12) := box12112_26_gram303_run0Rows.map Grid.ofRows
private theorem box12112_26_gram303_run0_eq : (box12112_26_gram302_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1526532b132a2b8a8b57283b873b563b26351635382b372b832653261322130)) = box12112_26_gram303_run0 := by decide +kernel

private theorem box12112_26_gram303_run : box12112_26_gram302_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1526532b132a2b8a8b57283b873b563b26351635382b372b832653261322130) = box12112_26_gram303_run0 :=
  box12112_26_gram303_run0_eq

def box12112_26_gram303 : Tree 12 := .close 20 0x51bab1a5b563b372a1526532b132a2b8a8b57283b873b563b26351635382b372b832653261322130
private theorem box12112_26_gram303_checked : box12112_26_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram303_run (by decide +kernel)

private def box12112_26_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram302_right.bind (run row12112Orientation.signs 8 0x51bab1a5b5635382a152b13251322130))).map Grid.toRows)
private def box12112_26_gram304_run0 : Option (Grid 12) := box12112_26_gram304_run0Rows.map Grid.ofRows
private theorem box12112_26_gram304_run0_eq : (box12112_26_gram302_right.bind (run row12112Orientation.signs 8 0x51bab1a5b5635382a152b13251322130)) = box12112_26_gram304_run0 := by decide +kernel

private theorem box12112_26_gram304_run : box12112_26_gram302_right.bind (run row12112Orientation.signs 8 0x51bab1a5b5635382a152b13251322130) = box12112_26_gram304_run0 :=
  box12112_26_gram304_run0_eq

def box12112_26_gram304 : Tree 12 := .close 8 0x51bab1a5b5635382a152b13251322130
private theorem box12112_26_gram304_checked : box12112_26_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram302_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram304_run (by decide +kernel)

def box12112_26_gram302 : Tree 12 := .split 12 0xa253a3b5b563b372a3b6b263b372b263b3727283b263b372 2 3 (33943101999207) box12112_26_gram303 box12112_26_gram304
private theorem box12112_26_gram302_checked : box12112_26_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram302_run box12112_26_gram302_left_eq box12112_26_gram302_right_eq box12112_26_gram303_checked box12112_26_gram304_checked

def box12112_26_gram298 : Tree 12 := .split 12 0xb263b372728575327285b165753272857563b263a6326532 2 8 (-152183712950926) box12112_26_gram299 box12112_26_gram302
private theorem box12112_26_gram298_checked : box12112_26_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram298_run box12112_26_gram298_left_eq box12112_26_gram298_right_eq box12112_26_gram299_checked box12112_26_gram302_checked

def box12112_26_gram288 : Tree 12 := .split 3 0x768372832130 3 6 (8315320747142) box12112_26_gram289 box12112_26_gram298
private theorem box12112_26_gram288_checked : box12112_26_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram288_run box12112_26_gram288_left_eq box12112_26_gram288_right_eq box12112_26_gram289_checked box12112_26_gram298_checked

private def box12112_26_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram287_right.bind (run row12112Orientation.signs 11 0x72857532728575329271728575217283726351322130))).map Grid.toRows)
private def box12112_26_gram305_run0 : Option (Grid 12) := box12112_26_gram305_run0Rows.map Grid.ofRows
private theorem box12112_26_gram305_run0_eq : (box12112_26_gram287_right.bind (run row12112Orientation.signs 11 0x72857532728575329271728575217283726351322130)) = box12112_26_gram305_run0 := by decide +kernel

private theorem box12112_26_gram305_run : box12112_26_gram287_right.bind (run row12112Orientation.signs 11 0x72857532728575329271728575217283726351322130) = box12112_26_gram305_run0 :=
  box12112_26_gram305_run0_eq

private def box12112_26_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram305_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram305_left : Option (Grid 12) := box12112_26_gram305_leftRows.map Grid.ofRows
private theorem box12112_26_gram305_left_eq : splitChild? row12112Orientation.signs box12112_26_gram305_run0 0 0 3 6 (8315320747142) false = box12112_26_gram305_left := by decide +kernel

private def box12112_26_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram305_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram305_right : Option (Grid 12) := box12112_26_gram305_rightRows.map Grid.ofRows
private theorem box12112_26_gram305_right_eq : splitChild? row12112Orientation.signs box12112_26_gram305_run0 0 0 3 6 (8315320747142) true = box12112_26_gram305_right := by decide +kernel

private def box12112_26_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram305_left.bind (run row12112Orientation.signs 9 0xb3878673b863506393628632763261326032))).map Grid.toRows)
private def box12112_26_gram306_run0 : Option (Grid 12) := box12112_26_gram306_run0Rows.map Grid.ofRows
private theorem box12112_26_gram306_run0_eq : (box12112_26_gram305_left.bind (run row12112Orientation.signs 9 0xb3878673b863506393628632763261326032)) = box12112_26_gram306_run0 := by decide +kernel

private theorem box12112_26_gram306_run : box12112_26_gram305_left.bind (run row12112Orientation.signs 9 0xb3878673b863506393628632763261326032) = box12112_26_gram306_run0 :=
  box12112_26_gram306_run0_eq

private def box12112_26_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram306_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram306_left : Option (Grid 12) := box12112_26_gram306_leftRows.map Grid.ofRows
private theorem box12112_26_gram306_left_eq : splitChild? row12112Orientation.signs box12112_26_gram306_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram306_left := by decide +kernel

private def box12112_26_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram306_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram306_right : Option (Grid 12) := box12112_26_gram306_rightRows.map Grid.ofRows
private theorem box12112_26_gram306_right_eq : splitChild? row12112Orientation.signs box12112_26_gram306_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram306_right := by decide +kernel

private def box12112_26_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram306_left.bind (run row12112Orientation.signs 26 0x63212130329861988196863281326132869193819271213032986198819691839362713292719286728391837183815286328132))).map Grid.toRows)
private def box12112_26_gram307_run0 : Option (Grid 12) := box12112_26_gram307_run0Rows.map Grid.ofRows
private theorem box12112_26_gram307_run0_eq : (box12112_26_gram306_left.bind (run row12112Orientation.signs 26 0x63212130329861988196863281326132869193819271213032986198819691839362713292719286728391837183815286328132)) = box12112_26_gram307_run0 := by decide +kernel

private theorem box12112_26_gram307_run : box12112_26_gram306_left.bind (run row12112Orientation.signs 26 0x63212130329861988196863281326132869193819271213032986198819691839362713292719286728391837183815286328132) = box12112_26_gram307_run0 :=
  box12112_26_gram307_run0_eq

def box12112_26_gram307 : Tree 12 := .close 26 0x63212130329861988196863281326132869193819271213032986198819691839362713292719286728391837183815286328132
private theorem box12112_26_gram307_checked : box12112_26_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram306_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram307_run (by decide +kernel)

private def box12112_26_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram306_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b063b372b263b163b372b263b372b263b3727285b2635082))).map Grid.toRows)
private def box12112_26_gram308_run0 : Option (Grid 12) := box12112_26_gram308_run0Rows.map Grid.ofRows
private theorem box12112_26_gram308_run0_eq : (box12112_26_gram306_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b063b372b263b163b372b263b372b263b3727285b2635082)) = box12112_26_gram308_run0 := by decide +kernel

private theorem box12112_26_gram308_run : box12112_26_gram306_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b063b372b263b163b372b263b372b263b3727285b2635082) = box12112_26_gram308_run0 :=
  box12112_26_gram308_run0_eq

private def box12112_26_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram308_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram308_left : Option (Grid 12) := box12112_26_gram308_leftRows.map Grid.ofRows
private theorem box12112_26_gram308_left_eq : splitChild? row12112Orientation.signs box12112_26_gram308_run0 0 0 2 3 (46464721792967) false = box12112_26_gram308_left := by decide +kernel

private def box12112_26_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram308_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram308_right : Option (Grid 12) := box12112_26_gram308_rightRows.map Grid.ofRows
private theorem box12112_26_gram308_right_eq : splitChild? row12112Orientation.signs box12112_26_gram308_run0 0 0 2 3 (46464721792967) true = box12112_26_gram308_right := by decide +kernel

private def box12112_26_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram308_left.bind (run row12112Orientation.signs 18 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram309_run0 : Option (Grid 12) := box12112_26_gram309_run0Rows.map Grid.ofRows
private theorem box12112_26_gram309_run0_eq : (box12112_26_gram308_left.bind (run row12112Orientation.signs 18 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130)) = box12112_26_gram309_run0 := by decide +kernel

private theorem box12112_26_gram309_run : box12112_26_gram308_left.bind (run row12112Orientation.signs 18 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130) = box12112_26_gram309_run0 :=
  box12112_26_gram309_run0_eq

def box12112_26_gram309 : Tree 12 := .close 18 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b132813251322130
private theorem box12112_26_gram309_checked : box12112_26_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram309_run (by decide +kernel)

private def box12112_26_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram308_right.bind (run row12112Orientation.signs 23 0xa152a2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b372a052805286326532b13281325132b03250322130))).map Grid.toRows)
private def box12112_26_gram310_run0 : Option (Grid 12) := box12112_26_gram310_run0Rows.map Grid.ofRows
private theorem box12112_26_gram310_run0_eq : (box12112_26_gram308_right.bind (run row12112Orientation.signs 23 0xa152a2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b372a052805286326532b13281325132b03250322130)) = box12112_26_gram310_run0 := by decide +kernel

private theorem box12112_26_gram310_run : box12112_26_gram308_right.bind (run row12112Orientation.signs 23 0xa152a2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b372a052805286326532b13281325132b03250322130) = box12112_26_gram310_run0 :=
  box12112_26_gram310_run0_eq

def box12112_26_gram310 : Tree 12 := .close 23 0xa152a2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b372a052805286326532b13281325132b03250322130
private theorem box12112_26_gram310_checked : box12112_26_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram308_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram310_run (by decide +kernel)

def box12112_26_gram308 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b063b372b263b163b372b263b372b263b3727285b2635082 2 3 (46464721792967) box12112_26_gram309 box12112_26_gram310
private theorem box12112_26_gram308_checked : box12112_26_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram306_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram308_run box12112_26_gram308_left_eq box12112_26_gram308_right_eq box12112_26_gram309_checked box12112_26_gram310_checked

def box12112_26_gram306 : Tree 12 := .split 9 0xb3878673b863506393628632763261326032 2 8 (-152183712950926) box12112_26_gram307 box12112_26_gram308
private theorem box12112_26_gram306_checked : box12112_26_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram306_run box12112_26_gram306_left_eq box12112_26_gram306_right_eq box12112_26_gram307_checked box12112_26_gram308_checked

private def box12112_26_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram305_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b163b372b263b37250328673b263506393627632653261326032))).map Grid.toRows)
private def box12112_26_gram311_run0 : Option (Grid 12) := box12112_26_gram311_run0Rows.map Grid.ofRows
private theorem box12112_26_gram311_run0_eq : (box12112_26_gram305_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b163b372b263b37250328673b263506393627632653261326032)) = box12112_26_gram311_run0 := by decide +kernel

private theorem box12112_26_gram311_run : box12112_26_gram305_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b163b372b263b37250328673b263506393627632653261326032) = box12112_26_gram311_run0 :=
  box12112_26_gram311_run0_eq

private def box12112_26_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram311_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram311_left : Option (Grid 12) := box12112_26_gram311_leftRows.map Grid.ofRows
private theorem box12112_26_gram311_left_eq : splitChild? row12112Orientation.signs box12112_26_gram311_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram311_left := by decide +kernel

private def box12112_26_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram311_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram311_right : Option (Grid 12) := box12112_26_gram311_rightRows.map Grid.ofRows
private theorem box12112_26_gram311_right_eq : splitChild? row12112Orientation.signs box12112_26_gram311_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram311_right := by decide +kernel

private def box12112_26_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram311_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563b263b06370637582b872b372a1729362805276326532b13271329271a051a72151209286a2857285a194728391837183b863b26353825082b372815286328132))).map Grid.toRows)
private def box12112_26_gram312_run0 : Option (Grid 12) := box12112_26_gram312_run0Rows.map Grid.ofRows
private theorem box12112_26_gram312_run0_eq : (box12112_26_gram311_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563b263b06370637582b872b372a1729362805276326532b13271329271a051a72151209286a2857285a194728391837183b863b26353825082b372815286328132)) = box12112_26_gram312_run0 := by decide +kernel

private def box12112_26_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram312_run0.bind (run row12112Orientation.signs 26 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563))).map Grid.toRows)
private def box12112_26_gram312_run32 : Option (Grid 12) := box12112_26_gram312_run32Rows.map Grid.ofRows
private theorem box12112_26_gram312_run32_eq : (box12112_26_gram312_run0.bind (run row12112Orientation.signs 26 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563)) = box12112_26_gram312_run32 := by decide +kernel

private theorem box12112_26_gram312_run : box12112_26_gram311_left.bind (run row12112Orientation.signs 58 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563b263b06370637582b872b372a1729362805276326532b13271329271a051a72151209286a2857285a194728391837183b863b26353825082b372815286328132) = box12112_26_gram312_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563b263b06370637582b872b372a1729362805276326532b13271329271a051a72151209286a2857285a194728391837183b863b26353825082b372815286328132 box12112_26_gram312_run0_eq (box12112_26_gram312_run32_eq)

def box12112_26_gram312 : Tree 12 := .close 58 0x21b7b1a4a194b4837183b873b263b372a1525132a2b184914391a941b321a1502130a0b83298a0b78196a8b5b1a572859183b563b263b06370637582b872b372a1729362805276326532b13271329271a051a72151209286a2857285a194728391837183b863b26353825082b372815286328132
private theorem box12112_26_gram312_checked : box12112_26_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram312_run (by decide +kernel)

private def box12112_26_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram311_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082))).map Grid.toRows)
private def box12112_26_gram313_run0 : Option (Grid 12) := box12112_26_gram313_run0Rows.map Grid.ofRows
private theorem box12112_26_gram313_run0_eq : (box12112_26_gram311_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082)) = box12112_26_gram313_run0 := by decide +kernel

private theorem box12112_26_gram313_run : box12112_26_gram311_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082) = box12112_26_gram313_run0 :=
  box12112_26_gram313_run0_eq

private def box12112_26_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram313_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram313_left : Option (Grid 12) := box12112_26_gram313_leftRows.map Grid.ofRows
private theorem box12112_26_gram313_left_eq : splitChild? row12112Orientation.signs box12112_26_gram313_run0 0 0 2 3 (46464721792967) false = box12112_26_gram313_left := by decide +kernel

private def box12112_26_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram313_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram313_right : Option (Grid 12) := box12112_26_gram313_rightRows.map Grid.ofRows
private theorem box12112_26_gram313_right_eq : splitChild? row12112Orientation.signs box12112_26_gram313_run0 0 0 2 3 (46464721792967) true = box12112_26_gram313_right := by decide +kernel

private def box12112_26_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram313_left.bind (run row12112Orientation.signs 25 0xb5a1b521a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_26_gram314_run0 : Option (Grid 12) := box12112_26_gram314_run0Rows.map Grid.ofRows
private theorem box12112_26_gram314_run0_eq : (box12112_26_gram313_left.bind (run row12112Orientation.signs 25 0xb5a1b521a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130)) = box12112_26_gram314_run0 := by decide +kernel

private theorem box12112_26_gram314_run : box12112_26_gram313_left.bind (run row12112Orientation.signs 25 0xb5a1b521a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130) = box12112_26_gram314_run0 :=
  box12112_26_gram314_run0_eq

def box12112_26_gram314 : Tree 12 := .close 25 0xb5a1b521a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130
private theorem box12112_26_gram314_checked : box12112_26_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram314_run (by decide +kernel)

private def box12112_26_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram313_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3726532b132813251322130))).map Grid.toRows)
private def box12112_26_gram315_run0 : Option (Grid 12) := box12112_26_gram315_run0Rows.map Grid.ofRows
private theorem box12112_26_gram315_run0_eq : (box12112_26_gram313_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3726532b132813251322130)) = box12112_26_gram315_run0 := by decide +kernel

private theorem box12112_26_gram315_run : box12112_26_gram313_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3726532b132813251322130) = box12112_26_gram315_run0 :=
  box12112_26_gram315_run0_eq

def box12112_26_gram315 : Tree 12 := .close 11 0x51bab1a5a1949183b563b3726532b132813251322130
private theorem box12112_26_gram315_checked : box12112_26_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram315_run (by decide +kernel)

def box12112_26_gram313 : Tree 12 := .split 6 0xb263b372b263b37272855082 2 3 (46464721792967) box12112_26_gram314 box12112_26_gram315
private theorem box12112_26_gram313_checked : box12112_26_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram313_run box12112_26_gram313_left_eq box12112_26_gram313_right_eq box12112_26_gram314_checked box12112_26_gram315_checked

def box12112_26_gram311 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b163b372b263b37250328673b263506393627632653261326032 2 8 (-152183712950926) box12112_26_gram312 box12112_26_gram313
private theorem box12112_26_gram311_checked : box12112_26_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram311_run box12112_26_gram311_left_eq box12112_26_gram311_right_eq box12112_26_gram312_checked box12112_26_gram313_checked

def box12112_26_gram305 : Tree 12 := .split 11 0x72857532728575329271728575217283726351322130 3 6 (8315320747142) box12112_26_gram306 box12112_26_gram311
private theorem box12112_26_gram305_checked : box12112_26_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram305_run box12112_26_gram305_left_eq box12112_26_gram305_right_eq box12112_26_gram306_checked box12112_26_gram311_checked

def box12112_26_gram287 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram288 box12112_26_gram305
theorem box12112_26_gram287_checked : box12112_26_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram287_run box12112_26_gram287_left_eq box12112_26_gram287_right_eq box12112_26_gram288_checked box12112_26_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
