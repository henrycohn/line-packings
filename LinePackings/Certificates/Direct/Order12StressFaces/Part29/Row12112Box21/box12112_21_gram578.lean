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
private def box12112_21_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram577_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_21_gram578_run0 : Option (Grid 12) := box12112_21_gram578_run0Rows.map Grid.ofRows
private theorem box12112_21_gram578_run0_eq : (box12112_21_gram577_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_21_gram578_run0 := by decide +kernel

private theorem box12112_21_gram578_run : box12112_21_gram577_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_21_gram578_run0 :=
  box12112_21_gram578_run0_eq

private def box12112_21_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram578_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram578_left : Option (Grid 12) := box12112_21_gram578_leftRows.map Grid.ofRows
private theorem box12112_21_gram578_left_eq : splitChild? row12112Orientation.signs box12112_21_gram578_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram578_left := by decide +kernel

private def box12112_21_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram578_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram578_right : Option (Grid 12) := box12112_21_gram578_rightRows.map Grid.ofRows
private theorem box12112_21_gram578_right_eq : splitChild? row12112Orientation.signs box12112_21_gram578_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram578_right := by decide +kernel

private theorem box12112_21_gram579_run : box12112_21_gram578_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram578_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram578_left

private def box12112_21_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram578_left 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram579_left : Option (Grid 12) := box12112_21_gram579_leftRows.map Grid.ofRows
private theorem box12112_21_gram579_left_eq : splitChild? row12112Orientation.signs box12112_21_gram578_left 0 0 2 3 (38160245881322) false = box12112_21_gram579_left := by decide +kernel

private def box12112_21_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram578_left 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram579_right : Option (Grid 12) := box12112_21_gram579_rightRows.map Grid.ofRows
private theorem box12112_21_gram579_right_eq : splitChild? row12112Orientation.signs box12112_21_gram578_left 0 0 2 3 (38160245881322) true = box12112_21_gram579_right := by decide +kernel

private def box12112_21_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram579_left.bind (run row12112Orientation.signs 8 0x7285b173753272857283756365322130))).map Grid.toRows)
private def box12112_21_gram580_run0 : Option (Grid 12) := box12112_21_gram580_run0Rows.map Grid.ofRows
private theorem box12112_21_gram580_run0_eq : (box12112_21_gram579_left.bind (run row12112Orientation.signs 8 0x7285b173753272857283756365322130)) = box12112_21_gram580_run0 := by decide +kernel

private theorem box12112_21_gram580_run : box12112_21_gram579_left.bind (run row12112Orientation.signs 8 0x7285b173753272857283756365322130) = box12112_21_gram580_run0 :=
  box12112_21_gram580_run0_eq

private def box12112_21_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram580_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram580_left : Option (Grid 12) := box12112_21_gram580_leftRows.map Grid.ofRows
private theorem box12112_21_gram580_left_eq : splitChild? row12112Orientation.signs box12112_21_gram580_run0 0 0 3 6 (29869923550216) false = box12112_21_gram580_left := by decide +kernel

private def box12112_21_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram580_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram580_right : Option (Grid 12) := box12112_21_gram580_rightRows.map Grid.ofRows
private theorem box12112_21_gram580_right_eq : splitChild? row12112Orientation.signs box12112_21_gram580_run0 0 0 3 6 (29869923550216) true = box12112_21_gram580_right := by decide +kernel

private def box12112_21_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram580_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263516386526132))).map Grid.toRows)
private def box12112_21_gram581_run0 : Option (Grid 12) := box12112_21_gram581_run0Rows.map Grid.ofRows
private theorem box12112_21_gram581_run0_eq : (box12112_21_gram580_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263516386526132)) = box12112_21_gram581_run0 := by decide +kernel

private theorem box12112_21_gram581_run : box12112_21_gram580_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263516386526132) = box12112_21_gram581_run0 :=
  box12112_21_gram581_run0_eq

private def box12112_21_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram581_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram581_left : Option (Grid 12) := box12112_21_gram581_leftRows.map Grid.ofRows
private theorem box12112_21_gram581_left_eq : splitChild? row12112Orientation.signs box12112_21_gram581_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram581_left := by decide +kernel

private def box12112_21_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram581_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram581_right : Option (Grid 12) := box12112_21_gram581_rightRows.map Grid.ofRows
private theorem box12112_21_gram581_right_eq : splitChild? row12112Orientation.signs box12112_21_gram581_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram581_right := by decide +kernel

private def box12112_21_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram581_left.bind (run row12112Orientation.signs 9 0xb37291727132b263b3727285753272835082))).map Grid.toRows)
private def box12112_21_gram582_run0 : Option (Grid 12) := box12112_21_gram582_run0Rows.map Grid.ofRows
private theorem box12112_21_gram582_run0_eq : (box12112_21_gram581_left.bind (run row12112Orientation.signs 9 0xb37291727132b263b3727285753272835082)) = box12112_21_gram582_run0 := by decide +kernel

private theorem box12112_21_gram582_run : box12112_21_gram581_left.bind (run row12112Orientation.signs 9 0xb37291727132b263b3727285753272835082) = box12112_21_gram582_run0 :=
  box12112_21_gram582_run0_eq

private def box12112_21_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram582_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram582_left : Option (Grid 12) := box12112_21_gram582_leftRows.map Grid.ofRows
private theorem box12112_21_gram582_left_eq : splitChild? row12112Orientation.signs box12112_21_gram582_run0 0 0 2 3 (31555424036841) false = box12112_21_gram582_left := by decide +kernel

private def box12112_21_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram582_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram582_right : Option (Grid 12) := box12112_21_gram582_rightRows.map Grid.ofRows
private theorem box12112_21_gram582_right_eq : splitChild? row12112Orientation.signs box12112_21_gram582_run0 0 0 2 3 (31555424036841) true = box12112_21_gram582_right := by decide +kernel

private def box12112_21_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram582_left.bind (run row12112Orientation.signs 23 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051421054ba7283b563b2635163b372653261322130))).map Grid.toRows)
private def box12112_21_gram583_run0 : Option (Grid 12) := box12112_21_gram583_run0Rows.map Grid.ofRows
private theorem box12112_21_gram583_run0_eq : (box12112_21_gram582_left.bind (run row12112Orientation.signs 23 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051421054ba7283b563b2635163b372653261322130)) = box12112_21_gram583_run0 := by decide +kernel

private theorem box12112_21_gram583_run : box12112_21_gram582_left.bind (run row12112Orientation.signs 23 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051421054ba7283b563b2635163b372653261322130) = box12112_21_gram583_run0 :=
  box12112_21_gram583_run0_eq

def box12112_21_gram583 : Tree 12 := .close 23 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051421054ba7283b563b2635163b372653261322130
private theorem box12112_21_gram583_checked : box12112_21_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram582_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram583_run (by decide +kernel)

private def box12112_21_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram582_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram584_run0 : Option (Grid 12) := box12112_21_gram584_run0Rows.map Grid.ofRows
private theorem box12112_21_gram584_run0_eq : (box12112_21_gram582_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_21_gram584_run0 := by decide +kernel

private theorem box12112_21_gram584_run : box12112_21_gram582_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_21_gram584_run0 :=
  box12112_21_gram584_run0_eq

def box12112_21_gram584 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_21_gram584_checked : box12112_21_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram584_run (by decide +kernel)

def box12112_21_gram582 : Tree 12 := .split 9 0xb37291727132b263b3727285753272835082 2 3 (31555424036841) box12112_21_gram583 box12112_21_gram584
private theorem box12112_21_gram582_checked : box12112_21_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram581_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram582_run box12112_21_gram582_left_eq box12112_21_gram582_right_eq box12112_21_gram583_checked box12112_21_gram584_checked

private def box12112_21_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram581_right.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5b873b863b563b263b3726532813251325386728381638632))).map Grid.toRows)
private def box12112_21_gram585_run0 : Option (Grid 12) := box12112_21_gram585_run0Rows.map Grid.ofRows
private theorem box12112_21_gram585_run0_eq : (box12112_21_gram581_right.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5b873b863b563b263b3726532813251325386728381638632)) = box12112_21_gram585_run0 := by decide +kernel

private theorem box12112_21_gram585_run : box12112_21_gram581_right.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5b873b863b563b263b3726532813251325386728381638632) = box12112_21_gram585_run0 :=
  box12112_21_gram585_run0_eq

def box12112_21_gram585 : Tree 12 := .close 26 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5b873b863b563b263b3726532813251325386728381638632
private theorem box12112_21_gram585_checked : box12112_21_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram581_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram585_run (by decide +kernel)

def box12112_21_gram581 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263516386526132 2 8 (-150695091889020) box12112_21_gram582 box12112_21_gram585
private theorem box12112_21_gram581_checked : box12112_21_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram580_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram581_run box12112_21_gram581_left_eq box12112_21_gram581_right_eq box12112_21_gram582_checked box12112_21_gram585_checked

private def box12112_21_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram580_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2635163865265326132))).map Grid.toRows)
private def box12112_21_gram586_run0 : Option (Grid 12) := box12112_21_gram586_run0Rows.map Grid.ofRows
private theorem box12112_21_gram586_run0_eq : (box12112_21_gram580_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2635163865265326132)) = box12112_21_gram586_run0 := by decide +kernel

private theorem box12112_21_gram586_run : box12112_21_gram580_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2635163865265326132) = box12112_21_gram586_run0 :=
  box12112_21_gram586_run0_eq

private def box12112_21_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram586_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram586_left : Option (Grid 12) := box12112_21_gram586_leftRows.map Grid.ofRows
private theorem box12112_21_gram586_left_eq : splitChild? row12112Orientation.signs box12112_21_gram586_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram586_left := by decide +kernel

private def box12112_21_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram586_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram586_right : Option (Grid 12) := box12112_21_gram586_rightRows.map Grid.ofRows
private theorem box12112_21_gram586_right_eq : splitChild? row12112Orientation.signs box12112_21_gram586_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram586_right := by decide +kernel

private def box12112_21_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram586_left.bind (run row12112Orientation.signs 9 0xb372917271327285a6327532a28572835082))).map Grid.toRows)
private def box12112_21_gram587_run0 : Option (Grid 12) := box12112_21_gram587_run0Rows.map Grid.ofRows
private theorem box12112_21_gram587_run0_eq : (box12112_21_gram586_left.bind (run row12112Orientation.signs 9 0xb372917271327285a6327532a28572835082)) = box12112_21_gram587_run0 := by decide +kernel

private theorem box12112_21_gram587_run : box12112_21_gram586_left.bind (run row12112Orientation.signs 9 0xb372917271327285a6327532a28572835082) = box12112_21_gram587_run0 :=
  box12112_21_gram587_run0_eq

private def box12112_21_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram587_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram587_left : Option (Grid 12) := box12112_21_gram587_leftRows.map Grid.ofRows
private theorem box12112_21_gram587_left_eq : splitChild? row12112Orientation.signs box12112_21_gram587_run0 0 0 2 3 (31555424036841) false = box12112_21_gram587_left := by decide +kernel

private def box12112_21_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram587_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram587_right : Option (Grid 12) := box12112_21_gram587_rightRows.map Grid.ofRows
private theorem box12112_21_gram587_right_eq : splitChild? row12112Orientation.signs box12112_21_gram587_run0 0 0 2 3 (31555424036841) true = box12112_21_gram587_right := by decide +kernel

private def box12112_21_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram587_left.bind (run row12112Orientation.signs 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_21_gram588_run0 : Option (Grid 12) := box12112_21_gram588_run0Rows.map Grid.ofRows
private theorem box12112_21_gram588_run0_eq : (box12112_21_gram587_left.bind (run row12112Orientation.signs 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130)) = box12112_21_gram588_run0 := by decide +kernel

private theorem box12112_21_gram588_run : box12112_21_gram587_left.bind (run row12112Orientation.signs 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130) = box12112_21_gram588_run0 :=
  box12112_21_gram588_run0_eq

def box12112_21_gram588 : Tree 12 := .close 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130
private theorem box12112_21_gram588_checked : box12112_21_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram588_run (by decide +kernel)

private def box12112_21_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram587_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063936280625062b8326532b132813271325132b032603292712130))).map Grid.toRows)
private def box12112_21_gram589_run0 : Option (Grid 12) := box12112_21_gram589_run0Rows.map Grid.ofRows
private theorem box12112_21_gram589_run0_eq : (box12112_21_gram587_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063936280625062b8326532b132813271325132b032603292712130)) = box12112_21_gram589_run0 := by decide +kernel

private def box12112_21_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram589_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183))).map Grid.toRows)
private def box12112_21_gram589_run32 : Option (Grid 12) := box12112_21_gram589_run32Rows.map Grid.ofRows
private theorem box12112_21_gram589_run32_eq : (box12112_21_gram589_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183)) = box12112_21_gram589_run32 := by decide +kernel

private theorem box12112_21_gram589_run : box12112_21_gram587_right.bind (run row12112Orientation.signs 35 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063936280625062b8326532b132813271325132b032603292712130) = box12112_21_gram589_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063936280625062b8326532b132813271325132b032603292712130 box12112_21_gram589_run0_eq (box12112_21_gram589_run32_eq)

def box12112_21_gram589 : Tree 12 := .close 35 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063936280625062b8326532b132813271325132b032603292712130
private theorem box12112_21_gram589_checked : box12112_21_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram589_run (by decide +kernel)

def box12112_21_gram587 : Tree 12 := .split 9 0xb372917271327285a6327532a28572835082 2 3 (31555424036841) box12112_21_gram588 box12112_21_gram589
private theorem box12112_21_gram587_checked : box12112_21_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram587_run box12112_21_gram587_left_eq box12112_21_gram587_right_eq box12112_21_gram588_checked box12112_21_gram589_checked

private def box12112_21_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram586_right.bind (run row12112Orientation.signs 24 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b1325132a2b8a8b5b873b863b563b263b3725386728381638632))).map Grid.toRows)
private def box12112_21_gram590_run0 : Option (Grid 12) := box12112_21_gram590_run0Rows.map Grid.ofRows
private theorem box12112_21_gram590_run0_eq : (box12112_21_gram586_right.bind (run row12112Orientation.signs 24 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b1325132a2b8a8b5b873b863b563b263b3725386728381638632)) = box12112_21_gram590_run0 := by decide +kernel

private theorem box12112_21_gram590_run : box12112_21_gram586_right.bind (run row12112Orientation.signs 24 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b1325132a2b8a8b5b873b863b563b263b3725386728381638632) = box12112_21_gram590_run0 :=
  box12112_21_gram590_run0_eq

def box12112_21_gram590 : Tree 12 := .close 24 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b1325132a2b8a8b5b873b863b563b263b3725386728381638632
private theorem box12112_21_gram590_checked : box12112_21_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram586_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram590_run (by decide +kernel)

def box12112_21_gram586 : Tree 12 := .split 9 0xb263b372b263b372b2635163865265326132 2 8 (-150695091889020) box12112_21_gram587 box12112_21_gram590
private theorem box12112_21_gram586_checked : box12112_21_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram580_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram586_run box12112_21_gram586_left_eq box12112_21_gram586_right_eq box12112_21_gram587_checked box12112_21_gram590_checked

def box12112_21_gram580 : Tree 12 := .split 8 0x7285b173753272857283756365322130 3 6 (29869923550216) box12112_21_gram581 box12112_21_gram586
private theorem box12112_21_gram580_checked : box12112_21_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram580_run box12112_21_gram580_left_eq box12112_21_gram580_right_eq box12112_21_gram581_checked box12112_21_gram586_checked

private def box12112_21_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram579_right.bind (run row12112Orientation.signs 19 0x728575327132728575327285753272857532728575327285752172857283b162613251322130))).map Grid.toRows)
private def box12112_21_gram591_run0 : Option (Grid 12) := box12112_21_gram591_run0Rows.map Grid.ofRows
private theorem box12112_21_gram591_run0_eq : (box12112_21_gram579_right.bind (run row12112Orientation.signs 19 0x728575327132728575327285753272857532728575327285752172857283b162613251322130)) = box12112_21_gram591_run0 := by decide +kernel

private theorem box12112_21_gram591_run : box12112_21_gram579_right.bind (run row12112Orientation.signs 19 0x728575327132728575327285753272857532728575327285752172857283b162613251322130) = box12112_21_gram591_run0 :=
  box12112_21_gram591_run0_eq

private def box12112_21_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram591_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram591_left : Option (Grid 12) := box12112_21_gram591_leftRows.map Grid.ofRows
private theorem box12112_21_gram591_left_eq : splitChild? row12112Orientation.signs box12112_21_gram591_run0 0 0 3 6 (29869923550216) false = box12112_21_gram591_left := by decide +kernel

private def box12112_21_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram591_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram591_right : Option (Grid 12) := box12112_21_gram591_rightRows.map Grid.ofRows
private theorem box12112_21_gram591_right_eq : splitChild? row12112Orientation.signs box12112_21_gram591_run0 0 0 3 6 (29869923550216) true = box12112_21_gram591_right := by decide +kernel

private def box12112_21_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram591_left.bind (run row12112Orientation.signs 25 0xb263b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_21_gram592_run0 : Option (Grid 12) := box12112_21_gram592_run0Rows.map Grid.ofRows
private theorem box12112_21_gram592_run0_eq : (box12112_21_gram591_left.bind (run row12112Orientation.signs 25 0xb263b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_21_gram592_run0 := by decide +kernel

private theorem box12112_21_gram592_run : box12112_21_gram591_left.bind (run row12112Orientation.signs 25 0xb263b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_21_gram592_run0 :=
  box12112_21_gram592_run0_eq

private def box12112_21_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram592_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram592_left : Option (Grid 12) := box12112_21_gram592_leftRows.map Grid.ofRows
private theorem box12112_21_gram592_left_eq : splitChild? row12112Orientation.signs box12112_21_gram592_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram592_left := by decide +kernel

private def box12112_21_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram592_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram592_right : Option (Grid 12) := box12112_21_gram592_rightRows.map Grid.ofRows
private theorem box12112_21_gram592_right_eq : splitChild? row12112Orientation.signs box12112_21_gram592_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram592_right := by decide +kernel

private def box12112_21_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram592_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132))).map Grid.toRows)
private def box12112_21_gram593_run0 : Option (Grid 12) := box12112_21_gram593_run0Rows.map Grid.ofRows
private theorem box12112_21_gram593_run0_eq : (box12112_21_gram592_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132)) = box12112_21_gram593_run0 := by decide +kernel

private theorem box12112_21_gram593_run : box12112_21_gram592_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132) = box12112_21_gram593_run0 :=
  box12112_21_gram593_run0_eq

def box12112_21_gram593 : Tree 12 := .close 11 0xa052a2b1a051502151bab1a5a19491835082b1328132
private theorem box12112_21_gram593_checked : box12112_21_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram592_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram593_run (by decide +kernel)

private def box12112_21_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram592_right.bind (run row12112Orientation.signs 32 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b3729362753271329271728591838132))).map Grid.toRows)
private def box12112_21_gram594_run0 : Option (Grid 12) := box12112_21_gram594_run0Rows.map Grid.ofRows
private theorem box12112_21_gram594_run0_eq : (box12112_21_gram592_right.bind (run row12112Orientation.signs 32 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b3729362753271329271728591838132)) = box12112_21_gram594_run0 := by decide +kernel

private def box12112_21_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram594_run0.bind (run row12112Orientation.signs 9 0xb1a2a1525132a2b1a251325151bab1a5a194))).map Grid.toRows)
private def box12112_21_gram594_run32 : Option (Grid 12) := box12112_21_gram594_run32Rows.map Grid.ofRows
private theorem box12112_21_gram594_run32_eq : (box12112_21_gram594_run0.bind (run row12112Orientation.signs 9 0xb1a2a1525132a2b1a251325151bab1a5a194)) = box12112_21_gram594_run32 := by decide +kernel

private theorem box12112_21_gram594_run : box12112_21_gram592_right.bind (run row12112Orientation.signs 41 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b3729362753271329271728591838132) = box12112_21_gram594_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b3729362753271329271728591838132 box12112_21_gram594_run0_eq (box12112_21_gram594_run32_eq)

def box12112_21_gram594 : Tree 12 := .close 41 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b3729362753271329271728591838132
private theorem box12112_21_gram594_checked : box12112_21_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram592_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram594_run (by decide +kernel)

def box12112_21_gram592 : Tree 12 := .split 25 0xb263b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-150695091889020) box12112_21_gram593 box12112_21_gram594
private theorem box12112_21_gram592_checked : box12112_21_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram591_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram592_run box12112_21_gram592_left_eq box12112_21_gram592_right_eq box12112_21_gram593_checked box12112_21_gram594_checked

private def box12112_21_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram591_right.bind (run row12112Orientation.signs 18 0xb563b372b263b372b263b372b263b372b263b372b263b372b26393625062653260329271))).map Grid.toRows)
private def box12112_21_gram595_run0 : Option (Grid 12) := box12112_21_gram595_run0Rows.map Grid.ofRows
private theorem box12112_21_gram595_run0_eq : (box12112_21_gram591_right.bind (run row12112Orientation.signs 18 0xb563b372b263b372b263b372b263b372b263b372b263b372b26393625062653260329271)) = box12112_21_gram595_run0 := by decide +kernel

private theorem box12112_21_gram595_run : box12112_21_gram591_right.bind (run row12112Orientation.signs 18 0xb563b372b263b372b263b372b263b372b263b372b263b372b26393625062653260329271) = box12112_21_gram595_run0 :=
  box12112_21_gram595_run0_eq

private def box12112_21_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram595_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram595_left : Option (Grid 12) := box12112_21_gram595_leftRows.map Grid.ofRows
private theorem box12112_21_gram595_left_eq : splitChild? row12112Orientation.signs box12112_21_gram595_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram595_left := by decide +kernel

private def box12112_21_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram595_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram595_right : Option (Grid 12) := box12112_21_gram595_rightRows.map Grid.ofRows
private theorem box12112_21_gram595_right_eq : splitChild? row12112Orientation.signs box12112_21_gram595_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram595_right := by decide +kernel

private def box12112_21_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram595_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132))).map Grid.toRows)
private def box12112_21_gram596_run0 : Option (Grid 12) := box12112_21_gram596_run0Rows.map Grid.ofRows
private theorem box12112_21_gram596_run0_eq : (box12112_21_gram595_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132)) = box12112_21_gram596_run0 := by decide +kernel

private theorem box12112_21_gram596_run : box12112_21_gram595_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132) = box12112_21_gram596_run0 :=
  box12112_21_gram596_run0_eq

def box12112_21_gram596 : Tree 12 := .close 7 0x805151bab1a5a1949183b1328132
private theorem box12112_21_gram596_checked : box12112_21_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram595_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram596_run (by decide +kernel)

private def box12112_21_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram595_right.bind (run row12112Orientation.signs 3 0xb063b3727285))).map Grid.toRows)
private def box12112_21_gram597_run0 : Option (Grid 12) := box12112_21_gram597_run0Rows.map Grid.ofRows
private theorem box12112_21_gram597_run0_eq : (box12112_21_gram595_right.bind (run row12112Orientation.signs 3 0xb063b3727285)) = box12112_21_gram597_run0 := by decide +kernel

private theorem box12112_21_gram597_run : box12112_21_gram595_right.bind (run row12112Orientation.signs 3 0xb063b3727285) = box12112_21_gram597_run0 :=
  box12112_21_gram597_run0_eq

private def box12112_21_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram597_run0 0 0 2 3 (44765067725803) false).map Grid.toRows)
private def box12112_21_gram597_left : Option (Grid 12) := box12112_21_gram597_leftRows.map Grid.ofRows
private theorem box12112_21_gram597_left_eq : splitChild? row12112Orientation.signs box12112_21_gram597_run0 0 0 2 3 (44765067725803) false = box12112_21_gram597_left := by decide +kernel

private def box12112_21_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram597_run0 0 0 2 3 (44765067725803) true).map Grid.toRows)
private def box12112_21_gram597_right : Option (Grid 12) := box12112_21_gram597_rightRows.map Grid.ofRows
private theorem box12112_21_gram597_right_eq : splitChild? row12112Orientation.signs box12112_21_gram597_run0 0 0 2 3 (44765067725803) true = box12112_21_gram597_right := by decide +kernel

private def box12112_21_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram597_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362a05280526532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_21_gram598_run0 : Option (Grid 12) := box12112_21_gram598_run0Rows.map Grid.ofRows
private theorem box12112_21_gram598_run0_eq : (box12112_21_gram597_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362a05280526532b13281325132b032503292712130)) = box12112_21_gram598_run0 := by decide +kernel

private theorem box12112_21_gram598_run : box12112_21_gram597_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362a05280526532b13281325132b032503292712130) = box12112_21_gram598_run0 :=
  box12112_21_gram598_run0_eq

def box12112_21_gram598 : Tree 12 := .close 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362a05280526532b13281325132b032503292712130
private theorem box12112_21_gram598_checked : box12112_21_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram598_run (by decide +kernel)

private def box12112_21_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram597_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_21_gram599_run0 : Option (Grid 12) := box12112_21_gram599_run0Rows.map Grid.ofRows
private theorem box12112_21_gram599_run0_eq : (box12112_21_gram597_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_21_gram599_run0 := by decide +kernel

private theorem box12112_21_gram599_run : box12112_21_gram597_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_21_gram599_run0 :=
  box12112_21_gram599_run0_eq

def box12112_21_gram599 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_21_gram599_checked : box12112_21_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram599_run (by decide +kernel)

def box12112_21_gram597 : Tree 12 := .split 3 0xb063b3727285 2 3 (44765067725803) box12112_21_gram598 box12112_21_gram599
private theorem box12112_21_gram597_checked : box12112_21_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram597_run box12112_21_gram597_left_eq box12112_21_gram597_right_eq box12112_21_gram598_checked box12112_21_gram599_checked

def box12112_21_gram595 : Tree 12 := .split 18 0xb563b372b263b372b263b372b263b372b263b372b263b372b26393625062653260329271 2 8 (-150695091889020) box12112_21_gram596 box12112_21_gram597
private theorem box12112_21_gram595_checked : box12112_21_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram595_run box12112_21_gram595_left_eq box12112_21_gram595_right_eq box12112_21_gram596_checked box12112_21_gram597_checked

def box12112_21_gram591 : Tree 12 := .split 19 0x728575327132728575327285753272857532728575327285752172857283b162613251322130 3 6 (29869923550216) box12112_21_gram592 box12112_21_gram595
private theorem box12112_21_gram591_checked : box12112_21_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram591_run box12112_21_gram591_left_eq box12112_21_gram591_right_eq box12112_21_gram592_checked box12112_21_gram595_checked

def box12112_21_gram579 : Tree 12 := .split 0 0x0 2 3 (38160245881322) box12112_21_gram580 box12112_21_gram591
private theorem box12112_21_gram579_checked : box12112_21_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram579_run box12112_21_gram579_left_eq box12112_21_gram579_right_eq box12112_21_gram580_checked box12112_21_gram591_checked

private def box12112_21_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram578_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_21_gram600_run0 : Option (Grid 12) := box12112_21_gram600_run0Rows.map Grid.ofRows
private theorem box12112_21_gram600_run0_eq : (box12112_21_gram578_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_21_gram600_run0 := by decide +kernel

private theorem box12112_21_gram600_run : box12112_21_gram578_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_21_gram600_run0 :=
  box12112_21_gram600_run0_eq

private def box12112_21_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram600_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram600_left : Option (Grid 12) := box12112_21_gram600_leftRows.map Grid.ofRows
private theorem box12112_21_gram600_left_eq : splitChild? row12112Orientation.signs box12112_21_gram600_run0 0 0 2 3 (38160245881322) false = box12112_21_gram600_left := by decide +kernel

private def box12112_21_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram600_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram600_right : Option (Grid 12) := box12112_21_gram600_rightRows.map Grid.ofRows
private theorem box12112_21_gram600_right_eq : splitChild? row12112Orientation.signs box12112_21_gram600_run0 0 0 2 3 (38160245881322) true = box12112_21_gram600_right := by decide +kernel

private def box12112_21_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram600_left.bind (run row12112Orientation.signs 32 0x61a5a165a6b35132a3414310b387a186a8b5a3b5a385b873b56343b2b372b832a63242514051a3b6549695865386a8b5b863b563b263b3726532813251325032421053867283b263816351638632653261322130))).map Grid.toRows)
private def box12112_21_gram601_run0 : Option (Grid 12) := box12112_21_gram601_run0Rows.map Grid.ofRows
private theorem box12112_21_gram601_run0_eq : (box12112_21_gram600_left.bind (run row12112Orientation.signs 32 0x61a5a165a6b35132a3414310b387a186a8b5a3b5a385b873b56343b2b372b832a63242514051a3b6549695865386a8b5b863b563b263b3726532813251325032421053867283b263816351638632653261322130)) = box12112_21_gram601_run0 := by decide +kernel

private def box12112_21_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram601_run0.bind (run row12112Orientation.signs 10 0x61a5a165a6b35132a3414310b387a186a8b5a3b5))).map Grid.toRows)
private def box12112_21_gram601_run32 : Option (Grid 12) := box12112_21_gram601_run32Rows.map Grid.ofRows
private theorem box12112_21_gram601_run32_eq : (box12112_21_gram601_run0.bind (run row12112Orientation.signs 10 0x61a5a165a6b35132a3414310b387a186a8b5a3b5)) = box12112_21_gram601_run32 := by decide +kernel

private theorem box12112_21_gram601_run : box12112_21_gram600_left.bind (run row12112Orientation.signs 42 0x61a5a165a6b35132a3414310b387a186a8b5a3b5a385b873b56343b2b372b832a63242514051a3b6549695865386a8b5b863b563b263b3726532813251325032421053867283b263816351638632653261322130) = box12112_21_gram601_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x61a5a165a6b35132a3414310b387a186a8b5a3b5a385b873b56343b2b372b832a63242514051a3b6549695865386a8b5b863b563b263b3726532813251325032421053867283b263816351638632653261322130 box12112_21_gram601_run0_eq (box12112_21_gram601_run32_eq)

def box12112_21_gram601 : Tree 12 := .close 42 0x61a5a165a6b35132a3414310b387a186a8b5a3b5a385b873b56343b2b372b832a63242514051a3b6549695865386a8b5b863b563b263b3726532813251325032421053867283b263816351638632653261322130
private theorem box12112_21_gram601_checked : box12112_21_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram601_run (by decide +kernel)

private def box12112_21_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram600_right.bind (run row12112Orientation.signs 5 0x76837283b16261322130))).map Grid.toRows)
private def box12112_21_gram602_run0 : Option (Grid 12) := box12112_21_gram602_run0Rows.map Grid.ofRows
private theorem box12112_21_gram602_run0_eq : (box12112_21_gram600_right.bind (run row12112Orientation.signs 5 0x76837283b16261322130)) = box12112_21_gram602_run0 := by decide +kernel

private theorem box12112_21_gram602_run : box12112_21_gram600_right.bind (run row12112Orientation.signs 5 0x76837283b16261322130) = box12112_21_gram602_run0 :=
  box12112_21_gram602_run0_eq

private def box12112_21_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram602_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram602_left : Option (Grid 12) := box12112_21_gram602_leftRows.map Grid.ofRows
private theorem box12112_21_gram602_left_eq : splitChild? row12112Orientation.signs box12112_21_gram602_run0 0 0 3 6 (29869923550216) false = box12112_21_gram602_left := by decide +kernel

private def box12112_21_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram602_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram602_right : Option (Grid 12) := box12112_21_gram602_rightRows.map Grid.ofRows
private theorem box12112_21_gram602_right_eq : splitChild? row12112Orientation.signs box12112_21_gram602_run0 0 0 3 6 (29869923550216) true = box12112_21_gram602_right := by decide +kernel

private def box12112_21_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram602_left.bind (run row12112Orientation.signs 28 0x325151ba5386b1a5b563b372a152b1325132a2b8a8b5a265b873b863b563b263b37265325386b263b372653253867283b263726386326532))).map Grid.toRows)
private def box12112_21_gram603_run0 : Option (Grid 12) := box12112_21_gram603_run0Rows.map Grid.ofRows
private theorem box12112_21_gram603_run0_eq : (box12112_21_gram602_left.bind (run row12112Orientation.signs 28 0x325151ba5386b1a5b563b372a152b1325132a2b8a8b5a265b873b863b563b263b37265325386b263b372653253867283b263726386326532)) = box12112_21_gram603_run0 := by decide +kernel

private theorem box12112_21_gram603_run : box12112_21_gram602_left.bind (run row12112Orientation.signs 28 0x325151ba5386b1a5b563b372a152b1325132a2b8a8b5a265b873b863b563b263b37265325386b263b372653253867283b263726386326532) = box12112_21_gram603_run0 :=
  box12112_21_gram603_run0_eq

def box12112_21_gram603 : Tree 12 := .close 28 0x325151ba5386b1a5b563b372a152b1325132a2b8a8b5a265b873b863b563b263b37265325386b263b372653253867283b263726386326532
private theorem box12112_21_gram603_checked : box12112_21_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram602_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram603_run (by decide +kernel)

private def box12112_21_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram602_right.bind (run row12112Orientation.signs 32 0xb273b321b1a5b563b263a182b372b1325132a8b5a265b873b863b563b263b372653253867283b2637263b37286328132728576837563b2638163865265326132))).map Grid.toRows)
private def box12112_21_gram604_run0 : Option (Grid 12) := box12112_21_gram604_run0Rows.map Grid.ofRows
private theorem box12112_21_gram604_run0_eq : (box12112_21_gram602_right.bind (run row12112Orientation.signs 32 0xb273b321b1a5b563b263a182b372b1325132a8b5a265b873b863b563b263b372653253867283b2637263b37286328132728576837563b2638163865265326132)) = box12112_21_gram604_run0 := by decide +kernel

private theorem box12112_21_gram604_run : box12112_21_gram602_right.bind (run row12112Orientation.signs 32 0xb273b321b1a5b563b263a182b372b1325132a8b5a265b873b863b563b263b372653253867283b2637263b37286328132728576837563b2638163865265326132) = box12112_21_gram604_run0 :=
  box12112_21_gram604_run0_eq

def box12112_21_gram604 : Tree 12 := .close 32 0xb273b321b1a5b563b263a182b372b1325132a8b5a265b873b863b563b263b372653253867283b2637263b37286328132728576837563b2638163865265326132
private theorem box12112_21_gram604_checked : box12112_21_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram602_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram604_run (by decide +kernel)

def box12112_21_gram602 : Tree 12 := .split 5 0x76837283b16261322130 3 6 (29869923550216) box12112_21_gram603 box12112_21_gram604
private theorem box12112_21_gram602_checked : box12112_21_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram600_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram602_run box12112_21_gram602_left_eq box12112_21_gram602_right_eq box12112_21_gram603_checked box12112_21_gram604_checked

def box12112_21_gram600 : Tree 12 := .split 2 0x72858652 2 3 (38160245881322) box12112_21_gram601 box12112_21_gram602
private theorem box12112_21_gram600_checked : box12112_21_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram600_run box12112_21_gram600_left_eq box12112_21_gram600_right_eq box12112_21_gram601_checked box12112_21_gram602_checked

def box12112_21_gram578 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-139263774643869) box12112_21_gram579 box12112_21_gram600
theorem box12112_21_gram578_checked : box12112_21_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram578_run box12112_21_gram578_left_eq box12112_21_gram578_right_eq box12112_21_gram579_checked box12112_21_gram600_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
