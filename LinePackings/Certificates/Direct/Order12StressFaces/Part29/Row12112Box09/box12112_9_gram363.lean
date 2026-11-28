module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram362_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_9_gram363_run0 : Option (Grid 12) := box12112_9_gram363_run0Rows.map Grid.ofRows
private theorem box12112_9_gram363_run0_eq : (box12112_9_gram362_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_9_gram363_run0 := by decide +kernel

private theorem box12112_9_gram363_run : box12112_9_gram362_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_9_gram363_run0 :=
  box12112_9_gram363_run0_eq

private def box12112_9_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram363_run0 0 0 3 6 (37138344233359) false).map Grid.toRows)
private def box12112_9_gram363_left : Option (Grid 12) := box12112_9_gram363_leftRows.map Grid.ofRows
private theorem box12112_9_gram363_left_eq : splitChild? row12112Orientation.signs box12112_9_gram363_run0 0 0 3 6 (37138344233359) false = box12112_9_gram363_left := by decide +kernel

private def box12112_9_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram363_run0 0 0 3 6 (37138344233359) true).map Grid.toRows)
private def box12112_9_gram363_right : Option (Grid 12) := box12112_9_gram363_rightRows.map Grid.ofRows
private theorem box12112_9_gram363_right_eq : splitChild? row12112Orientation.signs box12112_9_gram363_run0 0 0 3 6 (37138344233359) true = box12112_9_gram363_right := by decide +kernel

private def box12112_9_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram363_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132))).map Grid.toRows)
private def box12112_9_gram364_run0 : Option (Grid 12) := box12112_9_gram364_run0Rows.map Grid.ofRows
private theorem box12112_9_gram364_run0_eq : (box12112_9_gram363_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132)) = box12112_9_gram364_run0 := by decide +kernel

private theorem box12112_9_gram364_run : box12112_9_gram363_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132) = box12112_9_gram364_run0 :=
  box12112_9_gram364_run0_eq

private def box12112_9_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram364_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram364_left : Option (Grid 12) := box12112_9_gram364_leftRows.map Grid.ofRows
private theorem box12112_9_gram364_left_eq : splitChild? row12112Orientation.signs box12112_9_gram364_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram364_left := by decide +kernel

private def box12112_9_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram364_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram364_right : Option (Grid 12) := box12112_9_gram364_rightRows.map Grid.ofRows
private theorem box12112_9_gram364_right_eq : splitChild? row12112Orientation.signs box12112_9_gram364_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram364_right := by decide +kernel

private def box12112_9_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram364_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_9_gram365_run0 : Option (Grid 12) := box12112_9_gram365_run0Rows.map Grid.ofRows
private theorem box12112_9_gram365_run0_eq : (box12112_9_gram364_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_9_gram365_run0 := by decide +kernel

private theorem box12112_9_gram365_run : box12112_9_gram364_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_9_gram365_run0 :=
  box12112_9_gram365_run0_eq

private def box12112_9_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram365_run0 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram365_left : Option (Grid 12) := box12112_9_gram365_leftRows.map Grid.ofRows
private theorem box12112_9_gram365_left_eq : splitChild? row12112Orientation.signs box12112_9_gram365_run0 0 0 2 3 (33229218687929) false = box12112_9_gram365_left := by decide +kernel

private def box12112_9_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram365_run0 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram365_right : Option (Grid 12) := box12112_9_gram365_rightRows.map Grid.ofRows
private theorem box12112_9_gram365_right_eq : splitChild? row12112Orientation.signs box12112_9_gram365_run0 0 0 2 3 (33229218687929) true = box12112_9_gram365_right := by decide +kernel

private def box12112_9_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram365_left.bind (run row12112Orientation.signs 32 0x504150314031431054ba51bab1a443b2a152b432b1324251403154baa2b8a8b542a5b873b563b26343b2b372b832b432425154baa2b8a8b5b873b563b263b372b832b263b372b1657283421072857563b263653251322130))).map Grid.toRows)
private def box12112_9_gram366_run0 : Option (Grid 12) := box12112_9_gram366_run0Rows.map Grid.ofRows
private theorem box12112_9_gram366_run0_eq : (box12112_9_gram365_left.bind (run row12112Orientation.signs 32 0x504150314031431054ba51bab1a443b2a152b432b1324251403154baa2b8a8b542a5b873b563b26343b2b372b832b432425154baa2b8a8b5b873b563b263b372b832b263b372b1657283421072857563b263653251322130)) = box12112_9_gram366_run0 := by decide +kernel

private def box12112_9_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram366_run0.bind (run row12112Orientation.signs 12 0x504150314031431054ba51bab1a443b2a152b432b1324251))).map Grid.toRows)
private def box12112_9_gram366_run32 : Option (Grid 12) := box12112_9_gram366_run32Rows.map Grid.ofRows
private theorem box12112_9_gram366_run32_eq : (box12112_9_gram366_run0.bind (run row12112Orientation.signs 12 0x504150314031431054ba51bab1a443b2a152b432b1324251)) = box12112_9_gram366_run32 := by decide +kernel

private theorem box12112_9_gram366_run : box12112_9_gram365_left.bind (run row12112Orientation.signs 44 0x504150314031431054ba51bab1a443b2a152b432b1324251403154baa2b8a8b542a5b873b563b26343b2b372b832b432425154baa2b8a8b5b873b563b263b372b832b263b372b1657283421072857563b263653251322130) = box12112_9_gram366_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x504150314031431054ba51bab1a443b2a152b432b1324251403154baa2b8a8b542a5b873b563b26343b2b372b832b432425154baa2b8a8b5b873b563b263b372b832b263b372b1657283421072857563b263653251322130 box12112_9_gram366_run0_eq (box12112_9_gram366_run32_eq)

def box12112_9_gram366 : Tree 12 := .close 44 0x504150314031431054ba51bab1a443b2a152b432b1324251403154baa2b8a8b542a5b873b563b26343b2b372b832b432425154baa2b8a8b5b873b563b263b372b832b263b372b1657283421072857563b263653251322130
private theorem box12112_9_gram366_checked : box12112_9_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram365_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram366_run (by decide +kernel)

private def box12112_9_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram365_right.bind (run row12112Orientation.signs 29 0xb263b37291727285b263b372753271327285b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130))).map Grid.toRows)
private def box12112_9_gram367_run0 : Option (Grid 12) := box12112_9_gram367_run0Rows.map Grid.ofRows
private theorem box12112_9_gram367_run0_eq : (box12112_9_gram365_right.bind (run row12112Orientation.signs 29 0xb263b37291727285b263b372753271327285b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130)) = box12112_9_gram367_run0 := by decide +kernel

private theorem box12112_9_gram367_run : box12112_9_gram365_right.bind (run row12112Orientation.signs 29 0xb263b37291727285b263b372753271327285b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130) = box12112_9_gram367_run0 :=
  box12112_9_gram367_run0_eq

private def box12112_9_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram367_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram367_left : Option (Grid 12) := box12112_9_gram367_leftRows.map Grid.ofRows
private theorem box12112_9_gram367_left_eq : splitChild? row12112Orientation.signs box12112_9_gram367_run0 0 0 3 6 (25102864344801) false = box12112_9_gram367_left := by decide +kernel

private def box12112_9_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram367_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram367_right : Option (Grid 12) := box12112_9_gram367_rightRows.map Grid.ofRows
private theorem box12112_9_gram367_right_eq : splitChild? row12112Orientation.signs box12112_9_gram367_run0 0 0 3 6 (25102864344801) true = box12112_9_gram367_right := by decide +kernel

private def box12112_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram367_left.bind (run row12112Orientation.signs 32 0x4362435242b15461645142513251532154ba51bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13261329271))).map Grid.toRows)
private def box12112_9_gram368_run0 : Option (Grid 12) := box12112_9_gram368_run0Rows.map Grid.ofRows
private theorem box12112_9_gram368_run0_eq : (box12112_9_gram367_left.bind (run row12112Orientation.signs 32 0x4362435242b15461645142513251532154ba51bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13261329271)) = box12112_9_gram368_run0 := by decide +kernel

private theorem box12112_9_gram368_run : box12112_9_gram367_left.bind (run row12112Orientation.signs 32 0x4362435242b15461645142513251532154ba51bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13261329271) = box12112_9_gram368_run0 :=
  box12112_9_gram368_run0_eq

def box12112_9_gram368 : Tree 12 := .close 32 0x4362435242b15461645142513251532154ba51bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13261329271
private theorem box12112_9_gram368_checked : box12112_9_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram367_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram368_run (by decide +kernel)

private def box12112_9_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram367_right.bind (run row12112Orientation.signs 14 0x72857563b263b3727132728576b37563b263b37276b3b263b3726532))).map Grid.toRows)
private def box12112_9_gram369_run0 : Option (Grid 12) := box12112_9_gram369_run0Rows.map Grid.ofRows
private theorem box12112_9_gram369_run0_eq : (box12112_9_gram367_right.bind (run row12112Orientation.signs 14 0x72857563b263b3727132728576b37563b263b37276b3b263b3726532)) = box12112_9_gram369_run0 := by decide +kernel

private theorem box12112_9_gram369_run : box12112_9_gram367_right.bind (run row12112Orientation.signs 14 0x72857563b263b3727132728576b37563b263b37276b3b263b3726532) = box12112_9_gram369_run0 :=
  box12112_9_gram369_run0_eq

private def box12112_9_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram369_run0 0 0 2 8 (-147137857037961) false).map Grid.toRows)
private def box12112_9_gram369_left : Option (Grid 12) := box12112_9_gram369_leftRows.map Grid.ofRows
private theorem box12112_9_gram369_left_eq : splitChild? row12112Orientation.signs box12112_9_gram369_run0 0 0 2 8 (-147137857037961) false = box12112_9_gram369_left := by decide +kernel

private def box12112_9_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram369_run0 0 0 2 8 (-147137857037961) true).map Grid.toRows)
private def box12112_9_gram369_right : Option (Grid 12) := box12112_9_gram369_rightRows.map Grid.ofRows
private theorem box12112_9_gram369_right_eq : splitChild? row12112Orientation.signs box12112_9_gram369_run0 0 0 2 8 (-147137857037961) true = box12112_9_gram369_right := by decide +kernel

private def box12112_9_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram369_left.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b563b3729362b13281329271))).map Grid.toRows)
private def box12112_9_gram370_run0 : Option (Grid 12) := box12112_9_gram370_run0Rows.map Grid.ofRows
private theorem box12112_9_gram370_run0_eq : (box12112_9_gram369_left.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b563b3729362b13281329271)) = box12112_9_gram370_run0 := by decide +kernel

private theorem box12112_9_gram370_run : box12112_9_gram369_left.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b563b3729362b13281329271) = box12112_9_gram370_run0 :=
  box12112_9_gram370_run0_eq

def box12112_9_gram370 : Tree 12 := .close 10 0x51bab1a5a1949183b563b3729362b13281329271
private theorem box12112_9_gram370_checked : box12112_9_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram370_run (by decide +kernel)

private def box12112_9_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram369_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1729172a152a2b8a8b57283b873b563b832))).map Grid.toRows)
private def box12112_9_gram371_run0 : Option (Grid 12) := box12112_9_gram371_run0Rows.map Grid.ofRows
private theorem box12112_9_gram371_run0_eq : (box12112_9_gram369_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1729172a152a2b8a8b57283b873b563b832)) = box12112_9_gram371_run0 := by decide +kernel

private theorem box12112_9_gram371_run : box12112_9_gram369_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1729172a152a2b8a8b57283b873b563b832) = box12112_9_gram371_run0 :=
  box12112_9_gram371_run0_eq

def box12112_9_gram371 : Tree 12 := .close 13 0xb1a5a194b563b372b1729172a152a2b8a8b57283b873b563b832
private theorem box12112_9_gram371_checked : box12112_9_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram371_run (by decide +kernel)

def box12112_9_gram369 : Tree 12 := .split 14 0x72857563b263b3727132728576b37563b263b37276b3b263b3726532 2 8 (-147137857037961) box12112_9_gram370 box12112_9_gram371
private theorem box12112_9_gram369_checked : box12112_9_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram369_run box12112_9_gram369_left_eq box12112_9_gram369_right_eq box12112_9_gram370_checked box12112_9_gram371_checked

def box12112_9_gram367 : Tree 12 := .split 29 0xb263b37291727285b263b372753271327285b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130 3 6 (25102864344801) box12112_9_gram368 box12112_9_gram369
private theorem box12112_9_gram367_checked : box12112_9_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram367_run box12112_9_gram367_left_eq box12112_9_gram367_right_eq box12112_9_gram368_checked box12112_9_gram369_checked

def box12112_9_gram365 : Tree 12 := .split 1 0xa285 2 3 (33229218687929) box12112_9_gram366 box12112_9_gram367
private theorem box12112_9_gram365_checked : box12112_9_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram365_run box12112_9_gram365_left_eq box12112_9_gram365_right_eq box12112_9_gram366_checked box12112_9_gram367_checked

private def box12112_9_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram364_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8b38742a5b873b263b832a2b8b387a8b5b873b563b263b832b3875386b873b263b372b832b387b873b173b863b263b37242969286728372638163863276838652))).map Grid.toRows)
private def box12112_9_gram372_run0 : Option (Grid 12) := box12112_9_gram372_run0Rows.map Grid.ofRows
private theorem box12112_9_gram372_run0_eq : (box12112_9_gram364_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8b38742a5b873b263b832a2b8b387a8b5b873b563b263b832b3875386b873b263b372b832b387b873b173b863b263b37242969286728372638163863276838652)) = box12112_9_gram372_run0 := by decide +kernel

private def box12112_9_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram372_run0.bind (run row12112Orientation.signs 21 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8))).map Grid.toRows)
private def box12112_9_gram372_run32 : Option (Grid 12) := box12112_9_gram372_run32Rows.map Grid.ofRows
private theorem box12112_9_gram372_run32_eq : (box12112_9_gram372_run0.bind (run row12112Orientation.signs 21 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8)) = box12112_9_gram372_run32 := by decide +kernel

private theorem box12112_9_gram372_run : box12112_9_gram364_right.bind (run row12112Orientation.signs 53 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8b38742a5b873b263b832a2b8b387a8b5b873b563b263b832b3875386b873b263b372b832b387b873b173b863b263b37242969286728372638163863276838652) = box12112_9_gram372_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8b38742a5b873b263b832a2b8b387a8b5b873b563b263b832b3875386b873b263b372b832b387b873b173b863b263b37242969286728372638163863276838652 box12112_9_gram372_run0_eq (box12112_9_gram372_run32_eq)

def box12112_9_gram372 : Tree 12 := .close 53 0x51baa1b8a186b1a4b432b132425154baa6b8b387a186a8b542a5b873b563b263a6b26532b4325132a2b8b38742a5b873b263b832a2b8b387a8b5b873b563b263b832b3875386b873b263b372b832b387b873b173b863b263b37242969286728372638163863276838652
private theorem box12112_9_gram372_checked : box12112_9_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram364_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram372_run (by decide +kernel)

def box12112_9_gram364 : Tree 12 := .split 6 0x7683b2635163516265326132 2 8 (-135438415910918) box12112_9_gram365 box12112_9_gram372
private theorem box12112_9_gram364_checked : box12112_9_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram364_run box12112_9_gram364_left_eq box12112_9_gram364_right_eq box12112_9_gram365_checked box12112_9_gram372_checked

private def box12112_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram363_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b173b263b372b263b372b263b372b263b372728575637263a2657683b2635163516265326132))).map Grid.toRows)
private def box12112_9_gram373_run0 : Option (Grid 12) := box12112_9_gram373_run0Rows.map Grid.ofRows
private theorem box12112_9_gram373_run0_eq : (box12112_9_gram363_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b173b263b372b263b372b263b372b263b372728575637263a2657683b2635163516265326132)) = box12112_9_gram373_run0 := by decide +kernel

private theorem box12112_9_gram373_run : box12112_9_gram363_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b173b263b372b263b372b263b372b263b372728575637263a2657683b2635163516265326132) = box12112_9_gram373_run0 :=
  box12112_9_gram373_run0_eq

private def box12112_9_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram373_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram373_left : Option (Grid 12) := box12112_9_gram373_leftRows.map Grid.ofRows
private theorem box12112_9_gram373_left_eq : splitChild? row12112Orientation.signs box12112_9_gram373_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram373_left := by decide +kernel

private def box12112_9_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram373_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram373_right : Option (Grid 12) := box12112_9_gram373_rightRows.map Grid.ofRows
private theorem box12112_9_gram373_right_eq : splitChild? row12112Orientation.signs box12112_9_gram373_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram373_right := by decide +kernel

private def box12112_9_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram373_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372))).map Grid.toRows)
private def box12112_9_gram374_run0 : Option (Grid 12) := box12112_9_gram374_run0Rows.map Grid.ofRows
private theorem box12112_9_gram374_run0_eq : (box12112_9_gram373_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372)) = box12112_9_gram374_run0 := by decide +kernel

private theorem box12112_9_gram374_run : box12112_9_gram373_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372) = box12112_9_gram374_run0 :=
  box12112_9_gram374_run0_eq

private def box12112_9_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram374_run0 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram374_left : Option (Grid 12) := box12112_9_gram374_leftRows.map Grid.ofRows
private theorem box12112_9_gram374_left_eq : splitChild? row12112Orientation.signs box12112_9_gram374_run0 0 0 2 3 (33229218687929) false = box12112_9_gram374_left := by decide +kernel

private def box12112_9_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram374_run0 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram374_right : Option (Grid 12) := box12112_9_gram374_rightRows.map Grid.ofRows
private theorem box12112_9_gram374_right_eq : splitChild? row12112Orientation.signs box12112_9_gram374_run0 0 0 2 3 (33229218687929) true = box12112_9_gram374_right := by decide +kernel

private def box12112_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram374_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b263b372b362b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130))).map Grid.toRows)
private def box12112_9_gram375_run0 : Option (Grid 12) := box12112_9_gram375_run0Rows.map Grid.ofRows
private theorem box12112_9_gram375_run0_eq : (box12112_9_gram374_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b263b372b362b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130)) = box12112_9_gram375_run0 := by decide +kernel

private def box12112_9_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram375_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132))).map Grid.toRows)
private def box12112_9_gram375_run32 : Option (Grid 12) := box12112_9_gram375_run32Rows.map Grid.ofRows
private theorem box12112_9_gram375_run32_eq : (box12112_9_gram375_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132)) = box12112_9_gram375_run32 := by decide +kernel

private theorem box12112_9_gram375_run : box12112_9_gram374_left.bind (run row12112Orientation.signs 35 0xb1a4b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b263b372b362b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130) = box12112_9_gram375_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b263b372b362b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130 box12112_9_gram375_run0_eq (box12112_9_gram375_run32_eq)

def box12112_9_gram375 : Tree 12 := .close 35 0xb1a4b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b263b372b362b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130
private theorem box12112_9_gram375_checked : box12112_9_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram374_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram375_run (by decide +kernel)

private def box12112_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram374_right.bind (run row12112Orientation.signs 19 0x92717285b263b37275327285b263b372b263b37275327285b263b37275327283b26351322130))).map Grid.toRows)
private def box12112_9_gram376_run0 : Option (Grid 12) := box12112_9_gram376_run0Rows.map Grid.ofRows
private theorem box12112_9_gram376_run0_eq : (box12112_9_gram374_right.bind (run row12112Orientation.signs 19 0x92717285b263b37275327285b263b372b263b37275327285b263b37275327283b26351322130)) = box12112_9_gram376_run0 := by decide +kernel

private theorem box12112_9_gram376_run : box12112_9_gram374_right.bind (run row12112Orientation.signs 19 0x92717285b263b37275327285b263b372b263b37275327285b263b37275327283b26351322130) = box12112_9_gram376_run0 :=
  box12112_9_gram376_run0_eq

private def box12112_9_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram376_run0 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram376_left : Option (Grid 12) := box12112_9_gram376_leftRows.map Grid.ofRows
private theorem box12112_9_gram376_left_eq : splitChild? row12112Orientation.signs box12112_9_gram376_run0 0 0 3 6 (49173824121917) false = box12112_9_gram376_left := by decide +kernel

private def box12112_9_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram376_run0 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram376_right : Option (Grid 12) := box12112_9_gram376_rightRows.map Grid.ofRows
private theorem box12112_9_gram376_right_eq : splitChild? row12112Orientation.signs box12112_9_gram376_run0 0 0 3 6 (49173824121917) true = box12112_9_gram376_right := by decide +kernel

private def box12112_9_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram376_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172a152b1327132a2b1728576b37563b263b372b132728576b37563b263b372728576b37563b263b37276b3b263b3726532))).map Grid.toRows)
private def box12112_9_gram377_run0 : Option (Grid 12) := box12112_9_gram377_run0Rows.map Grid.ofRows
private theorem box12112_9_gram377_run0_eq : (box12112_9_gram376_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172a152b1327132a2b1728576b37563b263b372b132728576b37563b263b372728576b37563b263b37276b3b263b3726532)) = box12112_9_gram377_run0 := by decide +kernel

private def box12112_9_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram377_run0.bind (run row12112Orientation.signs 11 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1))).map Grid.toRows)
private def box12112_9_gram377_run32 : Option (Grid 12) := box12112_9_gram377_run32Rows.map Grid.ofRows
private theorem box12112_9_gram377_run32_eq : (box12112_9_gram377_run0.bind (run row12112Orientation.signs 11 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1)) = box12112_9_gram377_run32 := by decide +kernel

private theorem box12112_9_gram377_run : box12112_9_gram376_left.bind (run row12112Orientation.signs 43 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172a152b1327132a2b1728576b37563b263b372b132728576b37563b263b372728576b37563b263b37276b3b263b3726532) = box12112_9_gram377_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172a152b1327132a2b1728576b37563b263b372b132728576b37563b263b372728576b37563b263b37276b3b263b3726532 box12112_9_gram377_run0_eq (box12112_9_gram377_run32_eq)

def box12112_9_gram377 : Tree 12 := .close 43 0x51baa1b5b1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172a152b1327132a2b1728576b37563b263b372b132728576b37563b263b372728576b37563b263b37276b3b263b3726532
private theorem box12112_9_gram377_checked : box12112_9_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram376_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram377_run (by decide +kernel)

private def box12112_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram376_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b8a8b5a194b873b563b263b36291626132))).map Grid.toRows)
private def box12112_9_gram378_run0 : Option (Grid 12) := box12112_9_gram378_run0Rows.map Grid.ofRows
private theorem box12112_9_gram378_run0_eq : (box12112_9_gram376_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b8a8b5a194b873b563b263b36291626132)) = box12112_9_gram378_run0 := by decide +kernel

private theorem box12112_9_gram378_run : box12112_9_gram376_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b8a8b5a194b873b563b263b36291626132) = box12112_9_gram378_run0 :=
  box12112_9_gram378_run0_eq

def box12112_9_gram378 : Tree 12 := .close 13 0x51bab1a5a152b132a2b8a8b5a194b873b563b263b36291626132
private theorem box12112_9_gram378_checked : box12112_9_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram376_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram378_run (by decide +kernel)

def box12112_9_gram376 : Tree 12 := .split 19 0x92717285b263b37275327285b263b372b263b37275327285b263b37275327283b26351322130 3 6 (49173824121917) box12112_9_gram377 box12112_9_gram378
private theorem box12112_9_gram376_checked : box12112_9_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram376_run box12112_9_gram376_left_eq box12112_9_gram376_right_eq box12112_9_gram377_checked box12112_9_gram378_checked

def box12112_9_gram374 : Tree 12 := .split 4 0xb263b372b263b372 2 3 (33229218687929) box12112_9_gram375 box12112_9_gram376
private theorem box12112_9_gram374_checked : box12112_9_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram374_run box12112_9_gram374_left_eq box12112_9_gram374_right_eq box12112_9_gram375_checked box12112_9_gram376_checked

private def box12112_9_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram373_right.bind (run row12112Orientation.signs 32 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2a6b8b3874296a8b542a5a385b873b563a6b2a052b832653261322130a2b8b3875386928632865086a8b5b873b863b563b263b3728632b0327283b263b3728652))).map Grid.toRows)
private def box12112_9_gram379_run0 : Option (Grid 12) := box12112_9_gram379_run0Rows.map Grid.ofRows
private theorem box12112_9_gram379_run0_eq : (box12112_9_gram373_right.bind (run row12112Orientation.signs 32 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2a6b8b3874296a8b542a5a385b873b563a6b2a052b832653261322130a2b8b3875386928632865086a8b5b873b863b563b263b3728632b0327283b263b3728652)) = box12112_9_gram379_run0 := by decide +kernel

private def box12112_9_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram379_run0.bind (run row12112Orientation.signs 17 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2))).map Grid.toRows)
private def box12112_9_gram379_run32 : Option (Grid 12) := box12112_9_gram379_run32Rows.map Grid.ofRows
private theorem box12112_9_gram379_run32_eq : (box12112_9_gram379_run0.bind (run row12112Orientation.signs 17 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2)) = box12112_9_gram379_run32 := by decide +kernel

private theorem box12112_9_gram379_run : box12112_9_gram373_right.bind (run row12112Orientation.signs 49 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2a6b8b3874296a8b542a5a385b873b563a6b2a052b832653261322130a2b8b3875386928632865086a8b5b873b863b563b263b3728632b0327283b263b3728652) = box12112_9_gram379_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2a6b8b3874296a8b542a5a385b873b563a6b2a052b832653261322130a2b8b3875386928632865086a8b5b873b863b563b263b3728632b0327283b263b3728652 box12112_9_gram379_run0_eq (box12112_9_gram379_run32_eq)

def box12112_9_gram379 : Tree 12 := .close 49 0x21a3a253a352a341a231a310a3b8a0b8b387a3865386a186a865b8738163b06343b2a6b8b3874296a8b542a5a385b873b563a6b2a052b832653261322130a2b8b3875386928632865086a8b5b873b863b563b263b3728632b0327283b263b3728652
private theorem box12112_9_gram379_checked : box12112_9_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram379_run (by decide +kernel)

def box12112_9_gram373 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b173b263b372b263b372b263b372b263b372728575637263a2657683b2635163516265326132 2 8 (-135438415910918) box12112_9_gram374 box12112_9_gram379
private theorem box12112_9_gram373_checked : box12112_9_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram373_run box12112_9_gram373_left_eq box12112_9_gram373_right_eq box12112_9_gram374_checked box12112_9_gram379_checked

def box12112_9_gram363 : Tree 12 := .split 1 0x2130 3 6 (37138344233359) box12112_9_gram364 box12112_9_gram373
theorem box12112_9_gram363_checked : box12112_9_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram363_run box12112_9_gram363_left_eq box12112_9_gram363_right_eq box12112_9_gram364_checked box12112_9_gram373_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
