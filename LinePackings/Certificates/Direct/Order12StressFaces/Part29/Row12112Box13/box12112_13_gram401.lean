module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram400_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_13_gram401_run0 : Option (Grid 12) := box12112_13_gram401_run0Rows.map Grid.ofRows
private theorem box12112_13_gram401_run0_eq : (box12112_13_gram400_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_13_gram401_run0 := by decide +kernel

private theorem box12112_13_gram401_run : box12112_13_gram400_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_13_gram401_run0 :=
  box12112_13_gram401_run0_eq

private def box12112_13_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram401_run0 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram401_left : Option (Grid 12) := box12112_13_gram401_leftRows.map Grid.ofRows
private theorem box12112_13_gram401_left_eq : splitChild? row12112Orientation.signs box12112_13_gram401_run0 0 0 3 6 (38655760805523) false = box12112_13_gram401_left := by decide +kernel

private def box12112_13_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram401_run0 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram401_right : Option (Grid 12) := box12112_13_gram401_rightRows.map Grid.ofRows
private theorem box12112_13_gram401_right_eq : splitChild? row12112Orientation.signs box12112_13_gram401_run0 0 0 3 6 (38655760805523) true = box12112_13_gram401_right := by decide +kernel

private def box12112_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram401_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
private def box12112_13_gram402_run0 : Option (Grid 12) := box12112_13_gram402_run0Rows.map Grid.ofRows
private theorem box12112_13_gram402_run0_eq : (box12112_13_gram401_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_13_gram402_run0 := by decide +kernel

private theorem box12112_13_gram402_run : box12112_13_gram401_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_13_gram402_run0 :=
  box12112_13_gram402_run0_eq

private def box12112_13_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram402_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram402_left : Option (Grid 12) := box12112_13_gram402_leftRows.map Grid.ofRows
private theorem box12112_13_gram402_left_eq : splitChild? row12112Orientation.signs box12112_13_gram402_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram402_left := by decide +kernel

private def box12112_13_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram402_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram402_right : Option (Grid 12) := box12112_13_gram402_rightRows.map Grid.ofRows
private theorem box12112_13_gram402_right_eq : splitChild? row12112Orientation.signs box12112_13_gram402_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram402_right := by decide +kernel

private theorem box12112_13_gram403_run : box12112_13_gram402_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram402_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram402_left

private def box12112_13_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram402_left 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram403_left : Option (Grid 12) := box12112_13_gram403_leftRows.map Grid.ofRows
private theorem box12112_13_gram403_left_eq : splitChild? row12112Orientation.signs box12112_13_gram402_left 0 0 2 3 (34875785829452) false = box12112_13_gram403_left := by decide +kernel

private def box12112_13_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram402_left 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram403_right : Option (Grid 12) := box12112_13_gram403_rightRows.map Grid.ofRows
private theorem box12112_13_gram403_right_eq : splitChild? row12112Orientation.signs box12112_13_gram402_left 0 0 2 3 (34875785829452) true = box12112_13_gram403_right := by decide +kernel

private def box12112_13_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram403_left.bind (run row12112Orientation.signs 32 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5b873b832b532b432b132425154bab563b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263516365326132513260322130))).map Grid.toRows)
private def box12112_13_gram404_run0 : Option (Grid 12) := box12112_13_gram404_run0Rows.map Grid.ofRows
private theorem box12112_13_gram404_run0_eq : (box12112_13_gram403_left.bind (run row12112Orientation.signs 32 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5b873b832b532b432b132425154bab563b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263516365326132513260322130)) = box12112_13_gram404_run0 := by decide +kernel

private def box12112_13_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram404_run0.bind (run row12112Orientation.signs 15 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5))).map Grid.toRows)
private def box12112_13_gram404_run32 : Option (Grid 12) := box12112_13_gram404_run32Rows.map Grid.ofRows
private theorem box12112_13_gram404_run32_eq : (box12112_13_gram404_run0.bind (run row12112Orientation.signs 15 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5)) = box12112_13_gram404_run32 := by decide +kernel

private theorem box12112_13_gram404_run : box12112_13_gram403_left.bind (run row12112Orientation.signs 47 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5b873b832b532b432b132425154bab563b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263516365326132513260322130) = box12112_13_gram404_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5b873b832b532b432b132425154bab563b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263516365326132513260322130 box12112_13_gram404_run0_eq (box12112_13_gram404_run32_eq)

def box12112_13_gram404 : Tree 12 := .close 47 0xb1a4a132a341b43043104031b06343b2a152b032425154baa2b8a8b5a3b5b873b832b532b432b132425154bab563b263b372a3b6b263b372b263b372b1657283b263b372728575324210728572837563b263516365326132513260322130
private theorem box12112_13_gram404_checked : box12112_13_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram404_run (by decide +kernel)

private def box12112_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram403_right.bind (run row12112Orientation.signs 13 0x7285753272857532728575327285752172857283b16251322130))).map Grid.toRows)
private def box12112_13_gram405_run0 : Option (Grid 12) := box12112_13_gram405_run0Rows.map Grid.ofRows
private theorem box12112_13_gram405_run0_eq : (box12112_13_gram403_right.bind (run row12112Orientation.signs 13 0x7285753272857532728575327285752172857283b16251322130)) = box12112_13_gram405_run0 := by decide +kernel

private theorem box12112_13_gram405_run : box12112_13_gram403_right.bind (run row12112Orientation.signs 13 0x7285753272857532728575327285752172857283b16251322130) = box12112_13_gram405_run0 :=
  box12112_13_gram405_run0_eq

private def box12112_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram405_run0 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram405_left : Option (Grid 12) := box12112_13_gram405_leftRows.map Grid.ofRows
private theorem box12112_13_gram405_left_eq : splitChild? row12112Orientation.signs box12112_13_gram405_run0 0 0 3 6 (26675891256843) false = box12112_13_gram405_left := by decide +kernel

private def box12112_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram405_run0 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram405_right : Option (Grid 12) := box12112_13_gram405_rightRows.map Grid.ofRows
private theorem box12112_13_gram405_right_eq : splitChild? row12112Orientation.signs box12112_13_gram405_run0 0 0 3 6 (26675891256843) true = box12112_13_gram405_right := by decide +kernel

private def box12112_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram405_left.bind (run row12112Orientation.signs 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b3729362653271329271))).map Grid.toRows)
private def box12112_13_gram406_run0 : Option (Grid 12) := box12112_13_gram406_run0Rows.map Grid.ofRows
private theorem box12112_13_gram406_run0_eq : (box12112_13_gram405_left.bind (run row12112Orientation.signs 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b3729362653271329271)) = box12112_13_gram406_run0 := by decide +kernel

private theorem box12112_13_gram406_run : box12112_13_gram405_left.bind (run row12112Orientation.signs 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b3729362653271329271) = box12112_13_gram406_run0 :=
  box12112_13_gram406_run0_eq

private def box12112_13_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram406_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram406_left : Option (Grid 12) := box12112_13_gram406_leftRows.map Grid.ofRows
private theorem box12112_13_gram406_left_eq : splitChild? row12112Orientation.signs box12112_13_gram406_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram406_left := by decide +kernel

private def box12112_13_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram406_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram406_right : Option (Grid 12) := box12112_13_gram406_rightRows.map Grid.ofRows
private theorem box12112_13_gram406_right_eq : splitChild? row12112Orientation.signs box12112_13_gram406_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram406_right := by decide +kernel

private def box12112_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram406_left.bind (run row12112Orientation.signs 7 0x5231532151bab1a5a19491838132))).map Grid.toRows)
private def box12112_13_gram407_run0 : Option (Grid 12) := box12112_13_gram407_run0Rows.map Grid.ofRows
private theorem box12112_13_gram407_run0_eq : (box12112_13_gram406_left.bind (run row12112Orientation.signs 7 0x5231532151bab1a5a19491838132)) = box12112_13_gram407_run0 := by decide +kernel

private theorem box12112_13_gram407_run : box12112_13_gram406_left.bind (run row12112Orientation.signs 7 0x5231532151bab1a5a19491838132) = box12112_13_gram407_run0 :=
  box12112_13_gram407_run0_eq

def box12112_13_gram407 : Tree 12 := .close 7 0x5231532151bab1a5a19491838132
private theorem box12112_13_gram407_checked : box12112_13_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram407_run (by decide +kernel)

private def box12112_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram406_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132))).map Grid.toRows)
private def box12112_13_gram408_run0 : Option (Grid 12) := box12112_13_gram408_run0Rows.map Grid.ofRows
private theorem box12112_13_gram408_run0_eq : (box12112_13_gram406_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132)) = box12112_13_gram408_run0 := by decide +kernel

private theorem box12112_13_gram408_run : box12112_13_gram406_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132) = box12112_13_gram408_run0 :=
  box12112_13_gram408_run0_eq

def box12112_13_gram408 : Tree 12 := .close 16 0xb1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132
private theorem box12112_13_gram408_checked : box12112_13_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram408_run (by decide +kernel)

def box12112_13_gram406 : Tree 12 := .split 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b3729362653271329271 2 8 (-148321177565175) box12112_13_gram407 box12112_13_gram408
private theorem box12112_13_gram406_checked : box12112_13_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram406_run box12112_13_gram406_left_eq box12112_13_gram406_right_eq box12112_13_gram407_checked box12112_13_gram408_checked

private def box12112_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram405_right.bind (run row12112Orientation.signs 12 0xb563b372b132b263b372b263b372b263b372936265329271))).map Grid.toRows)
private def box12112_13_gram409_run0 : Option (Grid 12) := box12112_13_gram409_run0Rows.map Grid.ofRows
private theorem box12112_13_gram409_run0_eq : (box12112_13_gram405_right.bind (run row12112Orientation.signs 12 0xb563b372b132b263b372b263b372b263b372936265329271)) = box12112_13_gram409_run0 := by decide +kernel

private theorem box12112_13_gram409_run : box12112_13_gram405_right.bind (run row12112Orientation.signs 12 0xb563b372b132b263b372b263b372b263b372936265329271) = box12112_13_gram409_run0 :=
  box12112_13_gram409_run0_eq

private def box12112_13_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram409_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram409_left : Option (Grid 12) := box12112_13_gram409_leftRows.map Grid.ofRows
private theorem box12112_13_gram409_left_eq : splitChild? row12112Orientation.signs box12112_13_gram409_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram409_left := by decide +kernel

private def box12112_13_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram409_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram409_right : Option (Grid 12) := box12112_13_gram409_rightRows.map Grid.ofRows
private theorem box12112_13_gram409_right_eq : splitChild? row12112Orientation.signs box12112_13_gram409_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram409_right := by decide +kernel

private def box12112_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram409_left.bind (run row12112Orientation.signs 10 0xa052a2b1a051502151bab1a5a194918350828132))).map Grid.toRows)
private def box12112_13_gram410_run0 : Option (Grid 12) := box12112_13_gram410_run0Rows.map Grid.ofRows
private theorem box12112_13_gram410_run0_eq : (box12112_13_gram409_left.bind (run row12112Orientation.signs 10 0xa052a2b1a051502151bab1a5a194918350828132)) = box12112_13_gram410_run0 := by decide +kernel

private theorem box12112_13_gram410_run : box12112_13_gram409_left.bind (run row12112Orientation.signs 10 0xa052a2b1a051502151bab1a5a194918350828132) = box12112_13_gram410_run0 :=
  box12112_13_gram410_run0_eq

def box12112_13_gram410 : Tree 12 := .close 10 0xa052a2b1a051502151bab1a5a194918350828132
private theorem box12112_13_gram410_checked : box12112_13_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram410_run (by decide +kernel)

private def box12112_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram409_right.bind (run row12112Orientation.signs 12 0xb1a5a152b132a2b1b1a5a194b563b372b172917271327283))).map Grid.toRows)
private def box12112_13_gram411_run0 : Option (Grid 12) := box12112_13_gram411_run0Rows.map Grid.ofRows
private theorem box12112_13_gram411_run0_eq : (box12112_13_gram409_right.bind (run row12112Orientation.signs 12 0xb1a5a152b132a2b1b1a5a194b563b372b172917271327283)) = box12112_13_gram411_run0 := by decide +kernel

private theorem box12112_13_gram411_run : box12112_13_gram409_right.bind (run row12112Orientation.signs 12 0xb1a5a152b132a2b1b1a5a194b563b372b172917271327283) = box12112_13_gram411_run0 :=
  box12112_13_gram411_run0_eq

def box12112_13_gram411 : Tree 12 := .close 12 0xb1a5a152b132a2b1b1a5a194b563b372b172917271327283
private theorem box12112_13_gram411_checked : box12112_13_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram411_run (by decide +kernel)

def box12112_13_gram409 : Tree 12 := .split 12 0xb563b372b132b263b372b263b372b263b372936265329271 2 8 (-148321177565175) box12112_13_gram410 box12112_13_gram411
private theorem box12112_13_gram409_checked : box12112_13_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram409_run box12112_13_gram409_left_eq box12112_13_gram409_right_eq box12112_13_gram410_checked box12112_13_gram411_checked

def box12112_13_gram405 : Tree 12 := .split 13 0x7285753272857532728575327285752172857283b16251322130 3 6 (26675891256843) box12112_13_gram406 box12112_13_gram409
private theorem box12112_13_gram405_checked : box12112_13_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram405_run box12112_13_gram405_left_eq box12112_13_gram405_right_eq box12112_13_gram406_checked box12112_13_gram409_checked

def box12112_13_gram403 : Tree 12 := .split 0 0x0 2 3 (34875785829452) box12112_13_gram404 box12112_13_gram405
private theorem box12112_13_gram403_checked : box12112_13_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram403_run box12112_13_gram403_left_eq box12112_13_gram403_right_eq box12112_13_gram404_checked box12112_13_gram405_checked

private def box12112_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram402_right.bind (run row12112Orientation.signs 32 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873b263b8325132b387b873b263b832b387a385b873b263b832b3875386a8b5b873b563b263b372b8326532b263b372b263b3724298538692867283863272858652))).map Grid.toRows)
private def box12112_13_gram412_run0 : Option (Grid 12) := box12112_13_gram412_run0Rows.map Grid.ofRows
private theorem box12112_13_gram412_run0_eq : (box12112_13_gram402_right.bind (run row12112Orientation.signs 32 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873b263b8325132b387b873b263b832b387a385b873b263b832b3875386a8b5b873b563b263b372b8326532b263b372b263b3724298538692867283863272858652)) = box12112_13_gram412_run0 := by decide +kernel

private def box12112_13_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram412_run0.bind (run row12112Orientation.signs 27 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873))).map Grid.toRows)
private def box12112_13_gram412_run32 : Option (Grid 12) := box12112_13_gram412_run32Rows.map Grid.ofRows
private theorem box12112_13_gram412_run32_eq : (box12112_13_gram412_run0.bind (run row12112Orientation.signs 27 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873)) = box12112_13_gram412_run32 := by decide +kernel

private theorem box12112_13_gram412_run : box12112_13_gram402_right.bind (run row12112Orientation.signs 59 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873b263b8325132b387b873b263b832b387a385b873b263b832b3875386a8b5b873b563b263b372b8326532b263b372b263b3724298538692867283863272858652) = box12112_13_gram412_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873b263b8325132b387b873b263b832b387a385b873b263b832b3875386a8b5b873b563b263b372b8326532b263b372b263b3724298538692867283863272858652 box12112_13_gram412_run0_eq (box12112_13_gram412_run32_eq)

private def box12112_13_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram412_run32 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram412_left : Option (Grid 12) := box12112_13_gram412_leftRows.map Grid.ofRows
private theorem box12112_13_gram412_left_eq : splitChild? row12112Orientation.signs box12112_13_gram412_run32 0 0 2 3 (34875785829452) false = box12112_13_gram412_left := by decide +kernel

private def box12112_13_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram412_run32 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram412_right : Option (Grid 12) := box12112_13_gram412_rightRows.map Grid.ofRows
private theorem box12112_13_gram412_right_eq : splitChild? row12112Orientation.signs box12112_13_gram412_run32 0 0 2 3 (34875785829452) true = box12112_13_gram412_right := by decide +kernel

private def box12112_13_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram412_left.bind (run row12112Orientation.signs 11 0xba63a653a64343b26532b4326432a341423121304310))).map Grid.toRows)
private def box12112_13_gram413_run0 : Option (Grid 12) := box12112_13_gram413_run0Rows.map Grid.ofRows
private theorem box12112_13_gram413_run0_eq : (box12112_13_gram412_left.bind (run row12112Orientation.signs 11 0xba63a653a64343b26532b4326432a341423121304310)) = box12112_13_gram413_run0 := by decide +kernel

private theorem box12112_13_gram413_run : box12112_13_gram412_left.bind (run row12112Orientation.signs 11 0xba63a653a64343b26532b4326432a341423121304310) = box12112_13_gram413_run0 :=
  box12112_13_gram413_run0_eq

def box12112_13_gram413 : Tree 12 := .close 11 0xba63a653a64343b26532b4326432a341423121304310
private theorem box12112_13_gram413_checked : box12112_13_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram413_run (by decide +kernel)

private def box12112_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram412_right.bind (run row12112Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box12112_13_gram414_run0 : Option (Grid 12) := box12112_13_gram414_run0Rows.map Grid.ofRows
private theorem box12112_13_gram414_run0_eq : (box12112_13_gram412_right.bind (run row12112Orientation.signs 2 0x43212130)) = box12112_13_gram414_run0 := by decide +kernel

private theorem box12112_13_gram414_run : box12112_13_gram412_right.bind (run row12112Orientation.signs 2 0x43212130) = box12112_13_gram414_run0 :=
  box12112_13_gram414_run0_eq

def box12112_13_gram414 : Tree 12 := .close 2 0x43212130
private theorem box12112_13_gram414_checked : box12112_13_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram414_run (by decide +kernel)

def box12112_13_gram412 : Tree 12 := .split 59 0x42964365a1546453a6b2403154bab563b45343b2425154bab387b263b832b432b387a3b542a5b873b563b263b832a2b8b387a8b5b873b263b8325132b387b873b263b832b387a385b873b263b832b3875386a8b5b873b563b263b372b8326532b263b372b263b3724298538692867283863272858652 2 3 (34875785829452) box12112_13_gram413 box12112_13_gram414
private theorem box12112_13_gram412_checked : box12112_13_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram412_run box12112_13_gram412_left_eq box12112_13_gram412_right_eq box12112_13_gram413_checked box12112_13_gram414_checked

def box12112_13_gram402 : Tree 12 := .split 7 0x75637683b2635163516265326132 2 8 (-136710626180801) box12112_13_gram403 box12112_13_gram412
private theorem box12112_13_gram402_checked : box12112_13_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram402_run box12112_13_gram402_left_eq box12112_13_gram402_right_eq box12112_13_gram403_checked box12112_13_gram412_checked

private def box12112_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram401_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_13_gram415_run0 : Option (Grid 12) := box12112_13_gram415_run0Rows.map Grid.ofRows
private theorem box12112_13_gram415_run0_eq : (box12112_13_gram401_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132)) = box12112_13_gram415_run0 := by decide +kernel

private theorem box12112_13_gram415_run : box12112_13_gram401_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132) = box12112_13_gram415_run0 :=
  box12112_13_gram415_run0_eq

private def box12112_13_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram415_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram415_left : Option (Grid 12) := box12112_13_gram415_leftRows.map Grid.ofRows
private theorem box12112_13_gram415_left_eq : splitChild? row12112Orientation.signs box12112_13_gram415_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram415_left := by decide +kernel

private def box12112_13_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram415_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram415_right : Option (Grid 12) := box12112_13_gram415_rightRows.map Grid.ofRows
private theorem box12112_13_gram415_right_eq : splitChild? row12112Orientation.signs box12112_13_gram415_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram415_right := by decide +kernel

private def box12112_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram415_left.bind (run row12112Orientation.signs 8 0xb173b263b372b263b372a28572857283))).map Grid.toRows)
private def box12112_13_gram416_run0 : Option (Grid 12) := box12112_13_gram416_run0Rows.map Grid.ofRows
private theorem box12112_13_gram416_run0_eq : (box12112_13_gram415_left.bind (run row12112Orientation.signs 8 0xb173b263b372b263b372a28572857283)) = box12112_13_gram416_run0 := by decide +kernel

private theorem box12112_13_gram416_run : box12112_13_gram415_left.bind (run row12112Orientation.signs 8 0xb173b263b372b263b372a28572857283) = box12112_13_gram416_run0 :=
  box12112_13_gram416_run0_eq

private def box12112_13_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram416_run0 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram416_left : Option (Grid 12) := box12112_13_gram416_leftRows.map Grid.ofRows
private theorem box12112_13_gram416_left_eq : splitChild? row12112Orientation.signs box12112_13_gram416_run0 0 0 2 3 (34875785829452) false = box12112_13_gram416_left := by decide +kernel

private def box12112_13_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram416_run0 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram416_right : Option (Grid 12) := box12112_13_gram416_rightRows.map Grid.ofRows
private theorem box12112_13_gram416_right_eq : splitChild? row12112Orientation.signs box12112_13_gram416_run0 0 0 2 3 (34875785829452) true = box12112_13_gram416_right := by decide +kernel

private def box12112_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram416_left.bind (run row12112Orientation.signs 32 0xb1a4b432a132a3414310403143b2a152425154baa2b8a8b5a3b5b832b532b432b132425154bab432425154bab873b263b372b563b263b372b532a3b6b263b372a6324210a3b77283b2635163b372613251322130))).map Grid.toRows)
private def box12112_13_gram417_run0 : Option (Grid 12) := box12112_13_gram417_run0Rows.map Grid.ofRows
private theorem box12112_13_gram417_run0_eq : (box12112_13_gram416_left.bind (run row12112Orientation.signs 32 0xb1a4b432a132a3414310403143b2a152425154baa2b8a8b5a3b5b832b532b432b132425154bab432425154bab873b263b372b563b263b372b532a3b6b263b372a6324210a3b77283b2635163b372613251322130)) = box12112_13_gram417_run0 := by decide +kernel

private def box12112_13_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram417_run0.bind (run row12112Orientation.signs 10 0xb1a4b432a132a3414310403143b2a152425154ba))).map Grid.toRows)
private def box12112_13_gram417_run32 : Option (Grid 12) := box12112_13_gram417_run32Rows.map Grid.ofRows
private theorem box12112_13_gram417_run32_eq : (box12112_13_gram417_run0.bind (run row12112Orientation.signs 10 0xb1a4b432a132a3414310403143b2a152425154ba)) = box12112_13_gram417_run32 := by decide +kernel

private theorem box12112_13_gram417_run : box12112_13_gram416_left.bind (run row12112Orientation.signs 42 0xb1a4b432a132a3414310403143b2a152425154baa2b8a8b5a3b5b832b532b432b132425154bab432425154bab873b263b372b563b263b372b532a3b6b263b372a6324210a3b77283b2635163b372613251322130) = box12112_13_gram417_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4b432a132a3414310403143b2a152425154baa2b8a8b5a3b5b832b532b432b132425154bab432425154bab873b263b372b563b263b372b532a3b6b263b372a6324210a3b77283b2635163b372613251322130 box12112_13_gram417_run0_eq (box12112_13_gram417_run32_eq)

def box12112_13_gram417 : Tree 12 := .close 42 0xb1a4b432a132a3414310403143b2a152425154baa2b8a8b5a3b5b832b532b432b132425154bab432425154bab873b263b372b563b263b372b532a3b6b263b372a6324210a3b77283b2635163b372613251322130
private theorem box12112_13_gram417_checked : box12112_13_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram416_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram417_run (by decide +kernel)

private def box12112_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram416_right.bind (run row12112Orientation.signs 18 0xb263b3727285b263b372753292717285b263b37275327285b263b3727532728351322130))).map Grid.toRows)
private def box12112_13_gram418_run0 : Option (Grid 12) := box12112_13_gram418_run0Rows.map Grid.ofRows
private theorem box12112_13_gram418_run0_eq : (box12112_13_gram416_right.bind (run row12112Orientation.signs 18 0xb263b3727285b263b372753292717285b263b37275327285b263b3727532728351322130)) = box12112_13_gram418_run0 := by decide +kernel

private theorem box12112_13_gram418_run : box12112_13_gram416_right.bind (run row12112Orientation.signs 18 0xb263b3727285b263b372753292717285b263b37275327285b263b3727532728351322130) = box12112_13_gram418_run0 :=
  box12112_13_gram418_run0_eq

private def box12112_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram418_run0 0 0 3 6 (50635630354203) false).map Grid.toRows)
private def box12112_13_gram418_left : Option (Grid 12) := box12112_13_gram418_leftRows.map Grid.ofRows
private theorem box12112_13_gram418_left_eq : splitChild? row12112Orientation.signs box12112_13_gram418_run0 0 0 3 6 (50635630354203) false = box12112_13_gram418_left := by decide +kernel

private def box12112_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram418_run0 0 0 3 6 (50635630354203) true).map Grid.toRows)
private def box12112_13_gram418_right : Option (Grid 12) := box12112_13_gram418_rightRows.map Grid.ofRows
private theorem box12112_13_gram418_right_eq : splitChild? row12112Orientation.signs box12112_13_gram418_run0 0 0 3 6 (50635630354203) true = box12112_13_gram418_right := by decide +kernel

private def box12112_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram418_left.bind (run row12112Orientation.signs 8 0xb132b372b563b263b372b26393626532))).map Grid.toRows)
private def box12112_13_gram419_run0 : Option (Grid 12) := box12112_13_gram419_run0Rows.map Grid.ofRows
private theorem box12112_13_gram419_run0_eq : (box12112_13_gram418_left.bind (run row12112Orientation.signs 8 0xb132b372b563b263b372b26393626532)) = box12112_13_gram419_run0 := by decide +kernel

private theorem box12112_13_gram419_run : box12112_13_gram418_left.bind (run row12112Orientation.signs 8 0xb132b372b563b263b372b26393626532) = box12112_13_gram419_run0 :=
  box12112_13_gram419_run0_eq

private def box12112_13_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram419_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram419_left : Option (Grid 12) := box12112_13_gram419_leftRows.map Grid.ofRows
private theorem box12112_13_gram419_left_eq : splitChild? row12112Orientation.signs box12112_13_gram419_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram419_left := by decide +kernel

private def box12112_13_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram419_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram419_right : Option (Grid 12) := box12112_13_gram419_rightRows.map Grid.ofRows
private theorem box12112_13_gram419_right_eq : splitChild? row12112Orientation.signs box12112_13_gram419_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram419_right := by decide +kernel

private def box12112_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram419_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132))).map Grid.toRows)
private def box12112_13_gram420_run0 : Option (Grid 12) := box12112_13_gram420_run0Rows.map Grid.ofRows
private theorem box12112_13_gram420_run0_eq : (box12112_13_gram419_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132)) = box12112_13_gram420_run0 := by decide +kernel

private theorem box12112_13_gram420_run : box12112_13_gram419_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132) = box12112_13_gram420_run0 :=
  box12112_13_gram420_run0_eq

def box12112_13_gram420 : Tree 12 := .close 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132
private theorem box12112_13_gram420_checked : box12112_13_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram420_run (by decide +kernel)

private def box12112_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram419_right.bind (run row12112Orientation.signs 11 0xb1a5b563a152b132a2b1b1a5a194b372917271327283))).map Grid.toRows)
private def box12112_13_gram421_run0 : Option (Grid 12) := box12112_13_gram421_run0Rows.map Grid.ofRows
private theorem box12112_13_gram421_run0_eq : (box12112_13_gram419_right.bind (run row12112Orientation.signs 11 0xb1a5b563a152b132a2b1b1a5a194b372917271327283)) = box12112_13_gram421_run0 := by decide +kernel

private theorem box12112_13_gram421_run : box12112_13_gram419_right.bind (run row12112Orientation.signs 11 0xb1a5b563a152b132a2b1b1a5a194b372917271327283) = box12112_13_gram421_run0 :=
  box12112_13_gram421_run0_eq

def box12112_13_gram421 : Tree 12 := .close 11 0xb1a5b563a152b132a2b1b1a5a194b372917271327283
private theorem box12112_13_gram421_checked : box12112_13_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram421_run (by decide +kernel)

def box12112_13_gram419 : Tree 12 := .split 8 0xb132b372b563b263b372b26393626532 2 8 (-148321177565175) box12112_13_gram420 box12112_13_gram421
private theorem box12112_13_gram419_checked : box12112_13_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram419_run box12112_13_gram419_left_eq box12112_13_gram419_right_eq box12112_13_gram420_checked box12112_13_gram421_checked

private def box12112_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram418_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132))).map Grid.toRows)
private def box12112_13_gram422_run0 : Option (Grid 12) := box12112_13_gram422_run0Rows.map Grid.ofRows
private theorem box12112_13_gram422_run0_eq : (box12112_13_gram418_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132)) = box12112_13_gram422_run0 := by decide +kernel

private theorem box12112_13_gram422_run : box12112_13_gram418_right.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132) = box12112_13_gram422_run0 :=
  box12112_13_gram422_run0_eq

def box12112_13_gram422 : Tree 12 := .close 26 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132
private theorem box12112_13_gram422_checked : box12112_13_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram422_run (by decide +kernel)

def box12112_13_gram418 : Tree 12 := .split 18 0xb263b3727285b263b372753292717285b263b37275327285b263b3727532728351322130 3 6 (50635630354203) box12112_13_gram419 box12112_13_gram422
private theorem box12112_13_gram418_checked : box12112_13_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram418_run box12112_13_gram418_left_eq box12112_13_gram418_right_eq box12112_13_gram419_checked box12112_13_gram422_checked

def box12112_13_gram416 : Tree 12 := .split 8 0xb173b263b372b263b372a28572857283 2 3 (34875785829452) box12112_13_gram417 box12112_13_gram418
private theorem box12112_13_gram416_checked : box12112_13_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram415_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram416_run box12112_13_gram416_left_eq box12112_13_gram416_right_eq box12112_13_gram417_checked box12112_13_gram418_checked

private def box12112_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram415_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b87343b265324031a6b8b387a8b5b873b563a6b243b2b83242965386928642a5b26381638632a2b8b387a3b6a8b586b3b873b563b372b832b263b372b263b3727283))).map Grid.toRows)
private def box12112_13_gram423_run0 : Option (Grid 12) := box12112_13_gram423_run0Rows.map Grid.ofRows
private theorem box12112_13_gram423_run0_eq : (box12112_13_gram415_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b87343b265324031a6b8b387a8b5b873b563a6b243b2b83242965386928642a5b26381638632a2b8b387a3b6a8b586b3b873b563b372b832b263b372b263b3727283)) = box12112_13_gram423_run0 := by decide +kernel

private def box12112_13_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram423_run0.bind (run row12112Orientation.signs 12 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b873))).map Grid.toRows)
private def box12112_13_gram423_run32 : Option (Grid 12) := box12112_13_gram423_run32Rows.map Grid.ofRows
private theorem box12112_13_gram423_run32_eq : (box12112_13_gram423_run0.bind (run row12112Orientation.signs 12 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b873)) = box12112_13_gram423_run32 := by decide +kernel

private theorem box12112_13_gram423_run : box12112_13_gram415_right.bind (run row12112Orientation.signs 44 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b87343b265324031a6b8b387a8b5b873b563a6b243b2b83242965386928642a5b26381638632a2b8b387a3b6a8b586b3b873b563b372b832b263b372b263b3727283) = box12112_13_gram423_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b87343b265324031a6b8b387a8b5b873b563a6b243b2b83242965386928642a5b26381638632a2b8b387a3b6a8b586b3b873b563b372b832b263b372b263b3727283 box12112_13_gram423_run0_eq (box12112_13_gram423_run32_eq)

def box12112_13_gram423 : Tree 12 := .close 44 0xb2a3b263a253a3414310a3b8b3875386a186a3b5a865b87343b265324031a6b8b387a8b5b873b563a6b243b2b83242965386928642a5b26381638632a2b8b387a3b6a8b586b3b873b563b372b832b263b372b263b3727283
private theorem box12112_13_gram423_checked : box12112_13_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram423_run (by decide +kernel)

def box12112_13_gram415 : Tree 12 := .split 9 0x7285756372637683b2635163516265326132 2 8 (-136710626180801) box12112_13_gram416 box12112_13_gram423
private theorem box12112_13_gram415_checked : box12112_13_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram415_run box12112_13_gram415_left_eq box12112_13_gram415_right_eq box12112_13_gram416_checked box12112_13_gram423_checked

def box12112_13_gram401 : Tree 12 := .split 1 0x2130 3 6 (38655760805523) box12112_13_gram402 box12112_13_gram415
theorem box12112_13_gram401_checked : box12112_13_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram401_run box12112_13_gram401_left_eq box12112_13_gram401_right_eq box12112_13_gram402_checked box12112_13_gram415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
