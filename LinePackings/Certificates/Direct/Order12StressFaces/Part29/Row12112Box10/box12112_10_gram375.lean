module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram374_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_10_gram375_run0 : Option (Grid 12) := box12112_10_gram375_run0Rows.map Grid.ofRows
private theorem box12112_10_gram375_run0_eq : (box12112_10_gram374_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_10_gram375_run0 := by decide +kernel

private theorem box12112_10_gram375_run : box12112_10_gram374_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_10_gram375_run0 :=
  box12112_10_gram375_run0_eq

private def box12112_10_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram375_run0 0 0 3 6 (37516303597493) false).map Grid.toRows)
private def box12112_10_gram375_left : Option (Grid 12) := box12112_10_gram375_leftRows.map Grid.ofRows
private theorem box12112_10_gram375_left_eq : splitChild? row12112Orientation.signs box12112_10_gram375_run0 0 0 3 6 (37516303597493) false = box12112_10_gram375_left := by decide +kernel

private def box12112_10_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram375_run0 0 0 3 6 (37516303597493) true).map Grid.toRows)
private def box12112_10_gram375_right : Option (Grid 12) := box12112_10_gram375_rightRows.map Grid.ofRows
private theorem box12112_10_gram375_right_eq : splitChild? row12112Orientation.signs box12112_10_gram375_run0 0 0 3 6 (37516303597493) true = box12112_10_gram375_right := by decide +kernel

private def box12112_10_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram375_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
private def box12112_10_gram376_run0 : Option (Grid 12) := box12112_10_gram376_run0Rows.map Grid.ofRows
private theorem box12112_10_gram376_run0_eq : (box12112_10_gram375_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_10_gram376_run0 := by decide +kernel

private theorem box12112_10_gram376_run : box12112_10_gram375_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_10_gram376_run0 :=
  box12112_10_gram376_run0_eq

private def box12112_10_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram376_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram376_left : Option (Grid 12) := box12112_10_gram376_leftRows.map Grid.ofRows
private theorem box12112_10_gram376_left_eq : splitChild? row12112Orientation.signs box12112_10_gram376_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram376_left := by decide +kernel

private def box12112_10_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram376_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram376_right : Option (Grid 12) := box12112_10_gram376_rightRows.map Grid.ofRows
private theorem box12112_10_gram376_right_eq : splitChild? row12112Orientation.signs box12112_10_gram376_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram376_right := by decide +kernel

private theorem box12112_10_gram377_run : box12112_10_gram376_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram376_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram376_left

private def box12112_10_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram376_left 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram377_left : Option (Grid 12) := box12112_10_gram377_leftRows.map Grid.ofRows
private theorem box12112_10_gram377_left_eq : splitChild? row12112Orientation.signs box12112_10_gram376_left 0 0 2 3 (33641050628729) false = box12112_10_gram377_left := by decide +kernel

private def box12112_10_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram376_left 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram377_right : Option (Grid 12) := box12112_10_gram377_rightRows.map Grid.ofRows
private theorem box12112_10_gram377_right_eq : splitChild? row12112Orientation.signs box12112_10_gram376_left 0 0 2 3 (33641050628729) true = box12112_10_gram377_right := by decide +kernel

private def box12112_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram377_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5a3b542a5b87343b2b372b832b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283b263b3724210728572837563b26351636532613251322130))).map Grid.toRows)
private def box12112_10_gram378_run0 : Option (Grid 12) := box12112_10_gram378_run0Rows.map Grid.ofRows
private theorem box12112_10_gram378_run0_eq : (box12112_10_gram377_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5a3b542a5b87343b2b372b832b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283b263b3724210728572837563b26351636532613251322130)) = box12112_10_gram378_run0 := by decide +kernel

private def box12112_10_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram378_run0.bind (run row12112Orientation.signs 13 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5))).map Grid.toRows)
private def box12112_10_gram378_run32 : Option (Grid 12) := box12112_10_gram378_run32Rows.map Grid.ofRows
private theorem box12112_10_gram378_run32_eq : (box12112_10_gram378_run0.bind (run row12112Orientation.signs 13 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5)) = box12112_10_gram378_run32 := by decide +kernel

private theorem box12112_10_gram378_run : box12112_10_gram377_left.bind (run row12112Orientation.signs 45 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5a3b542a5b87343b2b372b832b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283b263b3724210728572837563b26351636532613251322130) = box12112_10_gram378_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5a3b542a5b87343b2b372b832b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283b263b3724210728572837563b26351636532613251322130 box12112_10_gram378_run0_eq (box12112_10_gram378_run32_eq)

def box12112_10_gram378 : Tree 12 := .close 45 0xb2a3b263a253a341431043b2a152b4324251403154baa2b8a8b5a3b542a5b87343b2b372b832b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283b263b3724210728572837563b26351636532613251322130
private theorem box12112_10_gram378_checked : box12112_10_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram378_run (by decide +kernel)

private def box12112_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram377_right.bind (run row12112Orientation.signs 28 0xb263b3729172b263b3727285b263b372753271327285b263b37275327285b263b3727532728575327285752172857283b162813251322130))).map Grid.toRows)
private def box12112_10_gram379_run0 : Option (Grid 12) := box12112_10_gram379_run0Rows.map Grid.ofRows
private theorem box12112_10_gram379_run0_eq : (box12112_10_gram377_right.bind (run row12112Orientation.signs 28 0xb263b3729172b263b3727285b263b372753271327285b263b37275327285b263b3727532728575327285752172857283b162813251322130)) = box12112_10_gram379_run0 := by decide +kernel

private theorem box12112_10_gram379_run : box12112_10_gram377_right.bind (run row12112Orientation.signs 28 0xb263b3729172b263b3727285b263b372753271327285b263b37275327285b263b3727532728575327285752172857283b162813251322130) = box12112_10_gram379_run0 :=
  box12112_10_gram379_run0_eq

private def box12112_10_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram379_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram379_left : Option (Grid 12) := box12112_10_gram379_leftRows.map Grid.ofRows
private theorem box12112_10_gram379_left_eq : splitChild? row12112Orientation.signs box12112_10_gram379_run0 0 0 3 6 (25494626666839) false = box12112_10_gram379_left := by decide +kernel

private def box12112_10_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram379_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram379_right : Option (Grid 12) := box12112_10_gram379_rightRows.map Grid.ofRows
private theorem box12112_10_gram379_right_eq : splitChild? row12112Orientation.signs box12112_10_gram379_run0 0 0 3 6 (25494626666839) true = box12112_10_gram379_right := by decide +kernel

private def box12112_10_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram379_left.bind (run row12112Orientation.signs 29 0xb1a4b4a2a152b132a2b142b1425154bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b1329271))).map Grid.toRows)
private def box12112_10_gram380_run0 : Option (Grid 12) := box12112_10_gram380_run0Rows.map Grid.ofRows
private theorem box12112_10_gram380_run0_eq : (box12112_10_gram379_left.bind (run row12112Orientation.signs 29 0xb1a4b4a2a152b132a2b142b1425154bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b1329271)) = box12112_10_gram380_run0 := by decide +kernel

private theorem box12112_10_gram380_run : box12112_10_gram379_left.bind (run row12112Orientation.signs 29 0xb1a4b4a2a152b132a2b142b1425154bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b1329271) = box12112_10_gram380_run0 :=
  box12112_10_gram380_run0_eq

def box12112_10_gram380 : Tree 12 := .close 29 0xb1a4b4a2a152b132a2b142b1425154bab1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b1329271
private theorem box12112_10_gram380_checked : box12112_10_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram380_run (by decide +kernel)

private def box12112_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram379_right.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b37276b3b263b37272857563b26376b36532))).map Grid.toRows)
private def box12112_10_gram381_run0 : Option (Grid 12) := box12112_10_gram381_run0Rows.map Grid.ofRows
private theorem box12112_10_gram381_run0_eq : (box12112_10_gram379_right.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b37276b3b263b37272857563b26376b36532)) = box12112_10_gram381_run0 := by decide +kernel

private theorem box12112_10_gram381_run : box12112_10_gram379_right.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b37276b3b263b37272857563b26376b36532) = box12112_10_gram381_run0 :=
  box12112_10_gram381_run0_eq

private def box12112_10_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram381_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram381_left : Option (Grid 12) := box12112_10_gram381_leftRows.map Grid.ofRows
private theorem box12112_10_gram381_left_eq : splitChild? row12112Orientation.signs box12112_10_gram381_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram381_left := by decide +kernel

private def box12112_10_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram381_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram381_right : Option (Grid 12) := box12112_10_gram381_rightRows.map Grid.ofRows
private theorem box12112_10_gram381_right_eq : splitChild? row12112Orientation.signs box12112_10_gram381_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram381_right := by decide +kernel

private def box12112_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram381_left.bind (run row12112Orientation.signs 12 0x5231532151bab1a5a1949183b563b3729362b13281329271))).map Grid.toRows)
private def box12112_10_gram382_run0 : Option (Grid 12) := box12112_10_gram382_run0Rows.map Grid.ofRows
private theorem box12112_10_gram382_run0_eq : (box12112_10_gram381_left.bind (run row12112Orientation.signs 12 0x5231532151bab1a5a1949183b563b3729362b13281329271)) = box12112_10_gram382_run0 := by decide +kernel

private theorem box12112_10_gram382_run : box12112_10_gram381_left.bind (run row12112Orientation.signs 12 0x5231532151bab1a5a1949183b563b3729362b13281329271) = box12112_10_gram382_run0 :=
  box12112_10_gram382_run0_eq

def box12112_10_gram382 : Tree 12 := .close 12 0x5231532151bab1a5a1949183b563b3729362b13281329271
private theorem box12112_10_gram382_checked : box12112_10_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram382_run (by decide +kernel)

private def box12112_10_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram381_right.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b1729172a1527132a2b8a8b57283b873b563b832))).map Grid.toRows)
private def box12112_10_gram383_run0 : Option (Grid 12) := box12112_10_gram383_run0Rows.map Grid.ofRows
private theorem box12112_10_gram383_run0_eq : (box12112_10_gram381_right.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b1729172a1527132a2b8a8b57283b873b563b832)) = box12112_10_gram383_run0 := by decide +kernel

private theorem box12112_10_gram383_run : box12112_10_gram381_right.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b1729172a1527132a2b8a8b57283b873b563b832) = box12112_10_gram383_run0 :=
  box12112_10_gram383_run0_eq

def box12112_10_gram383 : Tree 12 := .close 14 0xb1a5a194b563b372b1729172a1527132a2b8a8b57283b873b563b832
private theorem box12112_10_gram383_checked : box12112_10_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram381_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram383_run (by decide +kernel)

def box12112_10_gram381 : Tree 12 := .split 14 0xb263b37272857563b263b37276b3b263b37272857563b26376b36532 2 8 (-147433459880095) box12112_10_gram382 box12112_10_gram383
private theorem box12112_10_gram381_checked : box12112_10_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram381_run box12112_10_gram381_left_eq box12112_10_gram381_right_eq box12112_10_gram382_checked box12112_10_gram383_checked

def box12112_10_gram379 : Tree 12 := .split 28 0xb263b3729172b263b3727285b263b372753271327285b263b37275327285b263b3727532728575327285752172857283b162813251322130 3 6 (25494626666839) box12112_10_gram380 box12112_10_gram381
private theorem box12112_10_gram379_checked : box12112_10_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram379_run box12112_10_gram379_left_eq box12112_10_gram379_right_eq box12112_10_gram380_checked box12112_10_gram381_checked

def box12112_10_gram377 : Tree 12 := .split 0 0x0 2 3 (33641050628729) box12112_10_gram378 box12112_10_gram379
private theorem box12112_10_gram377_checked : box12112_10_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram377_run box12112_10_gram377_left_eq box12112_10_gram377_right_eq box12112_10_gram378_checked box12112_10_gram379_checked

private def box12112_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram376_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563b263a6b2b832a2b8b387b873b263b832b387a8b5b8326532b3875386b873b563b263b372b832b173b263b3726532513242985386928672838163863272858652))).map Grid.toRows)
private def box12112_10_gram384_run0 : Option (Grid 12) := box12112_10_gram384_run0Rows.map Grid.ofRows
private theorem box12112_10_gram384_run0_eq : (box12112_10_gram376_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563b263a6b2b832a2b8b387b873b263b832b387a8b5b8326532b3875386b873b563b263b372b832b173b263b3726532513242985386928672838163863272858652)) = box12112_10_gram384_run0 := by decide +kernel

private def box12112_10_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram384_run0.bind (run row12112Orientation.signs 22 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563))).map Grid.toRows)
private def box12112_10_gram384_run32 : Option (Grid 12) := box12112_10_gram384_run32Rows.map Grid.ofRows
private theorem box12112_10_gram384_run32_eq : (box12112_10_gram384_run0.bind (run row12112Orientation.signs 22 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563)) = box12112_10_gram384_run32 := by decide +kernel

private theorem box12112_10_gram384_run : box12112_10_gram376_right.bind (run row12112Orientation.signs 54 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563b263a6b2b832a2b8b387b873b263b832b387a8b5b8326532b3875386b873b563b263b372b832b173b263b3726532513242985386928672838163863272858652) = box12112_10_gram384_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563b263a6b2b832a2b8b387b873b263b832b387a8b5b8326532b3875386b873b563b263b372b832b173b263b3726532513242985386928672838163863272858652 box12112_10_gram384_run0_eq (box12112_10_gram384_run32_eq)

def box12112_10_gram384 : Tree 12 := .close 54 0xb1a4b45343b2b132425154bab387a186a8b542a5b873b563b263b832b432a6b8a2b8b387a8b542a5b873b563b263a6b2b832a2b8b387b873b263b832b387a8b5b8326532b3875386b873b563b263b372b832b173b263b3726532513242985386928672838163863272858652
private theorem box12112_10_gram384_checked : box12112_10_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram376_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram384_run (by decide +kernel)

def box12112_10_gram376 : Tree 12 := .split 7 0x75637683b2635163516265326132 2 8 (-135756195730785) box12112_10_gram377 box12112_10_gram384
private theorem box12112_10_gram376_checked : box12112_10_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram376_run box12112_10_gram376_left_eq box12112_10_gram376_right_eq box12112_10_gram377_checked box12112_10_gram384_checked

private def box12112_10_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram375_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b173b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_10_gram385_run0 : Option (Grid 12) := box12112_10_gram385_run0Rows.map Grid.ofRows
private theorem box12112_10_gram385_run0_eq : (box12112_10_gram375_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b173b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132)) = box12112_10_gram385_run0 := by decide +kernel

private theorem box12112_10_gram385_run : box12112_10_gram375_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b173b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132) = box12112_10_gram385_run0 :=
  box12112_10_gram385_run0_eq

private def box12112_10_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram385_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram385_left : Option (Grid 12) := box12112_10_gram385_leftRows.map Grid.ofRows
private theorem box12112_10_gram385_left_eq : splitChild? row12112Orientation.signs box12112_10_gram385_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram385_left := by decide +kernel

private def box12112_10_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram385_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram385_right : Option (Grid 12) := box12112_10_gram385_rightRows.map Grid.ofRows
private theorem box12112_10_gram385_right_eq : splitChild? row12112Orientation.signs box12112_10_gram385_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram385_right := by decide +kernel

private def box12112_10_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram385_left.bind (run row12112Orientation.signs 4 0xb263b372a2857283))).map Grid.toRows)
private def box12112_10_gram386_run0 : Option (Grid 12) := box12112_10_gram386_run0Rows.map Grid.ofRows
private theorem box12112_10_gram386_run0_eq : (box12112_10_gram385_left.bind (run row12112Orientation.signs 4 0xb263b372a2857283)) = box12112_10_gram386_run0 := by decide +kernel

private theorem box12112_10_gram386_run : box12112_10_gram385_left.bind (run row12112Orientation.signs 4 0xb263b372a2857283) = box12112_10_gram386_run0 :=
  box12112_10_gram386_run0_eq

private def box12112_10_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram386_run0 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram386_left : Option (Grid 12) := box12112_10_gram386_leftRows.map Grid.ofRows
private theorem box12112_10_gram386_left_eq : splitChild? row12112Orientation.signs box12112_10_gram386_run0 0 0 2 3 (33641050628729) false = box12112_10_gram386_left := by decide +kernel

private def box12112_10_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram386_run0 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram386_right : Option (Grid 12) := box12112_10_gram386_rightRows.map Grid.ofRows
private theorem box12112_10_gram386_right_eq : splitChild? row12112Orientation.signs box12112_10_gram386_run0 0 0 2 3 (33641050628729) true = box12112_10_gram386_right := by decide +kernel

private def box12112_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram386_left.bind (run row12112Orientation.signs 32 0x51bab1a4b532b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b372b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130))).map Grid.toRows)
private def box12112_10_gram387_run0 : Option (Grid 12) := box12112_10_gram387_run0Rows.map Grid.ofRows
private theorem box12112_10_gram387_run0_eq : (box12112_10_gram386_left.bind (run row12112Orientation.signs 32 0x51bab1a4b532b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b372b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130)) = box12112_10_gram387_run0 := by decide +kernel

private def box12112_10_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram387_run0.bind (run row12112Orientation.signs 3 0x51bab1a4b532))).map Grid.toRows)
private def box12112_10_gram387_run32 : Option (Grid 12) := box12112_10_gram387_run32Rows.map Grid.ofRows
private theorem box12112_10_gram387_run32_eq : (box12112_10_gram387_run0.bind (run row12112Orientation.signs 3 0x51bab1a4b532)) = box12112_10_gram387_run32 := by decide +kernel

private theorem box12112_10_gram387_run : box12112_10_gram386_left.bind (run row12112Orientation.signs 35 0x51bab1a4b532b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b372b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130) = box12112_10_gram387_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a4b532b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b372b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130 box12112_10_gram387_run0_eq (box12112_10_gram387_run32_eq)

def box12112_10_gram387 : Tree 12 := .close 35 0x51bab1a4b532b432b132a132a341a3b542a543b2a152425154baa2b8a8b5b873b563b372b832b532b432425154baa3b6b563b263b37242107283b2635163b372613251322130
private theorem box12112_10_gram387_checked : box12112_10_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram387_run (by decide +kernel)

private def box12112_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram386_right.bind (run row12112Orientation.signs 24 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130))).map Grid.toRows)
private def box12112_10_gram388_run0 : Option (Grid 12) := box12112_10_gram388_run0Rows.map Grid.ofRows
private theorem box12112_10_gram388_run0_eq : (box12112_10_gram386_right.bind (run row12112Orientation.signs 24 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130)) = box12112_10_gram388_run0 := by decide +kernel

private theorem box12112_10_gram388_run : box12112_10_gram386_right.bind (run row12112Orientation.signs 24 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130) = box12112_10_gram388_run0 :=
  box12112_10_gram388_run0_eq

private def box12112_10_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram388_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram388_left : Option (Grid 12) := box12112_10_gram388_leftRows.map Grid.ofRows
private theorem box12112_10_gram388_left_eq : splitChild? row12112Orientation.signs box12112_10_gram388_run0 0 0 3 6 (49537980528146) false = box12112_10_gram388_left := by decide +kernel

private def box12112_10_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram388_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram388_right : Option (Grid 12) := box12112_10_gram388_rightRows.map Grid.ofRows
private theorem box12112_10_gram388_right_eq : splitChild? row12112Orientation.signs box12112_10_gram388_run0 0 0 3 6 (49537980528146) true = box12112_10_gram388_right := by decide +kernel

private def box12112_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram388_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba72857563b263b372a152b132a2b1728576b3b5637563b263b372b132728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b3726532))).map Grid.toRows)
private def box12112_10_gram389_run0 : Option (Grid 12) := box12112_10_gram389_run0Rows.map Grid.ofRows
private theorem box12112_10_gram389_run0_eq : (box12112_10_gram388_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba72857563b263b372a152b132a2b1728576b3b5637563b263b372b132728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b3726532)) = box12112_10_gram389_run0 := by decide +kernel

private def box12112_10_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram389_run0.bind (run row12112Orientation.signs 20 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba7285))).map Grid.toRows)
private def box12112_10_gram389_run32 : Option (Grid 12) := box12112_10_gram389_run32Rows.map Grid.ofRows
private theorem box12112_10_gram389_run32_eq : (box12112_10_gram389_run0.bind (run row12112Orientation.signs 20 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba7285)) = box12112_10_gram389_run32 := by decide +kernel

private theorem box12112_10_gram389_run : box12112_10_gram388_left.bind (run row12112Orientation.signs 52 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba72857563b263b372a152b132a2b1728576b3b5637563b263b372b132728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b3726532) = box12112_10_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba72857563b263b372a152b132a2b1728576b3b5637563b263b372b132728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b3726532 box12112_10_gram389_run0_eq (box12112_10_gram389_run32_eq)

def box12112_10_gram389 : Tree 12 := .close 52 0x51baa1b5b1a4b4a2a152a2b142b1b1a5a194b563b263b3729172a152b1327132a2b1425154ba72857563b263b372a152b132a2b1728576b3b5637563b263b372b132728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b3726532
private theorem box12112_10_gram389_checked : box12112_10_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram389_run (by decide +kernel)

private def box12112_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram388_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b3629162b1326132))).map Grid.toRows)
private def box12112_10_gram390_run0 : Option (Grid 12) := box12112_10_gram390_run0Rows.map Grid.ofRows
private theorem box12112_10_gram390_run0_eq : (box12112_10_gram388_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b3629162b1326132)) = box12112_10_gram390_run0 := by decide +kernel

private theorem box12112_10_gram390_run : box12112_10_gram388_right.bind (run row12112Orientation.signs 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b3629162b1326132) = box12112_10_gram390_run0 :=
  box12112_10_gram390_run0_eq

def box12112_10_gram390 : Tree 12 := .close 13 0x51bab1a5a152b132a2b1b1a5a194b563b263b3629162b1326132
private theorem box12112_10_gram390_checked : box12112_10_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram390_run (by decide +kernel)

def box12112_10_gram388 : Tree 12 := .split 24 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130 3 6 (49537980528146) box12112_10_gram389 box12112_10_gram390
private theorem box12112_10_gram388_checked : box12112_10_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram388_run box12112_10_gram388_left_eq box12112_10_gram388_right_eq box12112_10_gram389_checked box12112_10_gram390_checked

def box12112_10_gram386 : Tree 12 := .split 4 0xb263b372a2857283 2 3 (33641050628729) box12112_10_gram387 box12112_10_gram388
private theorem box12112_10_gram386_checked : box12112_10_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram386_run box12112_10_gram386_left_eq box12112_10_gram386_right_eq box12112_10_gram387_checked box12112_10_gram388_checked

private def box12112_10_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram385_right.bind (run row12112Orientation.signs 32 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b542a5b873b563b263b832a6326532a2b8b387a8b5a3b5a385b873b563b263b832b387429653869286a8b5b873b863b563b2638163b37286327283b263b3728652))).map Grid.toRows)
private def box12112_10_gram391_run0 : Option (Grid 12) := box12112_10_gram391_run0Rows.map Grid.ofRows
private theorem box12112_10_gram391_run0_eq : (box12112_10_gram385_right.bind (run row12112Orientation.signs 32 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b542a5b873b563b263b832a6326532a2b8b387a8b5a3b5a385b873b563b263b832b387429653869286a8b5b873b863b563b2638163b37286327283b263b3728652)) = box12112_10_gram391_run0 := by decide +kernel

private def box12112_10_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram391_run0.bind (run row12112Orientation.signs 14 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b5))).map Grid.toRows)
private def box12112_10_gram391_run32 : Option (Grid 12) := box12112_10_gram391_run32Rows.map Grid.ofRows
private theorem box12112_10_gram391_run32_eq : (box12112_10_gram391_run0.bind (run row12112Orientation.signs 14 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b5)) = box12112_10_gram391_run32 := by decide +kernel

private theorem box12112_10_gram391_run : box12112_10_gram385_right.bind (run row12112Orientation.signs 46 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b542a5b873b563b263b832a6326532a2b8b387a8b5a3b5a385b873b563b263b832b387429653869286a8b5b873b863b563b2638163b37286327283b263b3728652) = box12112_10_gram391_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b542a5b873b563b263b832a6326532a2b8b387a8b5a3b5a385b873b563b263b832b387429653869286a8b5b873b863b563b2638163b37286327283b263b3728652 box12112_10_gram391_run0_eq (box12112_10_gram391_run32_eq)

def box12112_10_gram391 : Tree 12 := .close 46 0x543154ba51baa186a865b1a443b2b432b1325132a6b8b387a186a8b542a5b873b563b263b832a6326532a2b8b387a8b5a3b5a385b873b563b263b832b387429653869286a8b5b873b863b563b2638163b37286327283b263b3728652
private theorem box12112_10_gram391_checked : box12112_10_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram391_run (by decide +kernel)

def box12112_10_gram385 : Tree 12 := .split 26 0xb263b372b263b372b263b372b173b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132 2 8 (-135756195730785) box12112_10_gram386 box12112_10_gram391
private theorem box12112_10_gram385_checked : box12112_10_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram385_run box12112_10_gram385_left_eq box12112_10_gram385_right_eq box12112_10_gram386_checked box12112_10_gram391_checked

def box12112_10_gram375 : Tree 12 := .split 1 0x2130 3 6 (37516303597493) box12112_10_gram376 box12112_10_gram385
theorem box12112_10_gram375_checked : box12112_10_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram375_run box12112_10_gram375_left_eq box12112_10_gram375_right_eq box12112_10_gram376_checked box12112_10_gram385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
