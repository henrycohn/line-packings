module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram392_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_12_gram393_run0 : Option (Grid 12) := box12112_12_gram393_run0Rows.map Grid.ofRows
private theorem box12112_12_gram393_run0_eq : (box12112_12_gram392_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_12_gram393_run0 := by decide +kernel

private theorem box12112_12_gram393_run : box12112_12_gram392_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_12_gram393_run0 :=
  box12112_12_gram393_run0_eq

private def box12112_12_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram393_run0 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram393_left : Option (Grid 12) := box12112_12_gram393_leftRows.map Grid.ofRows
private theorem box12112_12_gram393_left_eq : splitChild? row12112Orientation.signs box12112_12_gram393_run0 0 0 3 6 (38275011048465) false = box12112_12_gram393_left := by decide +kernel

private def box12112_12_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram393_run0 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram393_right : Option (Grid 12) := box12112_12_gram393_rightRows.map Grid.ofRows
private theorem box12112_12_gram393_right_eq : splitChild? row12112Orientation.signs box12112_12_gram393_run0 0 0 3 6 (38275011048465) true = box12112_12_gram393_right := by decide +kernel

private def box12112_12_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram393_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
private def box12112_12_gram394_run0 : Option (Grid 12) := box12112_12_gram394_run0Rows.map Grid.ofRows
private theorem box12112_12_gram394_run0_eq : (box12112_12_gram393_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_12_gram394_run0 := by decide +kernel

private theorem box12112_12_gram394_run : box12112_12_gram393_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_12_gram394_run0 :=
  box12112_12_gram394_run0_eq

private def box12112_12_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram394_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram394_left : Option (Grid 12) := box12112_12_gram394_leftRows.map Grid.ofRows
private theorem box12112_12_gram394_left_eq : splitChild? row12112Orientation.signs box12112_12_gram394_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram394_left := by decide +kernel

private def box12112_12_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram394_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram394_right : Option (Grid 12) := box12112_12_gram394_rightRows.map Grid.ofRows
private theorem box12112_12_gram394_right_eq : splitChild? row12112Orientation.signs box12112_12_gram394_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram394_right := by decide +kernel

private def box12112_12_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram394_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_12_gram395_run0 : Option (Grid 12) := box12112_12_gram395_run0Rows.map Grid.ofRows
private theorem box12112_12_gram395_run0_eq : (box12112_12_gram394_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_12_gram395_run0 := by decide +kernel

private theorem box12112_12_gram395_run : box12112_12_gram394_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_12_gram395_run0 :=
  box12112_12_gram395_run0_eq

private def box12112_12_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram395_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram395_left : Option (Grid 12) := box12112_12_gram395_leftRows.map Grid.ofRows
private theorem box12112_12_gram395_left_eq : splitChild? row12112Orientation.signs box12112_12_gram395_run0 0 0 2 3 (34464347539126) false = box12112_12_gram395_left := by decide +kernel

private def box12112_12_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram395_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram395_right : Option (Grid 12) := box12112_12_gram395_rightRows.map Grid.ofRows
private theorem box12112_12_gram395_right_eq : splitChild? row12112Orientation.signs box12112_12_gram395_run0 0 0 2 3 (34464347539126) true = box12112_12_gram395_right := by decide +kernel

private def box12112_12_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram395_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5a3b5b873b563b26343b2b372b832b432425154baa3b6b563b263b372b263b3727283b173b263b372728575324210728572837563b26351636532613251322130))).map Grid.toRows)
private def box12112_12_gram396_run0 : Option (Grid 12) := box12112_12_gram396_run0Rows.map Grid.ofRows
private theorem box12112_12_gram396_run0_eq : (box12112_12_gram395_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5a3b5b873b563b26343b2b372b832b432425154baa3b6b563b263b372b263b3727283b173b263b372728575324210728572837563b26351636532613251322130)) = box12112_12_gram396_run0 := by decide +kernel

private def box12112_12_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram396_run0.bind (run row12112Orientation.signs 15 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5))).map Grid.toRows)
private def box12112_12_gram396_run32 : Option (Grid 12) := box12112_12_gram396_run32Rows.map Grid.ofRows
private theorem box12112_12_gram396_run32_eq : (box12112_12_gram396_run0.bind (run row12112Orientation.signs 15 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5)) = box12112_12_gram396_run32 := by decide +kernel

private theorem box12112_12_gram396_run : box12112_12_gram395_left.bind (run row12112Orientation.signs 47 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5a3b5b873b563b26343b2b372b832b432425154baa3b6b563b263b372b263b3727283b173b263b372728575324210728572837563b26351636532613251322130) = box12112_12_gram396_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5a3b5b873b563b26343b2b372b832b432425154baa3b6b563b263b372b263b3727283b173b263b372728575324210728572837563b26351636532613251322130 box12112_12_gram396_run0_eq (box12112_12_gram396_run32_eq)

def box12112_12_gram396 : Tree 12 := .close 47 0x51bab1a4b432b132a132a341431043b2b372a1524251403154baa2b8a8b5a3b5b873b563b26343b2b372b832b432425154baa3b6b563b263b372b263b3727283b173b263b372728575324210728572837563b26351636532613251322130
private theorem box12112_12_gram396_checked : box12112_12_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram396_run (by decide +kernel)

private def box12112_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram395_right.bind (run row12112Orientation.signs 32 0x7285b263b3729172753271327285b263b37275327285b263b37275327285b263b3727532728575327285503275217285728375635063b16265328132513260322130))).map Grid.toRows)
private def box12112_12_gram397_run0 : Option (Grid 12) := box12112_12_gram397_run0Rows.map Grid.ofRows
private theorem box12112_12_gram397_run0_eq : (box12112_12_gram395_right.bind (run row12112Orientation.signs 32 0x7285b263b3729172753271327285b263b37275327285b263b37275327285b263b3727532728575327285503275217285728375635063b16265328132513260322130)) = box12112_12_gram397_run0 := by decide +kernel

private def box12112_12_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram397_run0.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram397_run32 : Option (Grid 12) := box12112_12_gram397_run32Rows.map Grid.ofRows
private theorem box12112_12_gram397_run32_eq : (box12112_12_gram397_run0.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram397_run32 := by decide +kernel

private theorem box12112_12_gram397_run : box12112_12_gram395_right.bind (run row12112Orientation.signs 33 0x7285b263b3729172753271327285b263b37275327285b263b37275327285b263b3727532728575327285503275217285728375635063b16265328132513260322130) = box12112_12_gram397_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x7285b263b3729172753271327285b263b37275327285b263b37275327285b263b3727532728575327285503275217285728375635063b16265328132513260322130 box12112_12_gram397_run0_eq (box12112_12_gram397_run32_eq)

private def box12112_12_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram397_run32 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram397_left : Option (Grid 12) := box12112_12_gram397_leftRows.map Grid.ofRows
private theorem box12112_12_gram397_left_eq : splitChild? row12112Orientation.signs box12112_12_gram397_run32 0 0 3 6 (26281139228100) false = box12112_12_gram397_left := by decide +kernel

private def box12112_12_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram397_run32 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram397_right : Option (Grid 12) := box12112_12_gram397_rightRows.map Grid.ofRows
private theorem box12112_12_gram397_right_eq : splitChild? row12112Orientation.signs box12112_12_gram397_run32 0 0 3 6 (26281139228100) true = box12112_12_gram397_right := by decide +kernel

private def box12112_12_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram397_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5a152a2b1b1a5a152a2b1b1a5a1949183b563b3729362b1329271b263b372b263b3726532))).map Grid.toRows)
private def box12112_12_gram398_run0 : Option (Grid 12) := box12112_12_gram398_run0Rows.map Grid.ofRows
private theorem box12112_12_gram398_run0_eq : (box12112_12_gram397_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5a152a2b1b1a5a152a2b1b1a5a1949183b563b3729362b1329271b263b372b263b3726532)) = box12112_12_gram398_run0 := by decide +kernel

private theorem box12112_12_gram398_run : box12112_12_gram397_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5a152a2b1b1a5a152a2b1b1a5a1949183b563b3729362b1329271b263b372b263b3726532) = box12112_12_gram398_run0 :=
  box12112_12_gram398_run0_eq

def box12112_12_gram398 : Tree 12 := .close 24 0xb1a2a152a2b1a25151bab1a5a152a2b1b1a5a152a2b1b1a5a1949183b563b3729362b1329271b263b372b263b3726532
private theorem box12112_12_gram398_checked : box12112_12_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram397_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram398_run (by decide +kernel)

private def box12112_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram397_right.bind (run row12112Orientation.signs 20 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372936265329271))).map Grid.toRows)
private def box12112_12_gram399_run0 : Option (Grid 12) := box12112_12_gram399_run0Rows.map Grid.ofRows
private theorem box12112_12_gram399_run0_eq : (box12112_12_gram397_right.bind (run row12112Orientation.signs 20 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372936265329271)) = box12112_12_gram399_run0 := by decide +kernel

private theorem box12112_12_gram399_run : box12112_12_gram397_right.bind (run row12112Orientation.signs 20 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372936265329271) = box12112_12_gram399_run0 :=
  box12112_12_gram399_run0_eq

private def box12112_12_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram399_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram399_left : Option (Grid 12) := box12112_12_gram399_leftRows.map Grid.ofRows
private theorem box12112_12_gram399_left_eq : splitChild? row12112Orientation.signs box12112_12_gram399_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram399_left := by decide +kernel

private def box12112_12_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram399_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram399_right : Option (Grid 12) := box12112_12_gram399_rightRows.map Grid.ofRows
private theorem box12112_12_gram399_right_eq : splitChild? row12112Orientation.signs box12112_12_gram399_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram399_right := by decide +kernel

private def box12112_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram399_left.bind (run row12112Orientation.signs 13 0x80525032825132515321815051bab1a5a1949183508280528132))).map Grid.toRows)
private def box12112_12_gram400_run0 : Option (Grid 12) := box12112_12_gram400_run0Rows.map Grid.ofRows
private theorem box12112_12_gram400_run0_eq : (box12112_12_gram399_left.bind (run row12112Orientation.signs 13 0x80525032825132515321815051bab1a5a1949183508280528132)) = box12112_12_gram400_run0 := by decide +kernel

private theorem box12112_12_gram400_run : box12112_12_gram399_left.bind (run row12112Orientation.signs 13 0x80525032825132515321815051bab1a5a1949183508280528132) = box12112_12_gram400_run0 :=
  box12112_12_gram400_run0_eq

def box12112_12_gram400 : Tree 12 := .close 13 0x80525032825132515321815051bab1a5a1949183508280528132
private theorem box12112_12_gram400_checked : box12112_12_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram399_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram400_run (by decide +kernel)

private def box12112_12_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram399_right.bind (run row12112Orientation.signs 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283))).map Grid.toRows)
private def box12112_12_gram401_run0 : Option (Grid 12) := box12112_12_gram401_run0Rows.map Grid.ofRows
private theorem box12112_12_gram401_run0_eq : (box12112_12_gram399_right.bind (run row12112Orientation.signs 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283)) = box12112_12_gram401_run0 := by decide +kernel

private theorem box12112_12_gram401_run : box12112_12_gram399_right.bind (run row12112Orientation.signs 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283) = box12112_12_gram401_run0 :=
  box12112_12_gram401_run0_eq

def box12112_12_gram401 : Tree 12 := .close 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283
private theorem box12112_12_gram401_checked : box12112_12_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram401_run (by decide +kernel)

def box12112_12_gram399 : Tree 12 := .split 20 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372936265329271 2 8 (-148025120143702) box12112_12_gram400 box12112_12_gram401
private theorem box12112_12_gram399_checked : box12112_12_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram399_run box12112_12_gram399_left_eq box12112_12_gram399_right_eq box12112_12_gram400_checked box12112_12_gram401_checked

def box12112_12_gram397 : Tree 12 := .split 33 0x7285b263b3729172753271327285b263b37275327285b263b37275327285b263b3727532728575327285503275217285728375635063b16265328132513260322130 3 6 (26281139228100) box12112_12_gram398 box12112_12_gram399
private theorem box12112_12_gram397_checked : box12112_12_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram397_run box12112_12_gram397_left_eq box12112_12_gram397_right_eq box12112_12_gram398_checked box12112_12_gram399_checked

def box12112_12_gram395 : Tree 12 := .split 1 0xa285 2 3 (34464347539126) box12112_12_gram396 box12112_12_gram397
private theorem box12112_12_gram395_checked : box12112_12_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram395_run box12112_12_gram395_left_eq box12112_12_gram395_right_eq box12112_12_gram396_checked box12112_12_gram397_checked

private def box12112_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram394_right.bind (run row12112Orientation.signs 32 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5a265b873b563b263b8326532b3875386b873b263b8326532b387a385b832a8b5b873b863b563b263b372b173b263b37242985386928672838163863272858652))).map Grid.toRows)
private def box12112_12_gram402_run0 : Option (Grid 12) := box12112_12_gram402_run0Rows.map Grid.ofRows
private theorem box12112_12_gram402_run0_eq : (box12112_12_gram394_right.bind (run row12112Orientation.signs 32 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5a265b873b563b263b8326532b3875386b873b263b8326532b387a385b832a8b5b873b863b563b263b372b173b263b37242985386928672838163863272858652)) = box12112_12_gram402_run0 := by decide +kernel

private def box12112_12_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram402_run0.bind (run row12112Orientation.signs 32 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5))).map Grid.toRows)
private def box12112_12_gram402_run32 : Option (Grid 12) := box12112_12_gram402_run32Rows.map Grid.ofRows
private theorem box12112_12_gram402_run32_eq : (box12112_12_gram402_run0.bind (run row12112Orientation.signs 32 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5)) = box12112_12_gram402_run32 := by decide +kernel

private def box12112_12_gram402_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram402_run32.bind (run row12112Orientation.signs 6 0xb1a4b453a132a34154baa2b8))).map Grid.toRows)
private def box12112_12_gram402_run64 : Option (Grid 12) := box12112_12_gram402_run64Rows.map Grid.ofRows
private theorem box12112_12_gram402_run64_eq : (box12112_12_gram402_run32.bind (run row12112Orientation.signs 6 0xb1a4b453a132a34154baa2b8)) = box12112_12_gram402_run64 := by decide +kernel

private theorem box12112_12_gram402_run : box12112_12_gram394_right.bind (run row12112Orientation.signs 70 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5a265b873b563b263b8326532b3875386b873b263b8326532b387a385b832a8b5b873b863b563b263b372b173b263b37242985386928672838163863272858652) = box12112_12_gram402_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5a265b873b563b263b8326532b3875386b873b263b8326532b387a385b832a8b5b873b863b563b263b372b173b263b37242985386928672838163863272858652 box12112_12_gram402_run0_eq (run_from_eq row12112Orientation.signs 32 6 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5 box12112_12_gram402_run32_eq (box12112_12_gram402_run64_eq))

def box12112_12_gram402 : Tree 12 := .close 70 0xb1a4b453a132a34154baa2b8a186a8b5a3b5b873b563b263b45343b2b832425154baa6b8b38742a5b873b563b263a6b2b832b432b132a2b8b38742a5b873b263b8325132a2b8b3875386a8b5a265b873b563b263b8326532b3875386b873b263b8326532b387a385b832a8b5b873b863b563b263b372b173b263b37242985386928672838163863272858652
private theorem box12112_12_gram402_checked : box12112_12_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram402_run (by decide +kernel)

def box12112_12_gram394 : Tree 12 := .split 7 0x75637683b2635163516265326132 2 8 (-136392300865727) box12112_12_gram395 box12112_12_gram402
private theorem box12112_12_gram394_checked : box12112_12_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram394_run box12112_12_gram394_left_eq box12112_12_gram394_right_eq box12112_12_gram395_checked box12112_12_gram402_checked

private def box12112_12_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram393_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_12_gram403_run0 : Option (Grid 12) := box12112_12_gram403_run0Rows.map Grid.ofRows
private theorem box12112_12_gram403_run0_eq : (box12112_12_gram393_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132)) = box12112_12_gram403_run0 := by decide +kernel

private theorem box12112_12_gram403_run : box12112_12_gram393_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132) = box12112_12_gram403_run0 :=
  box12112_12_gram403_run0_eq

private def box12112_12_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram403_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram403_left : Option (Grid 12) := box12112_12_gram403_leftRows.map Grid.ofRows
private theorem box12112_12_gram403_left_eq : splitChild? row12112Orientation.signs box12112_12_gram403_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram403_left := by decide +kernel

private def box12112_12_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram403_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram403_right : Option (Grid 12) := box12112_12_gram403_rightRows.map Grid.ofRows
private theorem box12112_12_gram403_right_eq : splitChild? row12112Orientation.signs box12112_12_gram403_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram403_right := by decide +kernel

private def box12112_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram403_left.bind (run row12112Orientation.signs 3 0x72857283b173))).map Grid.toRows)
private def box12112_12_gram404_run0 : Option (Grid 12) := box12112_12_gram404_run0Rows.map Grid.ofRows
private theorem box12112_12_gram404_run0_eq : (box12112_12_gram403_left.bind (run row12112Orientation.signs 3 0x72857283b173)) = box12112_12_gram404_run0 := by decide +kernel

private theorem box12112_12_gram404_run : box12112_12_gram403_left.bind (run row12112Orientation.signs 3 0x72857283b173) = box12112_12_gram404_run0 :=
  box12112_12_gram404_run0_eq

private def box12112_12_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram404_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram404_left : Option (Grid 12) := box12112_12_gram404_leftRows.map Grid.ofRows
private theorem box12112_12_gram404_left_eq : splitChild? row12112Orientation.signs box12112_12_gram404_run0 0 0 2 3 (34464347539126) false = box12112_12_gram404_left := by decide +kernel

private def box12112_12_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram404_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram404_right : Option (Grid 12) := box12112_12_gram404_rightRows.map Grid.ofRows
private theorem box12112_12_gram404_right_eq : splitChild? row12112Orientation.signs box12112_12_gram404_run0 0 0 2 3 (34464347539126) true = box12112_12_gram404_right := by decide +kernel

private def box12112_12_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram404_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a1524031a2b8a8b5a3b5b87343b2b372b832425154bab532b432b263b372425154baa3b6b563b263b37242107283b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_12_gram405_run0 : Option (Grid 12) := box12112_12_gram405_run0Rows.map Grid.ofRows
private theorem box12112_12_gram405_run0_eq : (box12112_12_gram404_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a1524031a2b8a8b5a3b5b87343b2b372b832425154bab532b432b263b372425154baa3b6b563b263b37242107283b2635163b3726532613251322130)) = box12112_12_gram405_run0 := by decide +kernel

private def box12112_12_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram405_run0.bind (run row12112Orientation.signs 2 0xb2a3a253))).map Grid.toRows)
private def box12112_12_gram405_run32 : Option (Grid 12) := box12112_12_gram405_run32Rows.map Grid.ofRows
private theorem box12112_12_gram405_run32_eq : (box12112_12_gram405_run0.bind (run row12112Orientation.signs 2 0xb2a3a253)) = box12112_12_gram405_run32 := by decide +kernel

private theorem box12112_12_gram405_run : box12112_12_gram404_left.bind (run row12112Orientation.signs 34 0xb2a3a253a3414310a1524031a2b8a8b5a3b5b87343b2b372b832425154bab532b432b263b372425154baa3b6b563b263b37242107283b2635163b3726532613251322130) = box12112_12_gram405_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb2a3a253a3414310a1524031a2b8a8b5a3b5b87343b2b372b832425154bab532b432b263b372425154baa3b6b563b263b37242107283b2635163b3726532613251322130 box12112_12_gram405_run0_eq (box12112_12_gram405_run32_eq)

def box12112_12_gram405 : Tree 12 := .close 34 0xb2a3a253a3414310a1524031a2b8a8b5a3b5b87343b2b372b832425154bab532b432b263b372425154baa3b6b563b263b37242107283b2635163b3726532613251322130
private theorem box12112_12_gram405_checked : box12112_12_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram405_run (by decide +kernel)

private def box12112_12_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram404_right.bind (run row12112Orientation.signs 18 0x9271b263b3727285b263b372b263b37275327285b263b372753272857283753251322130))).map Grid.toRows)
private def box12112_12_gram406_run0 : Option (Grid 12) := box12112_12_gram406_run0Rows.map Grid.ofRows
private theorem box12112_12_gram406_run0_eq : (box12112_12_gram404_right.bind (run row12112Orientation.signs 18 0x9271b263b3727285b263b372b263b37275327285b263b372753272857283753251322130)) = box12112_12_gram406_run0 := by decide +kernel

private theorem box12112_12_gram406_run : box12112_12_gram404_right.bind (run row12112Orientation.signs 18 0x9271b263b3727285b263b372b263b37275327285b263b372753272857283753251322130) = box12112_12_gram406_run0 :=
  box12112_12_gram406_run0_eq

private def box12112_12_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram406_run0 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram406_left : Option (Grid 12) := box12112_12_gram406_leftRows.map Grid.ofRows
private theorem box12112_12_gram406_left_eq : splitChild? row12112Orientation.signs box12112_12_gram406_run0 0 0 3 6 (50268882868830) false = box12112_12_gram406_left := by decide +kernel

private def box12112_12_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram406_run0 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram406_right : Option (Grid 12) := box12112_12_gram406_rightRows.map Grid.ofRows
private theorem box12112_12_gram406_right_eq : splitChild? row12112Orientation.signs box12112_12_gram406_run0 0 0 3 6 (50268882868830) true = box12112_12_gram406_right := by decide +kernel

private def box12112_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram406_left.bind (run row12112Orientation.signs 5 0xb563b132b37293626532))).map Grid.toRows)
private def box12112_12_gram407_run0 : Option (Grid 12) := box12112_12_gram407_run0Rows.map Grid.ofRows
private theorem box12112_12_gram407_run0_eq : (box12112_12_gram406_left.bind (run row12112Orientation.signs 5 0xb563b132b37293626532)) = box12112_12_gram407_run0 := by decide +kernel

private theorem box12112_12_gram407_run : box12112_12_gram406_left.bind (run row12112Orientation.signs 5 0xb563b132b37293626532) = box12112_12_gram407_run0 :=
  box12112_12_gram407_run0_eq

private def box12112_12_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram407_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram407_left : Option (Grid 12) := box12112_12_gram407_leftRows.map Grid.ofRows
private theorem box12112_12_gram407_left_eq : splitChild? row12112Orientation.signs box12112_12_gram407_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram407_left := by decide +kernel

private def box12112_12_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram407_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram407_right : Option (Grid 12) := box12112_12_gram407_rightRows.map Grid.ofRows
private theorem box12112_12_gram407_right_eq : splitChild? row12112Orientation.signs box12112_12_gram407_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram407_right := by decide +kernel

private def box12112_12_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram407_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132))).map Grid.toRows)
private def box12112_12_gram408_run0 : Option (Grid 12) := box12112_12_gram408_run0Rows.map Grid.ofRows
private theorem box12112_12_gram408_run0_eq : (box12112_12_gram407_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132)) = box12112_12_gram408_run0 := by decide +kernel

private theorem box12112_12_gram408_run : box12112_12_gram407_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132) = box12112_12_gram408_run0 :=
  box12112_12_gram408_run0_eq

def box12112_12_gram408 : Tree 12 := .close 14 0xb1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132
private theorem box12112_12_gram408_checked : box12112_12_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram408_run (by decide +kernel)

private def box12112_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram407_right.bind (run row12112Orientation.signs 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283))).map Grid.toRows)
private def box12112_12_gram409_run0 : Option (Grid 12) := box12112_12_gram409_run0Rows.map Grid.ofRows
private theorem box12112_12_gram409_run0_eq : (box12112_12_gram407_right.bind (run row12112Orientation.signs 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283)) = box12112_12_gram409_run0 := by decide +kernel

private theorem box12112_12_gram409_run : box12112_12_gram407_right.bind (run row12112Orientation.signs 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283) = box12112_12_gram409_run0 :=
  box12112_12_gram409_run0_eq

def box12112_12_gram409 : Tree 12 := .close 17 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b372b172917271327283
private theorem box12112_12_gram409_checked : box12112_12_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram409_run (by decide +kernel)

def box12112_12_gram407 : Tree 12 := .split 5 0xb563b132b37293626532 2 8 (-148025120143702) box12112_12_gram408 box12112_12_gram409
private theorem box12112_12_gram407_checked : box12112_12_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram407_run box12112_12_gram407_left_eq box12112_12_gram407_right_eq box12112_12_gram408_checked box12112_12_gram409_checked

private def box12112_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram406_right.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132))).map Grid.toRows)
private def box12112_12_gram410_run0 : Option (Grid 12) := box12112_12_gram410_run0Rows.map Grid.ofRows
private theorem box12112_12_gram410_run0_eq : (box12112_12_gram406_right.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132)) = box12112_12_gram410_run0 := by decide +kernel

private theorem box12112_12_gram410_run : box12112_12_gram406_right.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132) = box12112_12_gram410_run0 :=
  box12112_12_gram410_run0_eq

def box12112_12_gram410 : Tree 12 := .close 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372b36291626532b1326132
private theorem box12112_12_gram410_checked : box12112_12_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram410_run (by decide +kernel)

def box12112_12_gram406 : Tree 12 := .split 18 0x9271b263b3727285b263b372b263b37275327285b263b372753272857283753251322130 3 6 (50268882868830) box12112_12_gram407 box12112_12_gram410
private theorem box12112_12_gram406_checked : box12112_12_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram406_run box12112_12_gram406_left_eq box12112_12_gram406_right_eq box12112_12_gram407_checked box12112_12_gram410_checked

def box12112_12_gram404 : Tree 12 := .split 3 0x72857283b173 2 3 (34464347539126) box12112_12_gram405 box12112_12_gram406
private theorem box12112_12_gram404_checked : box12112_12_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram404_run box12112_12_gram404_left_eq box12112_12_gram404_right_eq box12112_12_gram405_checked box12112_12_gram406_checked

private def box12112_12_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram403_right.bind (run row12112Orientation.signs 32 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8b387538642a5b873b263a6b243b2a2b8b3874296928642a5b873b2638163b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283b263b372))).map Grid.toRows)
private def box12112_12_gram411_run0 : Option (Grid 12) := box12112_12_gram411_run0Rows.map Grid.ofRows
private theorem box12112_12_gram411_run0_eq : (box12112_12_gram403_right.bind (run row12112Orientation.signs 32 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8b387538642a5b873b263a6b243b2a2b8b3874296928642a5b873b2638163b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283b263b372)) = box12112_12_gram411_run0 := by decide +kernel

private def box12112_12_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram411_run0.bind (run row12112Orientation.signs 16 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8))).map Grid.toRows)
private def box12112_12_gram411_run32 : Option (Grid 12) := box12112_12_gram411_run32Rows.map Grid.ofRows
private theorem box12112_12_gram411_run32_eq : (box12112_12_gram411_run0.bind (run row12112Orientation.signs 16 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8)) = box12112_12_gram411_run32 := by decide +kernel

private theorem box12112_12_gram411_run : box12112_12_gram403_right.bind (run row12112Orientation.signs 48 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8b387538642a5b873b263a6b243b2a2b8b3874296928642a5b873b2638163b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283b263b372) = box12112_12_gram411_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8b387538642a5b873b263a6b243b2a2b8b3874296928642a5b873b2638163b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283b263b372 box12112_12_gram411_run0_eq (box12112_12_gram411_run32_eq)

def box12112_12_gram411 : Tree 12 := .close 48 0xba63a653a3414310a6b8a3b8b387a186a865a365b87343b2b83265324031a6b8b387538642a5b873b263a6b243b2a2b8b3874296928642a5b873b2638163b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283b263b372
private theorem box12112_12_gram411_checked : box12112_12_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram411_run (by decide +kernel)

def box12112_12_gram403 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132 2 8 (-136392300865727) box12112_12_gram404 box12112_12_gram411
private theorem box12112_12_gram403_checked : box12112_12_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram393_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram403_run box12112_12_gram403_left_eq box12112_12_gram403_right_eq box12112_12_gram404_checked box12112_12_gram411_checked

def box12112_12_gram393 : Tree 12 := .split 1 0x2130 3 6 (38275011048465) box12112_12_gram394 box12112_12_gram403
theorem box12112_12_gram393_checked : box12112_12_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram393_run box12112_12_gram393_left_eq box12112_12_gram393_right_eq box12112_12_gram394_checked box12112_12_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
