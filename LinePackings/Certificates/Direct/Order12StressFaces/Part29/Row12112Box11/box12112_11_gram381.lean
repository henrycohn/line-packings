module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram380_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_11_gram381_run0 : Option (Grid 12) := box12112_11_gram381_run0Rows.map Grid.ofRows
private theorem box12112_11_gram381_run0_eq : (box12112_11_gram380_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_11_gram381_run0 := by decide +kernel

private theorem box12112_11_gram381_run : box12112_11_gram380_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_11_gram381_run0 :=
  box12112_11_gram381_run0_eq

private def box12112_11_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram381_run0 0 0 3 6 (37895192257486) false).map Grid.toRows)
private def box12112_11_gram381_left : Option (Grid 12) := box12112_11_gram381_leftRows.map Grid.ofRows
private theorem box12112_11_gram381_left_eq : splitChild? row12112Orientation.signs box12112_11_gram381_run0 0 0 3 6 (37895192257486) false = box12112_11_gram381_left := by decide +kernel

private def box12112_11_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram381_run0 0 0 3 6 (37895192257486) true).map Grid.toRows)
private def box12112_11_gram381_right : Option (Grid 12) := box12112_11_gram381_rightRows.map Grid.ofRows
private theorem box12112_11_gram381_right_eq : splitChild? row12112Orientation.signs box12112_11_gram381_run0 0 0 3 6 (37895192257486) true = box12112_11_gram381_right := by decide +kernel

private def box12112_11_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram381_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_11_gram382_run0 : Option (Grid 12) := box12112_11_gram382_run0Rows.map Grid.ofRows
private theorem box12112_11_gram382_run0_eq : (box12112_11_gram381_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_11_gram382_run0 := by decide +kernel

private theorem box12112_11_gram382_run : box12112_11_gram381_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_11_gram382_run0 :=
  box12112_11_gram382_run0_eq

private def box12112_11_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram382_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram382_left : Option (Grid 12) := box12112_11_gram382_leftRows.map Grid.ofRows
private theorem box12112_11_gram382_left_eq : splitChild? row12112Orientation.signs box12112_11_gram382_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram382_left := by decide +kernel

private def box12112_11_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram382_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram382_right : Option (Grid 12) := box12112_11_gram382_rightRows.map Grid.ofRows
private theorem box12112_11_gram382_right_eq : splitChild? row12112Orientation.signs box12112_11_gram382_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram382_right := by decide +kernel

private def box12112_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram382_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_11_gram383_run0 : Option (Grid 12) := box12112_11_gram383_run0Rows.map Grid.ofRows
private theorem box12112_11_gram383_run0_eq : (box12112_11_gram382_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_11_gram383_run0 := by decide +kernel

private theorem box12112_11_gram383_run : box12112_11_gram382_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_11_gram383_run0 :=
  box12112_11_gram383_run0_eq

private def box12112_11_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram383_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram383_left : Option (Grid 12) := box12112_11_gram383_leftRows.map Grid.ofRows
private theorem box12112_11_gram383_left_eq : splitChild? row12112Orientation.signs box12112_11_gram383_run0 0 0 2 3 (34052764602475) false = box12112_11_gram383_left := by decide +kernel

private def box12112_11_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram383_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram383_right : Option (Grid 12) := box12112_11_gram383_rightRows.map Grid.ofRows
private theorem box12112_11_gram383_right_eq : splitChild? row12112Orientation.signs box12112_11_gram383_run0 0 0 2 3 (34052764602475) true = box12112_11_gram383_right := by decide +kernel

private def box12112_11_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram383_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431043b2a1524251403154baa2b8a8b5a3b543b2b372b832b432425154baa3b6b873b563b263b372b263b3727283b173728575324210728572837563b26351636532613251322130))).map Grid.toRows)
private def box12112_11_gram384_run0 : Option (Grid 12) := box12112_11_gram384_run0Rows.map Grid.ofRows
private theorem box12112_11_gram384_run0_eq : (box12112_11_gram383_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431043b2a1524251403154baa2b8a8b5a3b543b2b372b832b432425154baa3b6b873b563b263b372b263b3727283b173728575324210728572837563b26351636532613251322130)) = box12112_11_gram384_run0 := by decide +kernel

private def box12112_11_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram384_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a3414231431043b2a1524251))).map Grid.toRows)
private def box12112_11_gram384_run32 : Option (Grid 12) := box12112_11_gram384_run32Rows.map Grid.ofRows
private theorem box12112_11_gram384_run32_eq : (box12112_11_gram384_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a3414231431043b2a1524251)) = box12112_11_gram384_run32 := by decide +kernel

private theorem box12112_11_gram384_run : box12112_11_gram383_left.bind (run row12112Orientation.signs 42 0xb1a4b432b132a132a3414231431043b2a1524251403154baa2b8a8b5a3b543b2b372b832b432425154baa3b6b873b563b263b372b263b3727283b173728575324210728572837563b26351636532613251322130) = box12112_11_gram384_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4b432b132a132a3414231431043b2a1524251403154baa2b8a8b5a3b543b2b372b832b432425154baa3b6b873b563b263b372b263b3727283b173728575324210728572837563b26351636532613251322130 box12112_11_gram384_run0_eq (box12112_11_gram384_run32_eq)

def box12112_11_gram384 : Tree 12 := .close 42 0xb1a4b432b132a132a3414231431043b2a1524251403154baa2b8a8b5a3b543b2b372b832b432425154baa3b6b873b563b263b372b263b3727283b173728575324210728572837563b26351636532613251322130
private theorem box12112_11_gram384_checked : box12112_11_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram384_run (by decide +kernel)

private def box12112_11_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram383_right.bind (run row12112Orientation.signs 32 0x7285b263b3729172b263b372753271327285b263b372b263b37275327285b263b37275327285b263b3727532728575327285a0525032752172857283b2635063b16281326132513260322130))).map Grid.toRows)
private def box12112_11_gram385_run0 : Option (Grid 12) := box12112_11_gram385_run0Rows.map Grid.ofRows
private theorem box12112_11_gram385_run0_eq : (box12112_11_gram383_right.bind (run row12112Orientation.signs 32 0x7285b263b3729172b263b372753271327285b263b372b263b37275327285b263b37275327285b263b3727532728575327285a0525032752172857283b2635063b16281326132513260322130)) = box12112_11_gram385_run0 := by decide +kernel

private def box12112_11_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram385_run0.bind (run row12112Orientation.signs 6 0x7285b263b3729172b263b372))).map Grid.toRows)
private def box12112_11_gram385_run32 : Option (Grid 12) := box12112_11_gram385_run32Rows.map Grid.ofRows
private theorem box12112_11_gram385_run32_eq : (box12112_11_gram385_run0.bind (run row12112Orientation.signs 6 0x7285b263b3729172b263b372)) = box12112_11_gram385_run32 := by decide +kernel

private theorem box12112_11_gram385_run : box12112_11_gram383_right.bind (run row12112Orientation.signs 38 0x7285b263b3729172b263b372753271327285b263b372b263b37275327285b263b37275327285b263b3727532728575327285a0525032752172857283b2635063b16281326132513260322130) = box12112_11_gram385_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x7285b263b3729172b263b372753271327285b263b372b263b37275327285b263b37275327285b263b3727532728575327285a0525032752172857283b2635063b16281326132513260322130 box12112_11_gram385_run0_eq (box12112_11_gram385_run32_eq)

private def box12112_11_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram385_run32 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram385_left : Option (Grid 12) := box12112_11_gram385_leftRows.map Grid.ofRows
private theorem box12112_11_gram385_left_eq : splitChild? row12112Orientation.signs box12112_11_gram385_run32 0 0 3 6 (25887384663013) false = box12112_11_gram385_left := by decide +kernel

private def box12112_11_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram385_run32 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram385_right : Option (Grid 12) := box12112_11_gram385_rightRows.map Grid.ofRows
private theorem box12112_11_gram385_right_eq : splitChild? row12112Orientation.signs box12112_11_gram385_run32 0 0 3 6 (25887384663013) true = box12112_11_gram385_right := by decide +kernel

private def box12112_11_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram385_left.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271))).map Grid.toRows)
private def box12112_11_gram386_run0 : Option (Grid 12) := box12112_11_gram386_run0Rows.map Grid.ofRows
private theorem box12112_11_gram386_run0_eq : (box12112_11_gram385_left.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271)) = box12112_11_gram386_run0 := by decide +kernel

private theorem box12112_11_gram386_run : box12112_11_gram385_left.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271) = box12112_11_gram386_run0 :=
  box12112_11_gram386_run0_eq

def box12112_11_gram386 : Tree 12 := .close 29 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271
private theorem box12112_11_gram386_checked : box12112_11_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram385_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram386_run (by decide +kernel)

private def box12112_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram385_right.bind (run row12112Orientation.signs 25 0x72857563b263b372728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b063b372b2636532))).map Grid.toRows)
private def box12112_11_gram387_run0 : Option (Grid 12) := box12112_11_gram387_run0Rows.map Grid.ofRows
private theorem box12112_11_gram387_run0_eq : (box12112_11_gram385_right.bind (run row12112Orientation.signs 25 0x72857563b263b372728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b063b372b2636532)) = box12112_11_gram387_run0 := by decide +kernel

private theorem box12112_11_gram387_run : box12112_11_gram385_right.bind (run row12112Orientation.signs 25 0x72857563b263b372728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b063b372b2636532) = box12112_11_gram387_run0 :=
  box12112_11_gram387_run0_eq

private def box12112_11_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram387_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram387_left : Option (Grid 12) := box12112_11_gram387_leftRows.map Grid.ofRows
private theorem box12112_11_gram387_left_eq : splitChild? row12112Orientation.signs box12112_11_gram387_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram387_left := by decide +kernel

private def box12112_11_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram387_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram387_right : Option (Grid 12) := box12112_11_gram387_rightRows.map Grid.ofRows
private theorem box12112_11_gram387_right_eq : splitChild? row12112Orientation.signs box12112_11_gram387_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram387_right := by decide +kernel

private def box12112_11_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram387_left.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b5639362b13281329271))).map Grid.toRows)
private def box12112_11_gram388_run0 : Option (Grid 12) := box12112_11_gram388_run0Rows.map Grid.ofRows
private theorem box12112_11_gram388_run0_eq : (box12112_11_gram387_left.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b5639362b13281329271)) = box12112_11_gram388_run0 := by decide +kernel

private theorem box12112_11_gram388_run : box12112_11_gram387_left.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b5639362b13281329271) = box12112_11_gram388_run0 :=
  box12112_11_gram388_run0_eq

def box12112_11_gram388 : Tree 12 := .close 10 0x805151bab1a5a1949183b5639362b13281329271
private theorem box12112_11_gram388_checked : box12112_11_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram388_run (by decide +kernel)

private def box12112_11_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram387_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b263b37291727132a150a0b8a8b57283b873b5635082b3728052b832b032))).map Grid.toRows)
private def box12112_11_gram389_run0 : Option (Grid 12) := box12112_11_gram389_run0Rows.map Grid.ofRows
private theorem box12112_11_gram389_run0_eq : (box12112_11_gram387_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b263b37291727132a150a0b8a8b57283b873b5635082b3728052b832b032)) = box12112_11_gram389_run0 := by decide +kernel

private theorem box12112_11_gram389_run : box12112_11_gram387_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b263b37291727132a150a0b8a8b57283b873b5635082b3728052b832b032) = box12112_11_gram389_run0 :=
  box12112_11_gram389_run0_eq

def box12112_11_gram389 : Tree 12 := .close 19 0x21b7b1a5a194b563b263b37291727132a150a0b8a8b57283b873b5635082b3728052b832b032
private theorem box12112_11_gram389_checked : box12112_11_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram389_run (by decide +kernel)

def box12112_11_gram387 : Tree 12 := .split 25 0x72857563b263b372728576b37563b263b372728576b37563b263b372728576b37563b263b37276b3b263b063b372b2636532 2 8 (-147729214248675) box12112_11_gram388 box12112_11_gram389
private theorem box12112_11_gram387_checked : box12112_11_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram387_run box12112_11_gram387_left_eq box12112_11_gram387_right_eq box12112_11_gram388_checked box12112_11_gram389_checked

def box12112_11_gram385 : Tree 12 := .split 38 0x7285b263b3729172b263b372753271327285b263b372b263b37275327285b263b37275327285b263b3727532728575327285a0525032752172857283b2635063b16281326132513260322130 3 6 (25887384663013) box12112_11_gram386 box12112_11_gram387
private theorem box12112_11_gram385_checked : box12112_11_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram385_run box12112_11_gram385_left_eq box12112_11_gram385_right_eq box12112_11_gram386_checked box12112_11_gram387_checked

def box12112_11_gram383 : Tree 12 := .split 1 0xa285 2 3 (34052764602475) box12112_11_gram384 box12112_11_gram385
private theorem box12112_11_gram383_checked : box12112_11_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram383_run box12112_11_gram383_left_eq box12112_11_gram383_right_eq box12112_11_gram384_checked box12112_11_gram385_checked

private def box12112_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram382_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5b873b263b8326532a2b8b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b372b173b26342989286b376768372838163863272858652))).map Grid.toRows)
private def box12112_11_gram390_run0 : Option (Grid 12) := box12112_11_gram390_run0Rows.map Grid.ofRows
private theorem box12112_11_gram390_run0_eq : (box12112_11_gram382_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5b873b263b8326532a2b8b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b372b173b26342989286b376768372838163863272858652)) = box12112_11_gram390_run0 := by decide +kernel

private def box12112_11_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram390_run0.bind (run row12112Orientation.signs 28 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5))).map Grid.toRows)
private def box12112_11_gram390_run32 : Option (Grid 12) := box12112_11_gram390_run32Rows.map Grid.ofRows
private theorem box12112_11_gram390_run32_eq : (box12112_11_gram390_run0.bind (run row12112Orientation.signs 28 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5)) = box12112_11_gram390_run32 := by decide +kernel

private theorem box12112_11_gram390_run : box12112_11_gram382_right.bind (run row12112Orientation.signs 60 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5b873b263b8326532a2b8b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b372b173b26342989286b376768372838163863272858652) = box12112_11_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5b873b263b8326532a2b8b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b372b173b26342989286b376768372838163863272858652 box12112_11_gram390_run0_eq (box12112_11_gram390_run32_eq)

def box12112_11_gram390 : Tree 12 := .close 60 0xb1a4b45343b2b13254bab387a186a8b5b873b563b832b432425154baa6b8b387a8b542a5b873b263a6b2b832b4325132a2b8b387538642a5b873b263b8326532a2b8b387a8b5b873b563b263b832b3875386b873b263b832b387b873b863b263b372b173b26342989286b376768372838163863272858652
private theorem box12112_11_gram390_checked : box12112_11_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram382_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram390_run (by decide +kernel)

def box12112_11_gram382 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-136074157382388) box12112_11_gram383 box12112_11_gram390
private theorem box12112_11_gram382_checked : box12112_11_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram382_run box12112_11_gram382_left_eq box12112_11_gram382_right_eq box12112_11_gram383_checked box12112_11_gram390_checked

private def box12112_11_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram381_right.bind (run row12112Orientation.signs 24 0xb263b372b173b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_11_gram391_run0 : Option (Grid 12) := box12112_11_gram391_run0Rows.map Grid.ofRows
private theorem box12112_11_gram391_run0_eq : (box12112_11_gram381_right.bind (run row12112Orientation.signs 24 0xb263b372b173b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132)) = box12112_11_gram391_run0 := by decide +kernel

private theorem box12112_11_gram391_run : box12112_11_gram381_right.bind (run row12112Orientation.signs 24 0xb263b372b173b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132) = box12112_11_gram391_run0 :=
  box12112_11_gram391_run0_eq

private def box12112_11_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram391_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram391_left : Option (Grid 12) := box12112_11_gram391_leftRows.map Grid.ofRows
private theorem box12112_11_gram391_left_eq : splitChild? row12112Orientation.signs box12112_11_gram391_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram391_left := by decide +kernel

private def box12112_11_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram391_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram391_right : Option (Grid 12) := box12112_11_gram391_rightRows.map Grid.ofRows
private theorem box12112_11_gram391_right_eq : splitChild? row12112Orientation.signs box12112_11_gram391_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram391_right := by decide +kernel

private def box12112_11_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram391_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857283b263b372))).map Grid.toRows)
private def box12112_11_gram392_run0 : Option (Grid 12) := box12112_11_gram392_run0Rows.map Grid.ofRows
private theorem box12112_11_gram392_run0_eq : (box12112_11_gram391_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857283b263b372)) = box12112_11_gram392_run0 := by decide +kernel

private theorem box12112_11_gram392_run : box12112_11_gram391_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857283b263b372) = box12112_11_gram392_run0 :=
  box12112_11_gram392_run0_eq

private def box12112_11_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram392_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram392_left : Option (Grid 12) := box12112_11_gram392_leftRows.map Grid.ofRows
private theorem box12112_11_gram392_left_eq : splitChild? row12112Orientation.signs box12112_11_gram392_run0 0 0 2 3 (34052764602475) false = box12112_11_gram392_left := by decide +kernel

private def box12112_11_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram392_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram392_right : Option (Grid 12) := box12112_11_gram392_rightRows.map Grid.ofRows
private theorem box12112_11_gram392_right_eq : splitChild? row12112Orientation.signs box12112_11_gram392_run0 0 0 2 3 (34052764602475) true = box12112_11_gram392_right := by decide +kernel

private def box12112_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram392_left.bind (run row12112Orientation.signs 32 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873b26343b2b372b832b532b432425154baa2b8a8b5b873b563b263b372b832b532b432425154baa3b6b563b263b37242107283b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_11_gram393_run0 : Option (Grid 12) := box12112_11_gram393_run0Rows.map Grid.ofRows
private theorem box12112_11_gram393_run0_eq : (box12112_11_gram392_left.bind (run row12112Orientation.signs 32 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873b26343b2b372b832b532b432425154baa2b8a8b5b873b563b263b372b832b532b432425154baa3b6b563b263b37242107283b2635163b3726532613251322130)) = box12112_11_gram393_run0 := by decide +kernel

private def box12112_11_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram393_run0.bind (run row12112Orientation.signs 19 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873))).map Grid.toRows)
private def box12112_11_gram393_run32 : Option (Grid 12) := box12112_11_gram393_run32Rows.map Grid.ofRows
private theorem box12112_11_gram393_run32_eq : (box12112_11_gram393_run0.bind (run row12112Orientation.signs 19 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873)) = box12112_11_gram393_run32 := by decide +kernel

private theorem box12112_11_gram393_run : box12112_11_gram392_left.bind (run row12112Orientation.signs 51 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873b26343b2b372b832b532b432425154baa2b8a8b5b873b563b263b372b832b532b432425154baa3b6b563b263b37242107283b2635163b3726532613251322130) = box12112_11_gram393_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873b26343b2b372b832b532b432425154baa2b8a8b5b873b563b263b372b832b532b432425154baa3b6b563b263b37242107283b2635163b3726532613251322130 box12112_11_gram393_run0_eq (box12112_11_gram393_run32_eq)

def box12112_11_gram393 : Tree 12 := .close 51 0xb2a3a253b372a3414310a3b5b26343b2b372a152b532b4324251403154baa2b8a8b542a5b873b26343b2b372b832b532b432425154baa2b8a8b5b873b563b263b372b832b532b432425154baa3b6b563b263b37242107283b2635163b3726532613251322130
private theorem box12112_11_gram393_checked : box12112_11_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram392_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram393_run (by decide +kernel)

private def box12112_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram392_right.bind (run row12112Orientation.signs 27 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285a0528052753250327283b263b0635063513260322130))).map Grid.toRows)
private def box12112_11_gram394_run0 : Option (Grid 12) := box12112_11_gram394_run0Rows.map Grid.ofRows
private theorem box12112_11_gram394_run0_eq : (box12112_11_gram392_right.bind (run row12112Orientation.signs 27 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285a0528052753250327283b263b0635063513260322130)) = box12112_11_gram394_run0 := by decide +kernel

private theorem box12112_11_gram394_run : box12112_11_gram392_right.bind (run row12112Orientation.signs 27 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285a0528052753250327283b263b0635063513260322130) = box12112_11_gram394_run0 :=
  box12112_11_gram394_run0_eq

private def box12112_11_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram394_run0 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram394_left : Option (Grid 12) := box12112_11_gram394_leftRows.map Grid.ofRows
private theorem box12112_11_gram394_left_eq : splitChild? row12112Orientation.signs box12112_11_gram394_run0 0 0 3 6 (49902999851959) false = box12112_11_gram394_left := by decide +kernel

private def box12112_11_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram394_run0 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram394_right : Option (Grid 12) := box12112_11_gram394_rightRows.map Grid.ofRows
private theorem box12112_11_gram394_right_eq : splitChild? row12112Orientation.signs box12112_11_gram394_run0 0 0 3 6 (49902999851959) true = box12112_11_gram394_right := by decide +kernel

private def box12112_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram394_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b263b3727683b2636532))).map Grid.toRows)
private def box12112_11_gram395_run0 : Option (Grid 12) := box12112_11_gram395_run0Rows.map Grid.ofRows
private theorem box12112_11_gram395_run0_eq : (box12112_11_gram394_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b263b3727683b2636532)) = box12112_11_gram395_run0 := by decide +kernel

private theorem box12112_11_gram395_run : box12112_11_gram394_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b263b3727683b2636532) = box12112_11_gram395_run0 :=
  box12112_11_gram395_run0_eq

private def box12112_11_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram395_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram395_left : Option (Grid 12) := box12112_11_gram395_leftRows.map Grid.ofRows
private theorem box12112_11_gram395_left_eq : splitChild? row12112Orientation.signs box12112_11_gram395_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram395_left := by decide +kernel

private def box12112_11_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram395_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram395_right : Option (Grid 12) := box12112_11_gram395_rightRows.map Grid.ofRows
private theorem box12112_11_gram395_right_eq : splitChild? row12112Orientation.signs box12112_11_gram395_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram395_right := by decide +kernel

private def box12112_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram395_left.bind (run row12112Orientation.signs 13 0xb1a5a1949172a152a2b1b1a5a19472839183b5639362b1328132))).map Grid.toRows)
private def box12112_11_gram396_run0 : Option (Grid 12) := box12112_11_gram396_run0Rows.map Grid.ofRows
private theorem box12112_11_gram396_run0_eq : (box12112_11_gram395_left.bind (run row12112Orientation.signs 13 0xb1a5a1949172a152a2b1b1a5a19472839183b5639362b1328132)) = box12112_11_gram396_run0 := by decide +kernel

private theorem box12112_11_gram396_run : box12112_11_gram395_left.bind (run row12112Orientation.signs 13 0xb1a5a1949172a152a2b1b1a5a19472839183b5639362b1328132) = box12112_11_gram396_run0 :=
  box12112_11_gram396_run0_eq

def box12112_11_gram396 : Tree 12 := .close 13 0xb1a5a1949172a152a2b1b1a5a19472839183b5639362b1328132
private theorem box12112_11_gram396_checked : box12112_11_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram396_run (by decide +kernel)

private def box12112_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram395_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b372b1729172a1527132a2b1a150a0b8a8b5a285a1947283b873b56350829172b832b1327132b032))).map Grid.toRows)
private def box12112_11_gram397_run0 : Option (Grid 12) := box12112_11_gram397_run0Rows.map Grid.ofRows
private theorem box12112_11_gram397_run0_eq : (box12112_11_gram395_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b372b1729172a1527132a2b1a150a0b8a8b5a285a1947283b873b56350829172b832b1327132b032)) = box12112_11_gram397_run0 := by decide +kernel

private theorem box12112_11_gram397_run : box12112_11_gram395_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b372b1729172a1527132a2b1a150a0b8a8b5a285a1947283b873b56350829172b832b1327132b032) = box12112_11_gram397_run0 :=
  box12112_11_gram397_run0_eq

def box12112_11_gram397 : Tree 12 := .close 23 0xb1a5a194b563b372b1729172a1527132a2b1a150a0b8a8b5a285a1947283b873b56350829172b832b1327132b032
private theorem box12112_11_gram397_checked : box12112_11_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram397_run (by decide +kernel)

def box12112_11_gram395 : Tree 12 := .split 9 0xb263b37272857563b263b3727683b2636532 2 8 (-147729214248675) box12112_11_gram396 box12112_11_gram397
private theorem box12112_11_gram395_checked : box12112_11_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram395_run box12112_11_gram395_left_eq box12112_11_gram395_right_eq box12112_11_gram396_checked box12112_11_gram397_checked

private def box12112_11_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram394_right.bind (run row12112Orientation.signs 26 0x325151bab1a5b563b372b362a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b372b3629162b0626532b1326132b0326032))).map Grid.toRows)
private def box12112_11_gram398_run0 : Option (Grid 12) := box12112_11_gram398_run0Rows.map Grid.ofRows
private theorem box12112_11_gram398_run0_eq : (box12112_11_gram394_right.bind (run row12112Orientation.signs 26 0x325151bab1a5b563b372b362a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b372b3629162b0626532b1326132b0326032)) = box12112_11_gram398_run0 := by decide +kernel

private theorem box12112_11_gram398_run : box12112_11_gram394_right.bind (run row12112Orientation.signs 26 0x325151bab1a5b563b372b362a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b372b3629162b0626532b1326132b0326032) = box12112_11_gram398_run0 :=
  box12112_11_gram398_run0_eq

def box12112_11_gram398 : Tree 12 := .close 26 0x325151bab1a5b563b372b362a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b372b3629162b0626532b1326132b0326032
private theorem box12112_11_gram398_checked : box12112_11_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram398_run (by decide +kernel)

def box12112_11_gram394 : Tree 12 := .split 27 0xb263b37292717285b263b37275327285b263b37275327285b263b37275327285a0528052753250327283b263b0635063513260322130 3 6 (49902999851959) box12112_11_gram395 box12112_11_gram398
private theorem box12112_11_gram394_checked : box12112_11_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram394_run box12112_11_gram394_left_eq box12112_11_gram394_right_eq box12112_11_gram395_checked box12112_11_gram398_checked

def box12112_11_gram392 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857283b263b372 2 3 (34052764602475) box12112_11_gram393 box12112_11_gram394
private theorem box12112_11_gram392_checked : box12112_11_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram391_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram392_run box12112_11_gram392_left_eq box12112_11_gram392_right_eq box12112_11_gram393_checked box12112_11_gram394_checked

private def box12112_11_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram391_right.bind (run row12112Orientation.signs 32 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865b26343b2b8326532a6b8a2b8b387429653869286a8b542a5b873b563b2638163a6b2b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283))).map Grid.toRows)
private def box12112_11_gram399_run0 : Option (Grid 12) := box12112_11_gram399_run0Rows.map Grid.ofRows
private theorem box12112_11_gram399_run0_eq : (box12112_11_gram391_right.bind (run row12112Orientation.signs 32 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865b26343b2b8326532a6b8a2b8b387429653869286a8b542a5b873b563b2638163a6b2b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283)) = box12112_11_gram399_run0 := by decide +kernel

private def box12112_11_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram399_run0.bind (run row12112Orientation.signs 19 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865))).map Grid.toRows)
private def box12112_11_gram399_run32 : Option (Grid 12) := box12112_11_gram399_run32Rows.map Grid.ofRows
private theorem box12112_11_gram399_run32_eq : (box12112_11_gram399_run0.bind (run row12112Orientation.signs 19 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865)) = box12112_11_gram399_run32 := by decide +kernel

private theorem box12112_11_gram399_run : box12112_11_gram391_right.bind (run row12112Orientation.signs 51 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865b26343b2b8326532a6b8a2b8b387429653869286a8b542a5b873b563b2638163a6b2b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283) = box12112_11_gram399_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865b26343b2b8326532a6b8a2b8b387429653869286a8b542a5b873b563b2638163a6b2b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283 box12112_11_gram399_run0_eq (box12112_11_gram399_run32_eq)

def box12112_11_gram399 : Tree 12 := .close 51 0x21baa18621a5a865b1a4a6b3a2b3b263a253a352b432b1325132a341b3875386a18642a5a865b26343b2b8326532a6b8a2b8b387429653869286a8b542a5b873b563b2638163a6b2b8328632a2b8b387a3b6a8b586b3b873b563b263b372b832b263b3727283
private theorem box12112_11_gram399_checked : box12112_11_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram391_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram399_run (by decide +kernel)

def box12112_11_gram391 : Tree 12 := .split 24 0xb263b372b173b263b372b263b372b263b372b263b372b263b372b263b3727285756372637683b2635163516265326132 2 8 (-136074157382388) box12112_11_gram392 box12112_11_gram399
private theorem box12112_11_gram391_checked : box12112_11_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram391_run box12112_11_gram391_left_eq box12112_11_gram391_right_eq box12112_11_gram392_checked box12112_11_gram399_checked

def box12112_11_gram381 : Tree 12 := .split 1 0x2130 3 6 (37895192257486) box12112_11_gram382 box12112_11_gram391
theorem box12112_11_gram381_checked : box12112_11_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram381_run box12112_11_gram381_left_eq box12112_11_gram381_right_eq box12112_11_gram382_checked box12112_11_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
