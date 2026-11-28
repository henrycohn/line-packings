module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_2_gram309_run : box12112_2_gram301_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram301_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram301_right

private def box12112_2_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram301_right 0 0 2 3 (46007444856263) false).map Grid.toRows)
private def box12112_2_gram309_left : Option (Grid 12) := box12112_2_gram309_leftRows.map Grid.ofRows
private theorem box12112_2_gram309_left_eq : splitChild? row12112Orientation.signs box12112_2_gram301_right 0 0 2 3 (46007444856263) false = box12112_2_gram309_left := by decide +kernel

private def box12112_2_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram301_right 0 0 2 3 (46007444856263) true).map Grid.toRows)
private def box12112_2_gram309_right : Option (Grid 12) := box12112_2_gram309_rightRows.map Grid.ofRows
private theorem box12112_2_gram309_right_eq : splitChild? row12112Orientation.signs box12112_2_gram301_right 0 0 2 3 (46007444856263) true = box12112_2_gram309_right := by decide +kernel

private def box12112_2_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram309_left.bind (run row12112Orientation.signs 13 0xb263b387b873b387b873b173b362b387b873b263b362b2632130))).map Grid.toRows)
private def box12112_2_gram310_run0 : Option (Grid 12) := box12112_2_gram310_run0Rows.map Grid.ofRows
private theorem box12112_2_gram310_run0_eq : (box12112_2_gram309_left.bind (run row12112Orientation.signs 13 0xb263b387b873b387b873b173b362b387b873b263b362b2632130)) = box12112_2_gram310_run0 := by decide +kernel

private theorem box12112_2_gram310_run : box12112_2_gram309_left.bind (run row12112Orientation.signs 13 0xb263b387b873b387b873b173b362b387b873b263b362b2632130) = box12112_2_gram310_run0 :=
  box12112_2_gram310_run0_eq

private def box12112_2_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram310_run0 0 0 3 6 (83039566869948) false).map Grid.toRows)
private def box12112_2_gram310_left : Option (Grid 12) := box12112_2_gram310_leftRows.map Grid.ofRows
private theorem box12112_2_gram310_left_eq : splitChild? row12112Orientation.signs box12112_2_gram310_run0 0 0 3 6 (83039566869948) false = box12112_2_gram310_left := by decide +kernel

private def box12112_2_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram310_run0 0 0 3 6 (83039566869948) true).map Grid.toRows)
private def box12112_2_gram310_right : Option (Grid 12) := box12112_2_gram310_rightRows.map Grid.ofRows
private theorem box12112_2_gram310_right_eq : splitChild? row12112Orientation.signs box12112_2_gram310_run0 0 0 3 6 (83039566869948) true = box12112_2_gram310_right := by decide +kernel

private def box12112_2_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram310_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372b362b132728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_2_gram311_run0 : Option (Grid 12) := box12112_2_gram311_run0Rows.map Grid.ofRows
private theorem box12112_2_gram311_run0_eq : (box12112_2_gram310_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372b362b132728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b2637263b3626532)) = box12112_2_gram311_run0 := by decide +kernel

private def box12112_2_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram311_run0.bind (run row12112Orientation.signs 21 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372))).map Grid.toRows)
private def box12112_2_gram311_run32 : Option (Grid 12) := box12112_2_gram311_run32Rows.map Grid.ofRows
private theorem box12112_2_gram311_run32_eq : (box12112_2_gram311_run0.bind (run row12112Orientation.signs 21 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372)) = box12112_2_gram311_run32 := by decide +kernel

private theorem box12112_2_gram311_run : box12112_2_gram310_left.bind (run row12112Orientation.signs 53 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372b362b132728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b2637263b3626532) = box12112_2_gram311_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372b362b132728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b2637263b3626532 box12112_2_gram311_run0_eq (box12112_2_gram311_run32_eq)

def box12112_2_gram311 : Tree 12 := .close 53 0x21a5a1949172a15271325132213053b8a2b832b8a8b5a285728582b372b3b873b563b263726351b2b372b362b132728576b382b3b873b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b2637263b3626532
private theorem box12112_2_gram311_checked : box12112_2_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram310_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram311_run (by decide +kernel)

private def box12112_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram310_right.bind (run row12112Orientation.signs 10 0x32b6b273b372b36272857563b2637263b3626532))).map Grid.toRows)
private def box12112_2_gram312_run0 : Option (Grid 12) := box12112_2_gram312_run0Rows.map Grid.ofRows
private theorem box12112_2_gram312_run0_eq : (box12112_2_gram310_right.bind (run row12112Orientation.signs 10 0x32b6b273b372b36272857563b2637263b3626532)) = box12112_2_gram312_run0 := by decide +kernel

private theorem box12112_2_gram312_run : box12112_2_gram310_right.bind (run row12112Orientation.signs 10 0x32b6b273b372b36272857563b2637263b3626532) = box12112_2_gram312_run0 :=
  box12112_2_gram312_run0_eq

def box12112_2_gram312 : Tree 12 := .close 10 0x32b6b273b372b36272857563b2637263b3626532
private theorem box12112_2_gram312_checked : box12112_2_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram310_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram312_run (by decide +kernel)

def box12112_2_gram310 : Tree 12 := .split 13 0xb263b387b873b387b873b173b362b387b873b263b362b2632130 3 6 (83039566869948) box12112_2_gram311 box12112_2_gram312
private theorem box12112_2_gram310_checked : box12112_2_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram309_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram310_run box12112_2_gram310_left_eq box12112_2_gram310_right_eq box12112_2_gram311_checked box12112_2_gram312_checked

private def box12112_2_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram309_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130))).map Grid.toRows)
private def box12112_2_gram313_run0 : Option (Grid 12) := box12112_2_gram313_run0Rows.map Grid.ofRows
private theorem box12112_2_gram313_run0_eq : (box12112_2_gram309_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130)) = box12112_2_gram313_run0 := by decide +kernel

private theorem box12112_2_gram313_run : box12112_2_gram309_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130) = box12112_2_gram313_run0 :=
  box12112_2_gram313_run0_eq

private def box12112_2_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram313_run0 0 0 3 6 (83039566869948) false).map Grid.toRows)
private def box12112_2_gram313_left : Option (Grid 12) := box12112_2_gram313_leftRows.map Grid.ofRows
private theorem box12112_2_gram313_left_eq : splitChild? row12112Orientation.signs box12112_2_gram313_run0 0 0 3 6 (83039566869948) false = box12112_2_gram313_left := by decide +kernel

private def box12112_2_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram313_run0 0 0 3 6 (83039566869948) true).map Grid.toRows)
private def box12112_2_gram313_right : Option (Grid 12) := box12112_2_gram313_rightRows.map Grid.ofRows
private theorem box12112_2_gram313_right_eq : splitChild? row12112Orientation.signs box12112_2_gram313_run0 0 0 3 6 (83039566869948) true = box12112_2_gram313_right := by decide +kernel

private def box12112_2_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram313_left.bind (run row12112Orientation.signs 5 0x75637263768365326132))).map Grid.toRows)
private def box12112_2_gram314_run0 : Option (Grid 12) := box12112_2_gram314_run0Rows.map Grid.ofRows
private theorem box12112_2_gram314_run0_eq : (box12112_2_gram313_left.bind (run row12112Orientation.signs 5 0x75637263768365326132)) = box12112_2_gram314_run0 := by decide +kernel

private theorem box12112_2_gram314_run : box12112_2_gram313_left.bind (run row12112Orientation.signs 5 0x75637263768365326132) = box12112_2_gram314_run0 :=
  box12112_2_gram314_run0_eq

private def box12112_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram314_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram314_left : Option (Grid 12) := box12112_2_gram314_leftRows.map Grid.ofRows
private theorem box12112_2_gram314_left_eq : splitChild? row12112Orientation.signs box12112_2_gram314_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram314_left := by decide +kernel

private def box12112_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram314_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram314_right : Option (Grid 12) := box12112_2_gram314_rightRows.map Grid.ofRows
private theorem box12112_2_gram314_right_eq : splitChild? row12112Orientation.signs box12112_2_gram314_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram314_right := by decide +kernel

private def box12112_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram314_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b1207285b263b063b37275217285b2637283))).map Grid.toRows)
private def box12112_2_gram315_run0 : Option (Grid 12) := box12112_2_gram315_run0Rows.map Grid.ofRows
private theorem box12112_2_gram315_run0_eq : (box12112_2_gram314_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b1207285b263b063b37275217285b2637283)) = box12112_2_gram315_run0 := by decide +kernel

private theorem box12112_2_gram315_run : box12112_2_gram314_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b1207285b263b063b37275217285b2637283) = box12112_2_gram315_run0 :=
  box12112_2_gram315_run0_eq

private def box12112_2_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram315_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram315_left : Option (Grid 12) := box12112_2_gram315_leftRows.map Grid.ofRows
private theorem box12112_2_gram315_left_eq : splitChild? row12112Orientation.signs box12112_2_gram315_run0 0 0 2 3 (61670800169574) false = box12112_2_gram315_left := by decide +kernel

private def box12112_2_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram315_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram315_right : Option (Grid 12) := box12112_2_gram315_rightRows.map Grid.ofRows
private theorem box12112_2_gram315_right_eq : splitChild? row12112Orientation.signs box12112_2_gram315_run0 0 0 2 3 (61670800169574) true = box12112_2_gram315_right := by decide +kernel

private def box12112_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram315_left.bind (run row12112Orientation.signs 27 0x71b2b1a2a1527132a2b172b1b271a251b1a57285a1947183b563b263b372b172b3629162815275326532b13281326132513292712130))).map Grid.toRows)
private def box12112_2_gram316_run0 : Option (Grid 12) := box12112_2_gram316_run0Rows.map Grid.ofRows
private theorem box12112_2_gram316_run0_eq : (box12112_2_gram315_left.bind (run row12112Orientation.signs 27 0x71b2b1a2a1527132a2b172b1b271a251b1a57285a1947183b563b263b372b172b3629162815275326532b13281326132513292712130)) = box12112_2_gram316_run0 := by decide +kernel

private theorem box12112_2_gram316_run : box12112_2_gram315_left.bind (run row12112Orientation.signs 27 0x71b2b1a2a1527132a2b172b1b271a251b1a57285a1947183b563b263b372b172b3629162815275326532b13281326132513292712130) = box12112_2_gram316_run0 :=
  box12112_2_gram316_run0_eq

def box12112_2_gram316 : Tree 12 := .close 27 0x71b2b1a2a1527132a2b172b1b271a251b1a57285a1947183b563b263b372b172b3629162815275326532b13281326132513292712130
private theorem box12112_2_gram316_checked : box12112_2_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram316_run (by decide +kernel)

private def box12112_2_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram315_right.bind (run row12112Orientation.signs 23 0xb583b873b563b372b362b271b1a57285a19472837183b563b263b372916281526532813261325132927175212130))).map Grid.toRows)
private def box12112_2_gram317_run0 : Option (Grid 12) := box12112_2_gram317_run0Rows.map Grid.ofRows
private theorem box12112_2_gram317_run0_eq : (box12112_2_gram315_right.bind (run row12112Orientation.signs 23 0xb583b873b563b372b362b271b1a57285a19472837183b563b263b372916281526532813261325132927175212130)) = box12112_2_gram317_run0 := by decide +kernel

private theorem box12112_2_gram317_run : box12112_2_gram315_right.bind (run row12112Orientation.signs 23 0xb583b873b563b372b362b271b1a57285a19472837183b563b263b372916281526532813261325132927175212130) = box12112_2_gram317_run0 :=
  box12112_2_gram317_run0_eq

def box12112_2_gram317 : Tree 12 := .close 23 0xb583b873b563b372b362b271b1a57285a19472837183b563b263b372916281526532813261325132927175212130
private theorem box12112_2_gram317_checked : box12112_2_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram317_run (by decide +kernel)

def box12112_2_gram315 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b1207285b263b063b37275217285b2637283 2 3 (61670800169574) box12112_2_gram316 box12112_2_gram317
private theorem box12112_2_gram315_checked : box12112_2_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram315_run box12112_2_gram315_left_eq box12112_2_gram315_right_eq box12112_2_gram316_checked box12112_2_gram317_checked

private def box12112_2_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram314_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285))).map Grid.toRows)
private def box12112_2_gram318_run0 : Option (Grid 12) := box12112_2_gram318_run0Rows.map Grid.ofRows
private theorem box12112_2_gram318_run0_eq : (box12112_2_gram314_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285)) = box12112_2_gram318_run0 := by decide +kernel

private theorem box12112_2_gram318_run : box12112_2_gram314_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285) = box12112_2_gram318_run0 :=
  box12112_2_gram318_run0_eq

private def box12112_2_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram318_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram318_left : Option (Grid 12) := box12112_2_gram318_leftRows.map Grid.ofRows
private theorem box12112_2_gram318_left_eq : splitChild? row12112Orientation.signs box12112_2_gram318_run0 0 0 2 3 (61670800169574) false = box12112_2_gram318_left := by decide +kernel

private def box12112_2_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram318_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram318_right : Option (Grid 12) := box12112_2_gram318_rightRows.map Grid.ofRows
private theorem box12112_2_gram318_right_eq : splitChild? row12112Orientation.signs box12112_2_gram318_run0 0 0 2 3 (61670800169574) true = box12112_2_gram318_right := by decide +kernel

private def box12112_2_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram318_left.bind (run row12112Orientation.signs 18 0xb362b27121b7b1a5a1947283b563b2637263b37291626532b13271326132513292712130))).map Grid.toRows)
private def box12112_2_gram319_run0 : Option (Grid 12) := box12112_2_gram319_run0Rows.map Grid.ofRows
private theorem box12112_2_gram319_run0_eq : (box12112_2_gram318_left.bind (run row12112Orientation.signs 18 0xb362b27121b7b1a5a1947283b563b2637263b37291626532b13271326132513292712130)) = box12112_2_gram319_run0 := by decide +kernel

private theorem box12112_2_gram319_run : box12112_2_gram318_left.bind (run row12112Orientation.signs 18 0xb362b27121b7b1a5a1947283b563b2637263b37291626532b13271326132513292712130) = box12112_2_gram319_run0 :=
  box12112_2_gram319_run0_eq

def box12112_2_gram319 : Tree 12 := .close 18 0xb362b27121b7b1a5a1947283b563b2637263b37291626532b13271326132513292712130
private theorem box12112_2_gram319_checked : box12112_2_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram319_run (by decide +kernel)

private def box12112_2_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram318_right.bind (run row12112Orientation.signs 31 0xb372b36272b1b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130))).map Grid.toRows)
private def box12112_2_gram320_run0 : Option (Grid 12) := box12112_2_gram320_run0Rows.map Grid.ofRows
private theorem box12112_2_gram320_run0_eq : (box12112_2_gram318_right.bind (run row12112Orientation.signs 31 0xb372b36272b1b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130)) = box12112_2_gram320_run0 := by decide +kernel

private theorem box12112_2_gram320_run : box12112_2_gram318_right.bind (run row12112Orientation.signs 31 0xb372b36272b1b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130) = box12112_2_gram320_run0 :=
  box12112_2_gram320_run0_eq

def box12112_2_gram320 : Tree 12 := .close 31 0xb372b36272b1b2a1a251725151bab1a5b563b263b372b172a152a2b1b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130
private theorem box12112_2_gram320_checked : box12112_2_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram320_run (by decide +kernel)

def box12112_2_gram318 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285 2 3 (61670800169574) box12112_2_gram319 box12112_2_gram320
private theorem box12112_2_gram318_checked : box12112_2_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram314_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram318_run box12112_2_gram318_left_eq box12112_2_gram318_right_eq box12112_2_gram319_checked box12112_2_gram320_checked

def box12112_2_gram314 : Tree 12 := .split 5 0x75637263768365326132 2 8 (-133219048460435) box12112_2_gram315 box12112_2_gram318
private theorem box12112_2_gram314_checked : box12112_2_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram314_run box12112_2_gram314_left_eq box12112_2_gram314_right_eq box12112_2_gram315_checked box12112_2_gram318_checked

private def box12112_2_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram313_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b362b263b372b263b387b873b120b3877285b87375637263b063b3627683b263916265326132))).map Grid.toRows)
private def box12112_2_gram321_run0 : Option (Grid 12) := box12112_2_gram321_run0Rows.map Grid.ofRows
private theorem box12112_2_gram321_run0_eq : (box12112_2_gram313_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b362b263b372b263b387b873b120b3877285b87375637263b063b3627683b263916265326132)) = box12112_2_gram321_run0 := by decide +kernel

private theorem box12112_2_gram321_run : box12112_2_gram313_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b362b263b372b263b387b873b120b3877285b87375637263b063b3627683b263916265326132) = box12112_2_gram321_run0 :=
  box12112_2_gram321_run0_eq

private def box12112_2_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram321_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram321_left : Option (Grid 12) := box12112_2_gram321_leftRows.map Grid.ofRows
private theorem box12112_2_gram321_left_eq : splitChild? row12112Orientation.signs box12112_2_gram321_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram321_left := by decide +kernel

private def box12112_2_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram321_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram321_right : Option (Grid 12) := box12112_2_gram321_rightRows.map Grid.ofRows
private theorem box12112_2_gram321_right_eq : splitChild? row12112Orientation.signs box12112_2_gram321_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram321_right := by decide +kernel

private def box12112_2_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram321_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b36272857283b263b372b362))).map Grid.toRows)
private def box12112_2_gram322_run0 : Option (Grid 12) := box12112_2_gram322_run0Rows.map Grid.ofRows
private theorem box12112_2_gram322_run0_eq : (box12112_2_gram321_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b36272857283b263b372b362)) = box12112_2_gram322_run0 := by decide +kernel

private def box12112_2_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram322_run0.bind (run row12112Orientation.signs 32 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b3627285))).map Grid.toRows)
private def box12112_2_gram322_run32 : Option (Grid 12) := box12112_2_gram322_run32Rows.map Grid.ofRows
private theorem box12112_2_gram322_run32_eq : (box12112_2_gram322_run0.bind (run row12112Orientation.signs 32 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b3627285)) = box12112_2_gram322_run32 := by decide +kernel

private def box12112_2_gram322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram322_run32.bind (run row12112Orientation.signs 11 0x51bab1a4a1949172a152b4327132a2b14391a9414297))).map Grid.toRows)
private def box12112_2_gram322_run64 : Option (Grid 12) := box12112_2_gram322_run64Rows.map Grid.ofRows
private theorem box12112_2_gram322_run64_eq : (box12112_2_gram322_run32.bind (run row12112Orientation.signs 11 0x51bab1a4a1949172a152b4327132a2b14391a9414297)) = box12112_2_gram322_run64 := by decide +kernel

private theorem box12112_2_gram322_run : box12112_2_gram321_left.bind (run row12112Orientation.signs 75 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b36272857283b263b372b362) = box12112_2_gram322_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b36272857283b263b372b362 box12112_2_gram322_run0_eq (run_from_eq row12112Orientation.signs 32 11 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b3627285 box12112_2_gram322_run32_eq (box12112_2_gram322_run64_eq))

def box12112_2_gram322 : Tree 12 := .close 75 0x51bab1a4a1949172a152b4327132a2b14391a941429793b642a5b1a5a19472b3b982b372b1729172b962b3629362a1529271a2b8a8b5728572b3b8737563b2637263b372b362728576b37563b2637263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b36272857283b263b372b362
private theorem box12112_2_gram322_checked : box12112_2_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram322_run (by decide +kernel)

private def box12112_2_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram321_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b1729172a1527132a941a2b8a8b5728572b3b873b263b372a15275b8a2b8a8b57285b873b5637563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285))).map Grid.toRows)
private def box12112_2_gram323_run0 : Option (Grid 12) := box12112_2_gram323_run0Rows.map Grid.ofRows
private theorem box12112_2_gram323_run0_eq : (box12112_2_gram321_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b1729172a1527132a941a2b8a8b5728572b3b873b263b372a15275b8a2b8a8b57285b873b5637563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285)) = box12112_2_gram323_run0 := by decide +kernel

private def box12112_2_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram323_run0.bind (run row12112Orientation.signs 7 0x51bab1a5a194b1729172a1527132))).map Grid.toRows)
private def box12112_2_gram323_run32 : Option (Grid 12) := box12112_2_gram323_run32Rows.map Grid.ofRows
private theorem box12112_2_gram323_run32_eq : (box12112_2_gram323_run0.bind (run row12112Orientation.signs 7 0x51bab1a5a194b1729172a1527132)) = box12112_2_gram323_run32 := by decide +kernel

private theorem box12112_2_gram323_run : box12112_2_gram321_right.bind (run row12112Orientation.signs 39 0x51bab1a5a194b1729172a1527132a941a2b8a8b5728572b3b873b263b372a15275b8a2b8a8b57285b873b5637563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285) = box12112_2_gram323_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51bab1a5a194b1729172a1527132a941a2b8a8b5728572b3b873b263b372a15275b8a2b8a8b57285b873b5637563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285 box12112_2_gram323_run0_eq (box12112_2_gram323_run32_eq)

def box12112_2_gram323 : Tree 12 := .close 39 0x51bab1a5a194b1729172a1527132a941a2b8a8b5728572b3b873b263b372a15275b8a2b8a8b57285b873b5637563b2637263b372b362728576b3b263b372b36275b8b873b563b263b372b3627285
private theorem box12112_2_gram323_checked : box12112_2_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram323_run (by decide +kernel)

def box12112_2_gram321 : Tree 12 := .split 25 0xb263b372b263b372b263b372b362b263b372b263b387b873b120b3877285b87375637263b063b3627683b263916265326132 2 8 (-133219048460435) box12112_2_gram322 box12112_2_gram323
private theorem box12112_2_gram321_checked : box12112_2_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram313_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram321_run box12112_2_gram321_left_eq box12112_2_gram321_right_eq box12112_2_gram322_checked box12112_2_gram323_checked

def box12112_2_gram313 : Tree 12 := .split 9 0x513292715120728350636532603272302130 3 6 (83039566869948) box12112_2_gram314 box12112_2_gram321
private theorem box12112_2_gram313_checked : box12112_2_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram313_run box12112_2_gram313_left_eq box12112_2_gram313_right_eq box12112_2_gram314_checked box12112_2_gram321_checked

def box12112_2_gram309 : Tree 12 := .split 0 0x0 2 3 (46007444856263) box12112_2_gram310 box12112_2_gram313
theorem box12112_2_gram309_checked : box12112_2_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram301_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram309_run box12112_2_gram309_left_eq box12112_2_gram309_right_eq box12112_2_gram310_checked box12112_2_gram313_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
