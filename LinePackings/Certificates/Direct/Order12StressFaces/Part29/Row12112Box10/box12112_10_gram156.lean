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
private def box12112_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram155_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_10_gram156_run0 : Option (Grid 12) := box12112_10_gram156_run0Rows.map Grid.ofRows
private theorem box12112_10_gram156_run0_eq : (box12112_10_gram155_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_10_gram156_run0 := by decide +kernel

private theorem box12112_10_gram156_run : box12112_10_gram155_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_10_gram156_run0 :=
  box12112_10_gram156_run0_eq

private def box12112_10_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram156_run0 0 0 3 6 (-10570404125121) false).map Grid.toRows)
private def box12112_10_gram156_left : Option (Grid 12) := box12112_10_gram156_leftRows.map Grid.ofRows
private theorem box12112_10_gram156_left_eq : splitChild? row12112Orientation.signs box12112_10_gram156_run0 0 0 3 6 (-10570404125121) false = box12112_10_gram156_left := by decide +kernel

private def box12112_10_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram156_run0 0 0 3 6 (-10570404125121) true).map Grid.toRows)
private def box12112_10_gram156_right : Option (Grid 12) := box12112_10_gram156_rightRows.map Grid.ofRows
private theorem box12112_10_gram156_right_eq : splitChild? row12112Orientation.signs box12112_10_gram156_run0 0 0 3 6 (-10570404125121) true = box12112_10_gram156_right := by decide +kernel

private def box12112_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram156_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_10_gram157_run0 : Option (Grid 12) := box12112_10_gram157_run0Rows.map Grid.ofRows
private theorem box12112_10_gram157_run0_eq : (box12112_10_gram156_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_10_gram157_run0 := by decide +kernel

private theorem box12112_10_gram157_run : box12112_10_gram156_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_10_gram157_run0 :=
  box12112_10_gram157_run0_eq

private def box12112_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram157_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram157_left : Option (Grid 12) := box12112_10_gram157_leftRows.map Grid.ofRows
private theorem box12112_10_gram157_left_eq : splitChild? row12112Orientation.signs box12112_10_gram157_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram157_left := by decide +kernel

private def box12112_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram157_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram157_right : Option (Grid 12) := box12112_10_gram157_rightRows.map Grid.ofRows
private theorem box12112_10_gram157_right_eq : splitChild? row12112Orientation.signs box12112_10_gram157_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram157_right := by decide +kernel

private theorem box12112_10_gram158_run : box12112_10_gram157_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram157_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram157_left

private def box12112_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram157_left 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram158_left : Option (Grid 12) := box12112_10_gram158_leftRows.map Grid.ofRows
private theorem box12112_10_gram158_left_eq : splitChild? row12112Orientation.signs box12112_10_gram157_left 0 0 2 3 (33641050628729) false = box12112_10_gram158_left := by decide +kernel

private def box12112_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram157_left 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram158_right : Option (Grid 12) := box12112_10_gram158_rightRows.map Grid.ofRows
private theorem box12112_10_gram158_right_eq : splitChild? row12112Orientation.signs box12112_10_gram157_left 0 0 2 3 (33641050628729) true = box12112_10_gram158_right := by decide +kernel

private def box12112_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram158_left.bind (run row12112Orientation.signs 8 0x51324210768351628652653261322130))).map Grid.toRows)
private def box12112_10_gram159_run0 : Option (Grid 12) := box12112_10_gram159_run0Rows.map Grid.ofRows
private theorem box12112_10_gram159_run0_eq : (box12112_10_gram158_left.bind (run row12112Orientation.signs 8 0x51324210768351628652653261322130)) = box12112_10_gram159_run0 := by decide +kernel

private theorem box12112_10_gram159_run : box12112_10_gram158_left.bind (run row12112Orientation.signs 8 0x51324210768351628652653261322130) = box12112_10_gram159_run0 :=
  box12112_10_gram159_run0_eq

private def box12112_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram159_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram159_left : Option (Grid 12) := box12112_10_gram159_leftRows.map Grid.ofRows
private theorem box12112_10_gram159_left_eq : splitChild? row12112Orientation.signs box12112_10_gram159_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram159_left := by decide +kernel

private def box12112_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram159_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram159_right : Option (Grid 12) := box12112_10_gram159_rightRows.map Grid.ofRows
private theorem box12112_10_gram159_right_eq : splitChild? row12112Orientation.signs box12112_10_gram159_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram159_right := by decide +kernel

private def box12112_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram159_left.bind (run row12112Orientation.signs 11 0xb263b372b263b376b165768372837263816351638632))).map Grid.toRows)
private def box12112_10_gram160_run0 : Option (Grid 12) := box12112_10_gram160_run0Rows.map Grid.ofRows
private theorem box12112_10_gram160_run0_eq : (box12112_10_gram159_left.bind (run row12112Orientation.signs 11 0xb263b372b263b376b165768372837263816351638632)) = box12112_10_gram160_run0 := by decide +kernel

private theorem box12112_10_gram160_run : box12112_10_gram159_left.bind (run row12112Orientation.signs 11 0xb263b372b263b376b165768372837263816351638632) = box12112_10_gram160_run0 :=
  box12112_10_gram160_run0_eq

private def box12112_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram160_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram160_left : Option (Grid 12) := box12112_10_gram160_leftRows.map Grid.ofRows
private theorem box12112_10_gram160_left_eq : splitChild? row12112Orientation.signs box12112_10_gram160_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram160_left := by decide +kernel

private def box12112_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram160_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram160_right : Option (Grid 12) := box12112_10_gram160_rightRows.map Grid.ofRows
private theorem box12112_10_gram160_right_eq : splitChild? row12112Orientation.signs box12112_10_gram160_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram160_right := by decide +kernel

private def box12112_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram160_left.bind (run row12112Orientation.signs 11 0xb263b37254bab263b372b532b263b372b263b3727283))).map Grid.toRows)
private def box12112_10_gram161_run0 : Option (Grid 12) := box12112_10_gram161_run0Rows.map Grid.ofRows
private theorem box12112_10_gram161_run0_eq : (box12112_10_gram160_left.bind (run row12112Orientation.signs 11 0xb263b37254bab263b372b532b263b372b263b3727283)) = box12112_10_gram161_run0 := by decide +kernel

private theorem box12112_10_gram161_run : box12112_10_gram160_left.bind (run row12112Orientation.signs 11 0xb263b37254bab263b372b532b263b372b263b3727283) = box12112_10_gram161_run0 :=
  box12112_10_gram161_run0_eq

private def box12112_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram161_run0 0 0 2 3 (26312302433207) false).map Grid.toRows)
private def box12112_10_gram161_left : Option (Grid 12) := box12112_10_gram161_leftRows.map Grid.ofRows
private theorem box12112_10_gram161_left_eq : splitChild? row12112Orientation.signs box12112_10_gram161_run0 0 0 2 3 (26312302433207) false = box12112_10_gram161_left := by decide +kernel

private def box12112_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram161_run0 0 0 2 3 (26312302433207) true).map Grid.toRows)
private def box12112_10_gram161_right : Option (Grid 12) := box12112_10_gram161_rightRows.map Grid.ofRows
private theorem box12112_10_gram161_right_eq : splitChild? row12112Orientation.signs box12112_10_gram161_run0 0 0 2 3 (26312302433207) true = box12112_10_gram161_right := by decide +kernel

private def box12112_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram161_left.bind (run row12112Orientation.signs 27 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532b4326132927142512130))).map Grid.toRows)
private def box12112_10_gram162_run0 : Option (Grid 12) := box12112_10_gram162_run0Rows.map Grid.ofRows
private theorem box12112_10_gram162_run0_eq : (box12112_10_gram161_left.bind (run row12112Orientation.signs 27 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532b4326132927142512130)) = box12112_10_gram162_run0 := by decide +kernel

private theorem box12112_10_gram162_run : box12112_10_gram161_left.bind (run row12112Orientation.signs 27 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532b4326132927142512130) = box12112_10_gram162_run0 :=
  box12112_10_gram162_run0_eq

def box12112_10_gram162 : Tree 12 := .close 27 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532b4326132927142512130
private theorem box12112_10_gram162_checked : box12112_10_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram162_run (by decide +kernel)

private def box12112_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram161_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_10_gram163_run0 : Option (Grid 12) := box12112_10_gram163_run0Rows.map Grid.ofRows
private theorem box12112_10_gram163_run0_eq : (box12112_10_gram161_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_10_gram163_run0 := by decide +kernel

private theorem box12112_10_gram163_run : box12112_10_gram161_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_10_gram163_run0 :=
  box12112_10_gram163_run0_eq

def box12112_10_gram163 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_10_gram163_checked : box12112_10_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram163_run (by decide +kernel)

def box12112_10_gram161 : Tree 12 := .split 11 0xb263b37254bab263b372b532b263b372b263b3727283 2 3 (26312302433207) box12112_10_gram162 box12112_10_gram163
private theorem box12112_10_gram161_checked : box12112_10_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram160_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram161_run box12112_10_gram161_left_eq box12112_10_gram161_right_eq box12112_10_gram162_checked box12112_10_gram163_checked

private def box12112_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram160_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873a182b372b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132))).map Grid.toRows)
private def box12112_10_gram164_run0 : Option (Grid 12) := box12112_10_gram164_run0Rows.map Grid.ofRows
private theorem box12112_10_gram164_run0_eq : (box12112_10_gram160_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873a182b372b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132)) = box12112_10_gram164_run0 := by decide +kernel

private theorem box12112_10_gram164_run : box12112_10_gram160_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873a182b372b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132) = box12112_10_gram164_run0 :=
  box12112_10_gram164_run0_eq

def box12112_10_gram164 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b873a182b372b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132
private theorem box12112_10_gram164_checked : box12112_10_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram164_run (by decide +kernel)

def box12112_10_gram160 : Tree 12 := .split 11 0xb263b372b263b376b165768372837263816351638632 2 8 (-147433459880095) box12112_10_gram161 box12112_10_gram164
private theorem box12112_10_gram160_checked : box12112_10_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram160_run box12112_10_gram160_left_eq box12112_10_gram160_right_eq box12112_10_gram161_checked box12112_10_gram164_checked

private def box12112_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram159_right.bind (run row12112Orientation.signs 15 0xb263b163b372b263b372b276768372837263863276835163865265326132))).map Grid.toRows)
private def box12112_10_gram165_run0 : Option (Grid 12) := box12112_10_gram165_run0Rows.map Grid.ofRows
private theorem box12112_10_gram165_run0_eq : (box12112_10_gram159_right.bind (run row12112Orientation.signs 15 0xb263b163b372b263b372b276768372837263863276835163865265326132)) = box12112_10_gram165_run0 := by decide +kernel

private theorem box12112_10_gram165_run : box12112_10_gram159_right.bind (run row12112Orientation.signs 15 0xb263b163b372b263b372b276768372837263863276835163865265326132) = box12112_10_gram165_run0 :=
  box12112_10_gram165_run0_eq

private def box12112_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram165_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram165_left : Option (Grid 12) := box12112_10_gram165_leftRows.map Grid.ofRows
private theorem box12112_10_gram165_left_eq : splitChild? row12112Orientation.signs box12112_10_gram165_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram165_left := by decide +kernel

private def box12112_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram165_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram165_right : Option (Grid 12) := box12112_10_gram165_rightRows.map Grid.ofRows
private theorem box12112_10_gram165_right_eq : splitChild? row12112Orientation.signs box12112_10_gram165_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram165_right := by decide +kernel

private def box12112_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram165_left.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414231431043b2b372a1524251403154baa2b8a8b5a3b543b2b832b532b432425154baa3b6b873b563b263b372a2857283b263b372))).map Grid.toRows)
private def box12112_10_gram166_run0 : Option (Grid 12) := box12112_10_gram166_run0Rows.map Grid.ofRows
private theorem box12112_10_gram166_run0_eq : (box12112_10_gram165_left.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414231431043b2b372a1524251403154baa2b8a8b5a3b543b2b832b532b432425154baa3b6b873b563b263b372a2857283b263b372)) = box12112_10_gram166_run0 := by decide +kernel

private theorem box12112_10_gram166_run : box12112_10_gram165_left.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414231431043b2b372a1524251403154baa2b8a8b5a3b543b2b832b532b432425154baa3b6b873b563b263b372a2857283b263b372) = box12112_10_gram166_run0 :=
  box12112_10_gram166_run0_eq

def box12112_10_gram166 : Tree 12 := .close 31 0xb1a4b432b132a132a3414231431043b2b372a1524251403154baa2b8a8b5a3b543b2b832b532b432425154baa3b6b873b563b263b372a2857283b263b372
private theorem box12112_10_gram166_checked : box12112_10_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram166_run (by decide +kernel)

private def box12112_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram165_right.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b563b263b372b8328632))).map Grid.toRows)
private def box12112_10_gram167_run0 : Option (Grid 12) := box12112_10_gram167_run0Rows.map Grid.ofRows
private theorem box12112_10_gram167_run0_eq : (box12112_10_gram165_right.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b563b263b372b8328632)) = box12112_10_gram167_run0 := by decide +kernel

private theorem box12112_10_gram167_run : box12112_10_gram165_right.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b563b263b372b8328632) = box12112_10_gram167_run0 :=
  box12112_10_gram167_run0_eq

def box12112_10_gram167 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b563b263b372b8328632
private theorem box12112_10_gram167_checked : box12112_10_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram167_run (by decide +kernel)

def box12112_10_gram165 : Tree 12 := .split 15 0xb263b163b372b263b372b276768372837263863276835163865265326132 2 8 (-147433459880095) box12112_10_gram166 box12112_10_gram167
private theorem box12112_10_gram165_checked : box12112_10_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram165_run box12112_10_gram165_left_eq box12112_10_gram165_right_eq box12112_10_gram166_checked box12112_10_gram167_checked

def box12112_10_gram159 : Tree 12 := .split 8 0x51324210768351628652653261322130 3 6 (-22592081055775) box12112_10_gram160 box12112_10_gram165
private theorem box12112_10_gram159_checked : box12112_10_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram159_run box12112_10_gram159_left_eq box12112_10_gram159_right_eq box12112_10_gram160_checked box12112_10_gram165_checked

private def box12112_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram158_right.bind (run row12112Orientation.signs 16 0x7285753272855132503275217283726350635162865265326132513260322130))).map Grid.toRows)
private def box12112_10_gram168_run0 : Option (Grid 12) := box12112_10_gram168_run0Rows.map Grid.ofRows
private theorem box12112_10_gram168_run0_eq : (box12112_10_gram158_right.bind (run row12112Orientation.signs 16 0x7285753272855132503275217283726350635162865265326132513260322130)) = box12112_10_gram168_run0 := by decide +kernel

private theorem box12112_10_gram168_run : box12112_10_gram158_right.bind (run row12112Orientation.signs 16 0x7285753272855132503275217283726350635162865265326132513260322130) = box12112_10_gram168_run0 :=
  box12112_10_gram168_run0_eq

private def box12112_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram168_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram168_left : Option (Grid 12) := box12112_10_gram168_leftRows.map Grid.ofRows
private theorem box12112_10_gram168_left_eq : splitChild? row12112Orientation.signs box12112_10_gram168_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram168_left := by decide +kernel

private def box12112_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram168_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram168_right : Option (Grid 12) := box12112_10_gram168_rightRows.map Grid.ofRows
private theorem box12112_10_gram168_right_eq : splitChild? row12112Orientation.signs box12112_10_gram168_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram168_right := by decide +kernel

private def box12112_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram168_left.bind (run row12112Orientation.signs 8 0xb1659362906265327132613260329271))).map Grid.toRows)
private def box12112_10_gram169_run0 : Option (Grid 12) := box12112_10_gram169_run0Rows.map Grid.ofRows
private theorem box12112_10_gram169_run0_eq : (box12112_10_gram168_left.bind (run row12112Orientation.signs 8 0xb1659362906265327132613260329271)) = box12112_10_gram169_run0 := by decide +kernel

private theorem box12112_10_gram169_run : box12112_10_gram168_left.bind (run row12112Orientation.signs 8 0xb1659362906265327132613260329271) = box12112_10_gram169_run0 :=
  box12112_10_gram169_run0_eq

private def box12112_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram169_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram169_left : Option (Grid 12) := box12112_10_gram169_leftRows.map Grid.ofRows
private theorem box12112_10_gram169_left_eq : splitChild? row12112Orientation.signs box12112_10_gram169_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram169_left := by decide +kernel

private def box12112_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram169_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram169_right : Option (Grid 12) := box12112_10_gram169_rightRows.map Grid.ofRows
private theorem box12112_10_gram169_right_eq : splitChild? row12112Orientation.signs box12112_10_gram169_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram169_right := by decide +kernel

private def box12112_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram169_left.bind (run row12112Orientation.signs 22 0x6194648386928491439192718196928672859183816386929362753271329271928672857283918386328132))).map Grid.toRows)
private def box12112_10_gram170_run0 : Option (Grid 12) := box12112_10_gram170_run0Rows.map Grid.ofRows
private theorem box12112_10_gram170_run0_eq : (box12112_10_gram169_left.bind (run row12112Orientation.signs 22 0x6194648386928491439192718196928672859183816386929362753271329271928672857283918386328132)) = box12112_10_gram170_run0 := by decide +kernel

private theorem box12112_10_gram170_run : box12112_10_gram169_left.bind (run row12112Orientation.signs 22 0x6194648386928491439192718196928672859183816386929362753271329271928672857283918386328132) = box12112_10_gram170_run0 :=
  box12112_10_gram170_run0_eq

def box12112_10_gram170 : Tree 12 := .close 22 0x6194648386928491439192718196928672859183816386929362753271329271928672857283918386328132
private theorem box12112_10_gram170_checked : box12112_10_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram170_run (by decide +kernel)

private def box12112_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram169_right.bind (run row12112Orientation.signs 32 0xb194b983b873b863b372b172b9629362713272b1b271b3219286b1a5b563b2636582b372927186909065a194b2639582b3729172927190719286b2767683806386327132703272839183508286528132))).map Grid.toRows)
private def box12112_10_gram171_run0 : Option (Grid 12) := box12112_10_gram171_run0Rows.map Grid.ofRows
private theorem box12112_10_gram171_run0_eq : (box12112_10_gram169_right.bind (run row12112Orientation.signs 32 0xb194b983b873b863b372b172b9629362713272b1b271b3219286b1a5b563b2636582b372927186909065a194b2639582b3729172927190719286b2767683806386327132703272839183508286528132)) = box12112_10_gram171_run0 := by decide +kernel

private def box12112_10_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram171_run0.bind (run row12112Orientation.signs 8 0xb194b983b873b863b372b172b9629362))).map Grid.toRows)
private def box12112_10_gram171_run32 : Option (Grid 12) := box12112_10_gram171_run32Rows.map Grid.ofRows
private theorem box12112_10_gram171_run32_eq : (box12112_10_gram171_run0.bind (run row12112Orientation.signs 8 0xb194b983b873b863b372b172b9629362)) = box12112_10_gram171_run32 := by decide +kernel

private theorem box12112_10_gram171_run : box12112_10_gram169_right.bind (run row12112Orientation.signs 40 0xb194b983b873b863b372b172b9629362713272b1b271b3219286b1a5b563b2636582b372927186909065a194b2639582b3729172927190719286b2767683806386327132703272839183508286528132) = box12112_10_gram171_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb194b983b873b863b372b172b9629362713272b1b271b3219286b1a5b563b2636582b372927186909065a194b2639582b3729172927190719286b2767683806386327132703272839183508286528132 box12112_10_gram171_run0_eq (box12112_10_gram171_run32_eq)

def box12112_10_gram171 : Tree 12 := .close 40 0xb194b983b873b863b372b172b9629362713272b1b271b3219286b1a5b563b2636582b372927186909065a194b2639582b3729172927190719286b2767683806386327132703272839183508286528132
private theorem box12112_10_gram171_checked : box12112_10_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram171_run (by decide +kernel)

def box12112_10_gram169 : Tree 12 := .split 8 0xb1659362906265327132613260329271 2 8 (-147433459880095) box12112_10_gram170 box12112_10_gram171
private theorem box12112_10_gram169_checked : box12112_10_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram169_run box12112_10_gram169_left_eq box12112_10_gram169_right_eq box12112_10_gram170_checked box12112_10_gram171_checked

private def box12112_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram168_right.bind (run row12112Orientation.signs 6 0xb16586527532653261326032))).map Grid.toRows)
private def box12112_10_gram172_run0 : Option (Grid 12) := box12112_10_gram172_run0Rows.map Grid.ofRows
private theorem box12112_10_gram172_run0_eq : (box12112_10_gram168_right.bind (run row12112Orientation.signs 6 0xb16586527532653261326032)) = box12112_10_gram172_run0 := by decide +kernel

private theorem box12112_10_gram172_run : box12112_10_gram168_right.bind (run row12112Orientation.signs 6 0xb16586527532653261326032) = box12112_10_gram172_run0 :=
  box12112_10_gram172_run0_eq

private def box12112_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram172_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram172_left : Option (Grid 12) := box12112_10_gram172_leftRows.map Grid.ofRows
private theorem box12112_10_gram172_left_eq : splitChild? row12112Orientation.signs box12112_10_gram172_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram172_left := by decide +kernel

private def box12112_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram172_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram172_right : Option (Grid 12) := box12112_10_gram172_rightRows.map Grid.ofRows
private theorem box12112_10_gram172_right_eq : splitChild? row12112Orientation.signs box12112_10_gram172_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram172_right := by decide +kernel

private def box12112_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram172_left.bind (run row12112Orientation.signs 32 0x8462648142818461864186908490429061988196908690714031869071327032849143919071728590658193918395829362906275327132703292719286728572835082805286328132))).map Grid.toRows)
private def box12112_10_gram173_run0 : Option (Grid 12) := box12112_10_gram173_run0Rows.map Grid.ofRows
private theorem box12112_10_gram173_run0_eq : (box12112_10_gram172_left.bind (run row12112Orientation.signs 32 0x8462648142818461864186908490429061988196908690714031869071327032849143919071728590658193918395829362906275327132703292719286728572835082805286328132)) = box12112_10_gram173_run0 := by decide +kernel

private def box12112_10_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram173_run0.bind (run row12112Orientation.signs 5 0x84626481428184618641))).map Grid.toRows)
private def box12112_10_gram173_run32 : Option (Grid 12) := box12112_10_gram173_run32Rows.map Grid.ofRows
private theorem box12112_10_gram173_run32_eq : (box12112_10_gram173_run0.bind (run row12112Orientation.signs 5 0x84626481428184618641)) = box12112_10_gram173_run32 := by decide +kernel

private theorem box12112_10_gram173_run : box12112_10_gram172_left.bind (run row12112Orientation.signs 37 0x8462648142818461864186908490429061988196908690714031869071327032849143919071728590658193918395829362906275327132703292719286728572835082805286328132) = box12112_10_gram173_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8462648142818461864186908490429061988196908690714031869071327032849143919071728590658193918395829362906275327132703292719286728572835082805286328132 box12112_10_gram173_run0_eq (box12112_10_gram173_run32_eq)

def box12112_10_gram173 : Tree 12 := .close 37 0x8462648142818461864186908490429061988196908690714031869071327032849143919071728590658193918395829362906275327132703292719286728572835082805286328132
private theorem box12112_10_gram173_checked : box12112_10_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram173_run (by decide +kernel)

private def box12112_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram172_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a1949183b263b3729362813292719286b27676838632713272838652))).map Grid.toRows)
private def box12112_10_gram174_run0 : Option (Grid 12) := box12112_10_gram174_run0Rows.map Grid.ofRows
private theorem box12112_10_gram174_run0_eq : (box12112_10_gram172_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a1949183b263b3729362813292719286b27676838632713272838652)) = box12112_10_gram174_run0 := by decide +kernel

private theorem box12112_10_gram174_run : box12112_10_gram172_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a1949183b263b3729362813292719286b27676838632713272838652) = box12112_10_gram174_run0 :=
  box12112_10_gram174_run0_eq

def box12112_10_gram174 : Tree 12 := .close 19 0x21b7b1a5b563b263b372a1949183b263b3729362813292719286b27676838632713272838652
private theorem box12112_10_gram174_checked : box12112_10_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram174_run (by decide +kernel)

def box12112_10_gram172 : Tree 12 := .split 6 0xb16586527532653261326032 2 8 (-147433459880095) box12112_10_gram173 box12112_10_gram174
private theorem box12112_10_gram172_checked : box12112_10_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram172_run box12112_10_gram172_left_eq box12112_10_gram172_right_eq box12112_10_gram173_checked box12112_10_gram174_checked

def box12112_10_gram168 : Tree 12 := .split 16 0x7285753272855132503275217283726350635162865265326132513260322130 3 6 (-22592081055775) box12112_10_gram169 box12112_10_gram172
private theorem box12112_10_gram168_checked : box12112_10_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram168_run box12112_10_gram168_left_eq box12112_10_gram168_right_eq box12112_10_gram169_checked box12112_10_gram172_checked

def box12112_10_gram158 : Tree 12 := .split 0 0x0 2 3 (33641050628729) box12112_10_gram159 box12112_10_gram168
private theorem box12112_10_gram158_checked : box12112_10_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram158_run box12112_10_gram158_left_eq box12112_10_gram158_right_eq box12112_10_gram159_checked box12112_10_gram168_checked

private def box12112_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram157_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b173b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_10_gram175_run0 : Option (Grid 12) := box12112_10_gram175_run0Rows.map Grid.ofRows
private theorem box12112_10_gram175_run0_eq : (box12112_10_gram157_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b173b263b372b276768372837263863276838652)) = box12112_10_gram175_run0 := by decide +kernel

private theorem box12112_10_gram175_run : box12112_10_gram157_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b173b263b372b276768372837263863276838652) = box12112_10_gram175_run0 :=
  box12112_10_gram175_run0_eq

private def box12112_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram175_run0 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram175_left : Option (Grid 12) := box12112_10_gram175_leftRows.map Grid.ofRows
private theorem box12112_10_gram175_left_eq : splitChild? row12112Orientation.signs box12112_10_gram175_run0 0 0 2 3 (33641050628729) false = box12112_10_gram175_left := by decide +kernel

private def box12112_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram175_run0 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram175_right : Option (Grid 12) := box12112_10_gram175_rightRows.map Grid.ofRows
private theorem box12112_10_gram175_right_eq : splitChild? row12112Orientation.signs box12112_10_gram175_run0 0 0 2 3 (33641050628729) true = box12112_10_gram175_right := by decide +kernel

private def box12112_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram175_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3875386b873b2635163b83265328132b38753867283b873b2638163b3725162b832863261322130))).map Grid.toRows)
private def box12112_10_gram176_run0 : Option (Grid 12) := box12112_10_gram176_run0Rows.map Grid.ofRows
private theorem box12112_10_gram176_run0_eq : (box12112_10_gram175_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3875386b873b2635163b83265328132b38753867283b873b2638163b3725162b832863261322130)) = box12112_10_gram176_run0 := by decide +kernel

private def box12112_10_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram176_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_10_gram176_run32 : Option (Grid 12) := box12112_10_gram176_run32Rows.map Grid.ofRows
private theorem box12112_10_gram176_run32_eq : (box12112_10_gram176_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_10_gram176_run32 := by decide +kernel

private theorem box12112_10_gram176_run : box12112_10_gram175_left.bind (run row12112Orientation.signs 33 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3875386b873b2635163b83265328132b38753867283b873b2638163b3725162b832863261322130) = box12112_10_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3875386b873b2635163b83265328132b38753867283b873b2638163b3725162b832863261322130 box12112_10_gram176_run0_eq (box12112_10_gram176_run32_eq)

def box12112_10_gram176 : Tree 12 := .close 33 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3875386b873b2635163b83265328132b38753867283b873b2638163b3725162b832863261322130
private theorem box12112_10_gram176_checked : box12112_10_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram176_run (by decide +kernel)

private def box12112_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram175_right.bind (run row12112Orientation.signs 21 0xb832b532a285b873b372b263b372b263b063b372a0528132503272838163506353825162613260322130))).map Grid.toRows)
private def box12112_10_gram177_run0 : Option (Grid 12) := box12112_10_gram177_run0Rows.map Grid.ofRows
private theorem box12112_10_gram177_run0_eq : (box12112_10_gram175_right.bind (run row12112Orientation.signs 21 0xb832b532a285b873b372b263b372b263b063b372a0528132503272838163506353825162613260322130)) = box12112_10_gram177_run0 := by decide +kernel

private theorem box12112_10_gram177_run : box12112_10_gram175_right.bind (run row12112Orientation.signs 21 0xb832b532a285b873b372b263b372b263b063b372a0528132503272838163506353825162613260322130) = box12112_10_gram177_run0 :=
  box12112_10_gram177_run0_eq

private def box12112_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram177_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram177_left : Option (Grid 12) := box12112_10_gram177_leftRows.map Grid.ofRows
private theorem box12112_10_gram177_left_eq : splitChild? row12112Orientation.signs box12112_10_gram177_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram177_left := by decide +kernel

private def box12112_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram177_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram177_right : Option (Grid 12) := box12112_10_gram177_rightRows.map Grid.ofRows
private theorem box12112_10_gram177_right_eq : splitChild? row12112Orientation.signs box12112_10_gram177_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram177_right := by decide +kernel

private def box12112_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram177_left.bind (run row12112Orientation.signs 32 0x51bab1a5a152b532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b2638063a182b372b5326532b1325132b03250325386a8b586b376b3b563b26365326032))).map Grid.toRows)
private def box12112_10_gram178_run0 : Option (Grid 12) := box12112_10_gram178_run0Rows.map Grid.ofRows
private theorem box12112_10_gram178_run0_eq : (box12112_10_gram177_left.bind (run row12112Orientation.signs 32 0x51bab1a5a152b532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b2638063a182b372b5326532b1325132b03250325386a8b586b376b3b563b26365326032)) = box12112_10_gram178_run0 := by decide +kernel

private def box12112_10_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram178_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_10_gram178_run32 : Option (Grid 12) := box12112_10_gram178_run32Rows.map Grid.ofRows
private theorem box12112_10_gram178_run32_eq : (box12112_10_gram178_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_10_gram178_run32 := by decide +kernel

private theorem box12112_10_gram178_run : box12112_10_gram177_left.bind (run row12112Orientation.signs 33 0x51bab1a5a152b532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b2638063a182b372b5326532b1325132b03250325386a8b586b376b3b563b26365326032) = box12112_10_gram178_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a5a152b532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b2638063a182b372b5326532b1325132b03250325386a8b586b376b3b563b26365326032 box12112_10_gram178_run0_eq (box12112_10_gram178_run32_eq)

def box12112_10_gram178 : Tree 12 := .close 33 0x51bab1a5a152b532b1325132a2b1a150a0b85386a8b5b1a5b8738673b563b2638063a182b372b5326532b1325132b03250325386a8b586b376b3b563b26365326032
private theorem box12112_10_gram178_checked : box12112_10_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram178_run (by decide +kernel)

private def box12112_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram177_right.bind (run row12112Orientation.signs 13 0xb1a5b563a152b532b1325132a2b85386a8b5b563b26386326532))).map Grid.toRows)
private def box12112_10_gram179_run0 : Option (Grid 12) := box12112_10_gram179_run0Rows.map Grid.ofRows
private theorem box12112_10_gram179_run0_eq : (box12112_10_gram177_right.bind (run row12112Orientation.signs 13 0xb1a5b563a152b532b1325132a2b85386a8b5b563b26386326532)) = box12112_10_gram179_run0 := by decide +kernel

private theorem box12112_10_gram179_run : box12112_10_gram177_right.bind (run row12112Orientation.signs 13 0xb1a5b563a152b532b1325132a2b85386a8b5b563b26386326532) = box12112_10_gram179_run0 :=
  box12112_10_gram179_run0_eq

def box12112_10_gram179 : Tree 12 := .close 13 0xb1a5b563a152b532b1325132a2b85386a8b5b563b26386326532
private theorem box12112_10_gram179_checked : box12112_10_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram179_run (by decide +kernel)

def box12112_10_gram177 : Tree 12 := .split 21 0xb832b532a285b873b372b263b372b263b063b372a0528132503272838163506353825162613260322130 3 6 (-22592081055775) box12112_10_gram178 box12112_10_gram179
private theorem box12112_10_gram177_checked : box12112_10_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram177_run box12112_10_gram177_left_eq box12112_10_gram177_right_eq box12112_10_gram178_checked box12112_10_gram179_checked

def box12112_10_gram175 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b173b263b372b276768372837263863276838652 2 3 (33641050628729) box12112_10_gram176 box12112_10_gram177
private theorem box12112_10_gram175_checked : box12112_10_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram175_run box12112_10_gram175_left_eq box12112_10_gram175_right_eq box12112_10_gram176_checked box12112_10_gram177_checked

def box12112_10_gram157 : Tree 12 := .split 1 0x6532 2 8 (-135756195730785) box12112_10_gram158 box12112_10_gram175
private theorem box12112_10_gram157_checked : box12112_10_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram157_run box12112_10_gram157_left_eq box12112_10_gram157_right_eq box12112_10_gram158_checked box12112_10_gram175_checked

private def box12112_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram156_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_10_gram180_run0 : Option (Grid 12) := box12112_10_gram180_run0Rows.map Grid.ofRows
private theorem box12112_10_gram180_run0_eq : (box12112_10_gram156_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_10_gram180_run0 := by decide +kernel

private theorem box12112_10_gram180_run : box12112_10_gram156_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_10_gram180_run0 :=
  box12112_10_gram180_run0_eq

private def box12112_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram180_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram180_left : Option (Grid 12) := box12112_10_gram180_leftRows.map Grid.ofRows
private theorem box12112_10_gram180_left_eq : splitChild? row12112Orientation.signs box12112_10_gram180_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram180_left := by decide +kernel

private def box12112_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram180_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram180_right : Option (Grid 12) := box12112_10_gram180_rightRows.map Grid.ofRows
private theorem box12112_10_gram180_right_eq : splitChild? row12112Orientation.signs box12112_10_gram180_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram180_right := by decide +kernel

private def box12112_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram180_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_10_gram181_run0 : Option (Grid 12) := box12112_10_gram181_run0Rows.map Grid.ofRows
private theorem box12112_10_gram181_run0_eq : (box12112_10_gram180_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_10_gram181_run0 := by decide +kernel

private theorem box12112_10_gram181_run : box12112_10_gram180_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_10_gram181_run0 :=
  box12112_10_gram181_run0_eq

private def box12112_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram181_run0 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram181_left : Option (Grid 12) := box12112_10_gram181_leftRows.map Grid.ofRows
private theorem box12112_10_gram181_left_eq : splitChild? row12112Orientation.signs box12112_10_gram181_run0 0 0 2 3 (33641050628729) false = box12112_10_gram181_left := by decide +kernel

private def box12112_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram181_run0 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram181_right : Option (Grid 12) := box12112_10_gram181_rightRows.map Grid.ofRows
private theorem box12112_10_gram181_right_eq : splitChild? row12112Orientation.signs box12112_10_gram181_run0 0 0 2 3 (33641050628729) true = box12112_10_gram181_right := by decide +kernel

private def box12112_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram181_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8a3b6a8b5b873b263a6b243b2b372b832b532b432425154bab563b263b372b263b372b263b37272837263768386324210b165b263516386526532613251322130))).map Grid.toRows)
private def box12112_10_gram182_run0 : Option (Grid 12) := box12112_10_gram182_run0Rows.map Grid.ofRows
private theorem box12112_10_gram182_run0_eq : (box12112_10_gram181_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8a3b6a8b5b873b263a6b243b2b372b832b532b432425154bab563b263b372b263b372b263b37272837263768386324210b165b263516386526532613251322130)) = box12112_10_gram182_run0 := by decide +kernel

private def box12112_10_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram182_run0.bind (run row12112Orientation.signs 14 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8))).map Grid.toRows)
private def box12112_10_gram182_run32 : Option (Grid 12) := box12112_10_gram182_run32Rows.map Grid.ofRows
private theorem box12112_10_gram182_run32_eq : (box12112_10_gram182_run0.bind (run row12112Orientation.signs 14 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8)) = box12112_10_gram182_run32 := by decide +kernel

private theorem box12112_10_gram182_run : box12112_10_gram181_left.bind (run row12112Orientation.signs 46 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8a3b6a8b5b873b263a6b243b2b372b832b532b432425154bab563b263b372b263b372b263b37272837263768386324210b165b263516386526532613251322130) = box12112_10_gram182_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8a3b6a8b5b873b263a6b243b2b372b832b532b432425154bab563b263b372b263b372b263b37272837263768386324210b165b263516386526532613251322130 box12112_10_gram182_run0_eq (box12112_10_gram182_run32_eq)

def box12112_10_gram182 : Tree 12 := .close 46 0xb1a4b432b132a132a3414231431043b2a352a1524251403154baa2b8a3b6a8b5b873b263a6b243b2b372b832b532b432425154bab563b263b372b263b372b263b37272837263768386324210b165b263516386526532613251322130
private theorem box12112_10_gram182_checked : box12112_10_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram182_run (by decide +kernel)

private def box12112_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram181_right.bind (run row12112Orientation.signs 17 0x728575327285753272857532728575327285752172837263b1628132613251322130))).map Grid.toRows)
private def box12112_10_gram183_run0 : Option (Grid 12) := box12112_10_gram183_run0Rows.map Grid.ofRows
private theorem box12112_10_gram183_run0_eq : (box12112_10_gram181_right.bind (run row12112Orientation.signs 17 0x728575327285753272857532728575327285752172837263b1628132613251322130)) = box12112_10_gram183_run0 := by decide +kernel

private theorem box12112_10_gram183_run : box12112_10_gram181_right.bind (run row12112Orientation.signs 17 0x728575327285753272857532728575327285752172837263b1628132613251322130) = box12112_10_gram183_run0 :=
  box12112_10_gram183_run0_eq

private def box12112_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram183_run0 0 0 3 6 (1451272805532) false).map Grid.toRows)
private def box12112_10_gram183_left : Option (Grid 12) := box12112_10_gram183_leftRows.map Grid.ofRows
private theorem box12112_10_gram183_left_eq : splitChild? row12112Orientation.signs box12112_10_gram183_run0 0 0 3 6 (1451272805532) false = box12112_10_gram183_left := by decide +kernel

private def box12112_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram183_run0 0 0 3 6 (1451272805532) true).map Grid.toRows)
private def box12112_10_gram183_right : Option (Grid 12) := box12112_10_gram183_rightRows.map Grid.ofRows
private theorem box12112_10_gram183_right_eq : splitChild? row12112Orientation.signs box12112_10_gram183_run0 0 0 3 6 (1451272805532) true = box12112_10_gram183_right := by decide +kernel

private def box12112_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram183_left.bind (run row12112Orientation.signs 4 0xb263936265329271))).map Grid.toRows)
private def box12112_10_gram184_run0 : Option (Grid 12) := box12112_10_gram184_run0Rows.map Grid.ofRows
private theorem box12112_10_gram184_run0_eq : (box12112_10_gram183_left.bind (run row12112Orientation.signs 4 0xb263936265329271)) = box12112_10_gram184_run0 := by decide +kernel

private theorem box12112_10_gram184_run : box12112_10_gram183_left.bind (run row12112Orientation.signs 4 0xb263936265329271) = box12112_10_gram184_run0 :=
  box12112_10_gram184_run0_eq

private def box12112_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram184_run0 0 0 2 8 (-147433459880095) false).map Grid.toRows)
private def box12112_10_gram184_left : Option (Grid 12) := box12112_10_gram184_leftRows.map Grid.ofRows
private theorem box12112_10_gram184_left_eq : splitChild? row12112Orientation.signs box12112_10_gram184_run0 0 0 2 8 (-147433459880095) false = box12112_10_gram184_left := by decide +kernel

private def box12112_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram184_run0 0 0 2 8 (-147433459880095) true).map Grid.toRows)
private def box12112_10_gram184_right : Option (Grid 12) := box12112_10_gram184_rightRows.map Grid.ofRows
private theorem box12112_10_gram184_right_eq : splitChild? row12112Orientation.signs box12112_10_gram184_run0 0 0 2 8 (-147433459880095) true = box12112_10_gram184_right := by decide +kernel

private def box12112_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram184_left.bind (run row12112Orientation.signs 22 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172b263b372b263b372713272857532a194728391838132))).map Grid.toRows)
private def box12112_10_gram185_run0 : Option (Grid 12) := box12112_10_gram185_run0Rows.map Grid.ofRows
private theorem box12112_10_gram185_run0_eq : (box12112_10_gram184_left.bind (run row12112Orientation.signs 22 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172b263b372b263b372713272857532a194728391838132)) = box12112_10_gram185_run0 := by decide +kernel

private theorem box12112_10_gram185_run : box12112_10_gram184_left.bind (run row12112Orientation.signs 22 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172b263b372b263b372713272857532a194728391838132) = box12112_10_gram185_run0 :=
  box12112_10_gram185_run0_eq

def box12112_10_gram185 : Tree 12 := .close 22 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172b263b372b263b372713272857532a194728391838132
private theorem box12112_10_gram185_checked : box12112_10_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram185_run (by decide +kernel)

private def box12112_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram184_right.bind (run row12112Orientation.signs 16 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b3727132a194728391838132))).map Grid.toRows)
private def box12112_10_gram186_run0 : Option (Grid 12) := box12112_10_gram186_run0Rows.map Grid.ofRows
private theorem box12112_10_gram186_run0_eq : (box12112_10_gram184_right.bind (run row12112Orientation.signs 16 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b3727132a194728391838132)) = box12112_10_gram186_run0 := by decide +kernel

private theorem box12112_10_gram186_run : box12112_10_gram184_right.bind (run row12112Orientation.signs 16 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b3727132a194728391838132) = box12112_10_gram186_run0 :=
  box12112_10_gram186_run0_eq

def box12112_10_gram186 : Tree 12 := .close 16 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b3727132a194728391838132
private theorem box12112_10_gram186_checked : box12112_10_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram186_run (by decide +kernel)

def box12112_10_gram184 : Tree 12 := .split 4 0xb263936265329271 2 8 (-147433459880095) box12112_10_gram185 box12112_10_gram186
private theorem box12112_10_gram184_checked : box12112_10_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram184_run box12112_10_gram184_left_eq box12112_10_gram184_right_eq box12112_10_gram185_checked box12112_10_gram186_checked

private def box12112_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram183_right.bind (run row12112Orientation.signs 28 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a1949183b263936265329271))).map Grid.toRows)
private def box12112_10_gram187_run0 : Option (Grid 12) := box12112_10_gram187_run0Rows.map Grid.ofRows
private theorem box12112_10_gram187_run0_eq : (box12112_10_gram183_right.bind (run row12112Orientation.signs 28 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a1949183b263936265329271)) = box12112_10_gram187_run0 := by decide +kernel

private theorem box12112_10_gram187_run : box12112_10_gram183_right.bind (run row12112Orientation.signs 28 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a1949183b263936265329271) = box12112_10_gram187_run0 :=
  box12112_10_gram187_run0_eq

def box12112_10_gram187 : Tree 12 := .close 28 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a1949183b263936265329271
private theorem box12112_10_gram187_checked : box12112_10_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram183_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram187_run (by decide +kernel)

def box12112_10_gram183 : Tree 12 := .split 17 0x728575327285753272857532728575327285752172837263b1628132613251322130 3 6 (1451272805532) box12112_10_gram184 box12112_10_gram187
private theorem box12112_10_gram183_checked : box12112_10_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram183_run box12112_10_gram183_left_eq box12112_10_gram183_right_eq box12112_10_gram184_checked box12112_10_gram187_checked

def box12112_10_gram181 : Tree 12 := .split 1 0xa285 2 3 (33641050628729) box12112_10_gram182 box12112_10_gram183
private theorem box12112_10_gram181_checked : box12112_10_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram181_run box12112_10_gram181_left_eq box12112_10_gram181_right_eq box12112_10_gram182_checked box12112_10_gram183_checked

private def box12112_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram180_right.bind (run row12112Orientation.signs 32 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b173b263b372b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_10_gram188_run0 : Option (Grid 12) := box12112_10_gram188_run0Rows.map Grid.ofRows
private theorem box12112_10_gram188_run0_eq : (box12112_10_gram180_right.bind (run row12112Orientation.signs 32 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b173b263b372b2767683728372638163863276838652)) = box12112_10_gram188_run0 := by decide +kernel

private def box12112_10_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram188_run0.bind (run row12112Orientation.signs 24 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832))).map Grid.toRows)
private def box12112_10_gram188_run32 : Option (Grid 12) := box12112_10_gram188_run32Rows.map Grid.ofRows
private theorem box12112_10_gram188_run32_eq : (box12112_10_gram188_run0.bind (run row12112Orientation.signs 24 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832)) = box12112_10_gram188_run32 := by decide +kernel

private theorem box12112_10_gram188_run : box12112_10_gram180_right.bind (run row12112Orientation.signs 56 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b173b263b372b2767683728372638163863276838652) = box12112_10_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b173b263b372b2767683728372638163863276838652 box12112_10_gram188_run0_eq (box12112_10_gram188_run32_eq)

private def box12112_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram188_run32 0 0 2 3 (33641050628729) false).map Grid.toRows)
private def box12112_10_gram188_left : Option (Grid 12) := box12112_10_gram188_leftRows.map Grid.ofRows
private theorem box12112_10_gram188_left_eq : splitChild? row12112Orientation.signs box12112_10_gram188_run32 0 0 2 3 (33641050628729) false = box12112_10_gram188_left := by decide +kernel

private def box12112_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram188_run32 0 0 2 3 (33641050628729) true).map Grid.toRows)
private def box12112_10_gram188_right : Option (Grid 12) := box12112_10_gram188_rightRows.map Grid.ofRows
private theorem box12112_10_gram188_right_eq : splitChild? row12112Orientation.signs box12112_10_gram188_run32 0 0 2 3 (33641050628729) true = box12112_10_gram188_right := by decide +kernel

private def box12112_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram188_left.bind (run row12112Orientation.signs 8 0x51baa1b8b1a5a152b132813251322130))).map Grid.toRows)
private def box12112_10_gram189_run0 : Option (Grid 12) := box12112_10_gram189_run0Rows.map Grid.ofRows
private theorem box12112_10_gram189_run0_eq : (box12112_10_gram188_left.bind (run row12112Orientation.signs 8 0x51baa1b8b1a5a152b132813251322130)) = box12112_10_gram189_run0 := by decide +kernel

private theorem box12112_10_gram189_run : box12112_10_gram188_left.bind (run row12112Orientation.signs 8 0x51baa1b8b1a5a152b132813251322130) = box12112_10_gram189_run0 :=
  box12112_10_gram189_run0_eq

def box12112_10_gram189 : Tree 12 := .close 8 0x51baa1b8b1a5a152b132813251322130
private theorem box12112_10_gram189_checked : box12112_10_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram189_run (by decide +kernel)

private def box12112_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram188_right.bind (run row12112Orientation.signs 7 0xb1a4a152b432b132513242512130))).map Grid.toRows)
private def box12112_10_gram190_run0 : Option (Grid 12) := box12112_10_gram190_run0Rows.map Grid.ofRows
private theorem box12112_10_gram190_run0_eq : (box12112_10_gram188_right.bind (run row12112Orientation.signs 7 0xb1a4a152b432b132513242512130)) = box12112_10_gram190_run0 := by decide +kernel

private theorem box12112_10_gram190_run : box12112_10_gram188_right.bind (run row12112Orientation.signs 7 0xb1a4a152b432b132513242512130) = box12112_10_gram190_run0 :=
  box12112_10_gram190_run0_eq

def box12112_10_gram190 : Tree 12 := .close 7 0xb1a4a152b432b132513242512130
private theorem box12112_10_gram190_checked : box12112_10_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram190_run (by decide +kernel)

def box12112_10_gram188 : Tree 12 := .split 56 0x54bab38742a5b873b563b263b8325132a2b8b387b873b263b832b3875386b873b263b832b387a8b5b873b563b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b173b263b372b2767683728372638163863276838652 2 3 (33641050628729) box12112_10_gram189 box12112_10_gram190
private theorem box12112_10_gram188_checked : box12112_10_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram188_run box12112_10_gram188_left_eq box12112_10_gram188_right_eq box12112_10_gram189_checked box12112_10_gram190_checked

def box12112_10_gram180 : Tree 12 := .split 4 0x5163516265326132 2 8 (-135756195730785) box12112_10_gram181 box12112_10_gram188
private theorem box12112_10_gram180_checked : box12112_10_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram180_run box12112_10_gram180_left_eq box12112_10_gram180_right_eq box12112_10_gram181_checked box12112_10_gram188_checked

def box12112_10_gram156 : Tree 12 := .split 1 0x2130 3 6 (-10570404125121) box12112_10_gram157 box12112_10_gram180
theorem box12112_10_gram156_checked : box12112_10_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram156_run box12112_10_gram156_left_eq box12112_10_gram156_right_eq box12112_10_gram157_checked box12112_10_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
