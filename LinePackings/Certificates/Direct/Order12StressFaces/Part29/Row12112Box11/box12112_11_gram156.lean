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
private def box12112_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram155_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_11_gram156_run0 : Option (Grid 12) := box12112_11_gram156_run0Rows.map Grid.ofRows
private theorem box12112_11_gram156_run0_eq : (box12112_11_gram155_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_11_gram156_run0 := by decide +kernel

private theorem box12112_11_gram156_run : box12112_11_gram155_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_11_gram156_run0 :=
  box12112_11_gram156_run0_eq

private def box12112_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram156_run0 0 0 3 6 (-10136038120407) false).map Grid.toRows)
private def box12112_11_gram156_left : Option (Grid 12) := box12112_11_gram156_leftRows.map Grid.ofRows
private theorem box12112_11_gram156_left_eq : splitChild? row12112Orientation.signs box12112_11_gram156_run0 0 0 3 6 (-10136038120407) false = box12112_11_gram156_left := by decide +kernel

private def box12112_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram156_run0 0 0 3 6 (-10136038120407) true).map Grid.toRows)
private def box12112_11_gram156_right : Option (Grid 12) := box12112_11_gram156_rightRows.map Grid.ofRows
private theorem box12112_11_gram156_right_eq : splitChild? row12112Orientation.signs box12112_11_gram156_run0 0 0 3 6 (-10136038120407) true = box12112_11_gram156_right := by decide +kernel

private def box12112_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram156_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_11_gram157_run0 : Option (Grid 12) := box12112_11_gram157_run0Rows.map Grid.ofRows
private theorem box12112_11_gram157_run0_eq : (box12112_11_gram156_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_11_gram157_run0 := by decide +kernel

private theorem box12112_11_gram157_run : box12112_11_gram156_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_11_gram157_run0 :=
  box12112_11_gram157_run0_eq

private def box12112_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram157_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram157_left : Option (Grid 12) := box12112_11_gram157_leftRows.map Grid.ofRows
private theorem box12112_11_gram157_left_eq : splitChild? row12112Orientation.signs box12112_11_gram157_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram157_left := by decide +kernel

private def box12112_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram157_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram157_right : Option (Grid 12) := box12112_11_gram157_rightRows.map Grid.ofRows
private theorem box12112_11_gram157_right_eq : splitChild? row12112Orientation.signs box12112_11_gram157_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram157_right := by decide +kernel

private theorem box12112_11_gram158_run : box12112_11_gram157_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram157_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram157_left

private def box12112_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram157_left 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram158_left : Option (Grid 12) := box12112_11_gram158_leftRows.map Grid.ofRows
private theorem box12112_11_gram158_left_eq : splitChild? row12112Orientation.signs box12112_11_gram157_left 0 0 2 3 (34052764602475) false = box12112_11_gram158_left := by decide +kernel

private def box12112_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram157_left 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram158_right : Option (Grid 12) := box12112_11_gram158_rightRows.map Grid.ofRows
private theorem box12112_11_gram158_right_eq : splitChild? row12112Orientation.signs box12112_11_gram157_left 0 0 2 3 (34052764602475) true = box12112_11_gram158_right := by decide +kernel

private def box12112_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram158_left.bind (run row12112Orientation.signs 8 0x51324210768351628652653261322130))).map Grid.toRows)
private def box12112_11_gram159_run0 : Option (Grid 12) := box12112_11_gram159_run0Rows.map Grid.ofRows
private theorem box12112_11_gram159_run0_eq : (box12112_11_gram158_left.bind (run row12112Orientation.signs 8 0x51324210768351628652653261322130)) = box12112_11_gram159_run0 := by decide +kernel

private theorem box12112_11_gram159_run : box12112_11_gram158_left.bind (run row12112Orientation.signs 8 0x51324210768351628652653261322130) = box12112_11_gram159_run0 :=
  box12112_11_gram159_run0_eq

private def box12112_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram159_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram159_left : Option (Grid 12) := box12112_11_gram159_leftRows.map Grid.ofRows
private theorem box12112_11_gram159_left_eq : splitChild? row12112Orientation.signs box12112_11_gram159_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram159_left := by decide +kernel

private def box12112_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram159_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram159_right : Option (Grid 12) := box12112_11_gram159_rightRows.map Grid.ofRows
private theorem box12112_11_gram159_right_eq : splitChild? row12112Orientation.signs box12112_11_gram159_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram159_right := by decide +kernel

private def box12112_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram159_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b376b16576837283726381638632))).map Grid.toRows)
private def box12112_11_gram160_run0 : Option (Grid 12) := box12112_11_gram160_run0Rows.map Grid.ofRows
private theorem box12112_11_gram160_run0_eq : (box12112_11_gram159_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b376b16576837283726381638632)) = box12112_11_gram160_run0 := by decide +kernel

private theorem box12112_11_gram160_run : box12112_11_gram159_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b376b16576837283726381638632) = box12112_11_gram160_run0 :=
  box12112_11_gram160_run0_eq

private def box12112_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram160_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram160_left : Option (Grid 12) := box12112_11_gram160_leftRows.map Grid.ofRows
private theorem box12112_11_gram160_left_eq : splitChild? row12112Orientation.signs box12112_11_gram160_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram160_left := by decide +kernel

private def box12112_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram160_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram160_right : Option (Grid 12) := box12112_11_gram160_rightRows.map Grid.ofRows
private theorem box12112_11_gram160_right_eq : splitChild? row12112Orientation.signs box12112_11_gram160_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram160_right := by decide +kernel

private def box12112_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram160_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372a2857283))).map Grid.toRows)
private def box12112_11_gram161_run0 : Option (Grid 12) := box12112_11_gram161_run0Rows.map Grid.ofRows
private theorem box12112_11_gram161_run0_eq : (box12112_11_gram160_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372a2857283)) = box12112_11_gram161_run0 := by decide +kernel

private theorem box12112_11_gram161_run : box12112_11_gram160_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372a2857283) = box12112_11_gram161_run0 :=
  box12112_11_gram161_run0_eq

private def box12112_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram161_run0 0 0 2 3 (26788176660995) false).map Grid.toRows)
private def box12112_11_gram161_left : Option (Grid 12) := box12112_11_gram161_leftRows.map Grid.ofRows
private theorem box12112_11_gram161_left_eq : splitChild? row12112Orientation.signs box12112_11_gram161_run0 0 0 2 3 (26788176660995) false = box12112_11_gram161_left := by decide +kernel

private def box12112_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram161_run0 0 0 2 3 (26788176660995) true).map Grid.toRows)
private def box12112_11_gram161_right : Option (Grid 12) := box12112_11_gram161_rightRows.map Grid.ofRows
private theorem box12112_11_gram161_right_eq : splitChild? row12112Orientation.signs box12112_11_gram161_run0 0 0 2 3 (26788176660995) true = box12112_11_gram161_right := by decide +kernel

private def box12112_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram161_left.bind (run row12112Orientation.signs 26 0xb1a4a1949172a152b432b132713251324251421054baa2b89286a8b57283b873b563b26351635382b372b8328632653261322130))).map Grid.toRows)
private def box12112_11_gram162_run0 : Option (Grid 12) := box12112_11_gram162_run0Rows.map Grid.ofRows
private theorem box12112_11_gram162_run0_eq : (box12112_11_gram161_left.bind (run row12112Orientation.signs 26 0xb1a4a1949172a152b432b132713251324251421054baa2b89286a8b57283b873b563b26351635382b372b8328632653261322130)) = box12112_11_gram162_run0 := by decide +kernel

private theorem box12112_11_gram162_run : box12112_11_gram161_left.bind (run row12112Orientation.signs 26 0xb1a4a1949172a152b432b132713251324251421054baa2b89286a8b57283b873b563b26351635382b372b8328632653261322130) = box12112_11_gram162_run0 :=
  box12112_11_gram162_run0_eq

def box12112_11_gram162 : Tree 12 := .close 26 0xb1a4a1949172a152b432b132713251324251421054baa2b89286a8b57283b873b563b26351635382b372b8328632653261322130
private theorem box12112_11_gram162_checked : box12112_11_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram162_run (by decide +kernel)

private def box12112_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram161_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_11_gram163_run0 : Option (Grid 12) := box12112_11_gram163_run0Rows.map Grid.ofRows
private theorem box12112_11_gram163_run0_eq : (box12112_11_gram161_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_11_gram163_run0 := by decide +kernel

private theorem box12112_11_gram163_run : box12112_11_gram161_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_11_gram163_run0 :=
  box12112_11_gram163_run0_eq

def box12112_11_gram163 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_11_gram163_checked : box12112_11_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram163_run (by decide +kernel)

def box12112_11_gram161 : Tree 12 := .split 6 0xb263b372b263b372a2857283 2 3 (26788176660995) box12112_11_gram162 box12112_11_gram163
private theorem box12112_11_gram161_checked : box12112_11_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram160_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram161_run box12112_11_gram161_left_eq box12112_11_gram161_right_eq box12112_11_gram162_checked box12112_11_gram163_checked

private def box12112_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram160_right.bind (run row12112Orientation.signs 22 0x51baa1b8b1a5a182b532b132a2b8a8b5a285b873b563b2635163b372b832653251327283b2635382b3728132))).map Grid.toRows)
private def box12112_11_gram164_run0 : Option (Grid 12) := box12112_11_gram164_run0Rows.map Grid.ofRows
private theorem box12112_11_gram164_run0_eq : (box12112_11_gram160_right.bind (run row12112Orientation.signs 22 0x51baa1b8b1a5a182b532b132a2b8a8b5a285b873b563b2635163b372b832653251327283b2635382b3728132)) = box12112_11_gram164_run0 := by decide +kernel

private theorem box12112_11_gram164_run : box12112_11_gram160_right.bind (run row12112Orientation.signs 22 0x51baa1b8b1a5a182b532b132a2b8a8b5a285b873b563b2635163b372b832653251327283b2635382b3728132) = box12112_11_gram164_run0 :=
  box12112_11_gram164_run0_eq

def box12112_11_gram164 : Tree 12 := .close 22 0x51baa1b8b1a5a182b532b132a2b8a8b5a285b873b563b2635163b372b832653251327283b2635382b3728132
private theorem box12112_11_gram164_checked : box12112_11_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram164_run (by decide +kernel)

def box12112_11_gram160 : Tree 12 := .split 12 0xb263b372b263b372b263b376b16576837283726381638632 2 8 (-147729214248675) box12112_11_gram161 box12112_11_gram164
private theorem box12112_11_gram160_checked : box12112_11_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram160_run box12112_11_gram160_left_eq box12112_11_gram160_right_eq box12112_11_gram161_checked box12112_11_gram164_checked

private def box12112_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram159_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b2767683728372638632b16576835163865265326132))).map Grid.toRows)
private def box12112_11_gram165_run0 : Option (Grid 12) := box12112_11_gram165_run0Rows.map Grid.ofRows
private theorem box12112_11_gram165_run0_eq : (box12112_11_gram159_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b2767683728372638632b16576835163865265326132)) = box12112_11_gram165_run0 := by decide +kernel

private theorem box12112_11_gram165_run : box12112_11_gram159_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b2767683728372638632b16576835163865265326132) = box12112_11_gram165_run0 :=
  box12112_11_gram165_run0_eq

private def box12112_11_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram165_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram165_left : Option (Grid 12) := box12112_11_gram165_leftRows.map Grid.ofRows
private theorem box12112_11_gram165_left_eq : splitChild? row12112Orientation.signs box12112_11_gram165_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram165_left := by decide +kernel

private def box12112_11_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram165_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram165_right : Option (Grid 12) := box12112_11_gram165_rightRows.map Grid.ofRows
private theorem box12112_11_gram165_right_eq : splitChild? row12112Orientation.signs box12112_11_gram165_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram165_right := by decide +kernel

private def box12112_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram165_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b543b2a152b5324251403154baa2b8a8b5b87343b2b372b432425154baa3b6b263b372b832b532b432425154bab563b263b372a2857283b263b372))).map Grid.toRows)
private def box12112_11_gram166_run0 : Option (Grid 12) := box12112_11_gram166_run0Rows.map Grid.ofRows
private theorem box12112_11_gram166_run0_eq : (box12112_11_gram165_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b543b2a152b5324251403154baa2b8a8b5b87343b2b372b432425154baa3b6b263b372b832b532b432425154bab563b263b372a2857283b263b372)) = box12112_11_gram166_run0 := by decide +kernel

private def box12112_11_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram166_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132))).map Grid.toRows)
private def box12112_11_gram166_run32 : Option (Grid 12) := box12112_11_gram166_run32Rows.map Grid.ofRows
private theorem box12112_11_gram166_run32_eq : (box12112_11_gram166_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132)) = box12112_11_gram166_run32 := by decide +kernel

private theorem box12112_11_gram166_run : box12112_11_gram165_left.bind (run row12112Orientation.signs 36 0xb1a4b432b132a132a3414310a3b543b2a152b5324251403154baa2b8a8b5b87343b2b372b432425154baa3b6b263b372b832b532b432425154bab563b263b372a2857283b263b372) = box12112_11_gram166_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b432b132a132a3414310a3b543b2a152b5324251403154baa2b8a8b5b87343b2b372b432425154baa3b6b263b372b832b532b432425154bab563b263b372a2857283b263b372 box12112_11_gram166_run0_eq (box12112_11_gram166_run32_eq)

def box12112_11_gram166 : Tree 12 := .close 36 0xb1a4b432b132a132a3414310a3b543b2a152b5324251403154baa2b8a8b5b87343b2b372b432425154baa3b6b263b372b832b532b432425154bab563b263b372a2857283b263b372
private theorem box12112_11_gram166_checked : box12112_11_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram166_run (by decide +kernel)

private def box12112_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram165_right.bind (run row12112Orientation.signs 23 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b8328632b532))).map Grid.toRows)
private def box12112_11_gram167_run0 : Option (Grid 12) := box12112_11_gram167_run0Rows.map Grid.ofRows
private theorem box12112_11_gram167_run0_eq : (box12112_11_gram165_right.bind (run row12112Orientation.signs 23 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b8328632b532)) = box12112_11_gram167_run0 := by decide +kernel

private theorem box12112_11_gram167_run : box12112_11_gram165_right.bind (run row12112Orientation.signs 23 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b8328632b532) = box12112_11_gram167_run0 :=
  box12112_11_gram167_run0_eq

def box12112_11_gram167 : Tree 12 := .close 23 0x51baa1b8a187a8b5a7b5b1a5b873b5638163b372a15275326532b1325132a2b85386a8b57283b873b8328632b532
private theorem box12112_11_gram167_checked : box12112_11_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram167_run (by decide +kernel)

def box12112_11_gram165 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b2767683728372638632b16576835163865265326132 2 8 (-147729214248675) box12112_11_gram166 box12112_11_gram167
private theorem box12112_11_gram165_checked : box12112_11_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram165_run box12112_11_gram165_left_eq box12112_11_gram165_right_eq box12112_11_gram166_checked box12112_11_gram167_checked

def box12112_11_gram159 : Tree 12 := .split 8 0x51324210768351628652653261322130 3 6 (-22143845714880) box12112_11_gram160 box12112_11_gram165
private theorem box12112_11_gram159_checked : box12112_11_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram159_run box12112_11_gram159_left_eq box12112_11_gram159_right_eq box12112_11_gram160_checked box12112_11_gram165_checked

private def box12112_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram158_right.bind (run row12112Orientation.signs 12 0x728575327285513275217283726351628652613251322130))).map Grid.toRows)
private def box12112_11_gram168_run0 : Option (Grid 12) := box12112_11_gram168_run0Rows.map Grid.ofRows
private theorem box12112_11_gram168_run0_eq : (box12112_11_gram158_right.bind (run row12112Orientation.signs 12 0x728575327285513275217283726351628652613251322130)) = box12112_11_gram168_run0 := by decide +kernel

private theorem box12112_11_gram168_run : box12112_11_gram158_right.bind (run row12112Orientation.signs 12 0x728575327285513275217283726351628652613251322130) = box12112_11_gram168_run0 :=
  box12112_11_gram168_run0_eq

private def box12112_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram168_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram168_left : Option (Grid 12) := box12112_11_gram168_leftRows.map Grid.ofRows
private theorem box12112_11_gram168_left_eq : splitChild? row12112Orientation.signs box12112_11_gram168_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram168_left := by decide +kernel

private def box12112_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram168_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram168_right : Option (Grid 12) := box12112_11_gram168_rightRows.map Grid.ofRows
private theorem box12112_11_gram168_right_eq : splitChild? row12112Orientation.signs box12112_11_gram168_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram168_right := by decide +kernel

private def box12112_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram168_left.bind (run row12112Orientation.signs 9 0xb16593629062753265327132613260329271))).map Grid.toRows)
private def box12112_11_gram169_run0 : Option (Grid 12) := box12112_11_gram169_run0Rows.map Grid.ofRows
private theorem box12112_11_gram169_run0_eq : (box12112_11_gram168_left.bind (run row12112Orientation.signs 9 0xb16593629062753265327132613260329271)) = box12112_11_gram169_run0 := by decide +kernel

private theorem box12112_11_gram169_run : box12112_11_gram168_left.bind (run row12112Orientation.signs 9 0xb16593629062753265327132613260329271) = box12112_11_gram169_run0 :=
  box12112_11_gram169_run0_eq

private def box12112_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram169_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram169_left : Option (Grid 12) := box12112_11_gram169_leftRows.map Grid.ofRows
private theorem box12112_11_gram169_left_eq : splitChild? row12112Orientation.signs box12112_11_gram169_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram169_left := by decide +kernel

private def box12112_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram169_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram169_right : Option (Grid 12) := box12112_11_gram169_rightRows.map Grid.ofRows
private theorem box12112_11_gram169_right_eq : splitChild? row12112Orientation.signs box12112_11_gram169_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram169_right := by decide +kernel

private def box12112_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram169_left.bind (run row12112Orientation.signs 20 0x61946483869284914391927181969286918381638692936271329271928672857283918386328132))).map Grid.toRows)
private def box12112_11_gram170_run0 : Option (Grid 12) := box12112_11_gram170_run0Rows.map Grid.ofRows
private theorem box12112_11_gram170_run0_eq : (box12112_11_gram169_left.bind (run row12112Orientation.signs 20 0x61946483869284914391927181969286918381638692936271329271928672857283918386328132)) = box12112_11_gram170_run0 := by decide +kernel

private theorem box12112_11_gram170_run : box12112_11_gram169_left.bind (run row12112Orientation.signs 20 0x61946483869284914391927181969286918381638692936271329271928672857283918386328132) = box12112_11_gram170_run0 :=
  box12112_11_gram170_run0_eq

def box12112_11_gram170 : Tree 12 := .close 20 0x61946483869284914391927181969286918381638692936271329271928672857283918386328132
private theorem box12112_11_gram170_checked : box12112_11_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram170_run (by decide +kernel)

private def box12112_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram169_right.bind (run row12112Orientation.signs 32 0x621061b7b1a57683b5636582b372b17286909086b2638063b37290718690a1949183b263b3729362906290719286b27676838632713270327283918386528132))).map Grid.toRows)
private def box12112_11_gram171_run0 : Option (Grid 12) := box12112_11_gram171_run0Rows.map Grid.ofRows
private theorem box12112_11_gram171_run0_eq : (box12112_11_gram169_right.bind (run row12112Orientation.signs 32 0x621061b7b1a57683b5636582b372b17286909086b2638063b37290718690a1949183b263b3729362906290719286b27676838632713270327283918386528132)) = box12112_11_gram171_run0 := by decide +kernel

private theorem box12112_11_gram171_run : box12112_11_gram169_right.bind (run row12112Orientation.signs 32 0x621061b7b1a57683b5636582b372b17286909086b2638063b37290718690a1949183b263b3729362906290719286b27676838632713270327283918386528132) = box12112_11_gram171_run0 :=
  box12112_11_gram171_run0_eq

def box12112_11_gram171 : Tree 12 := .close 32 0x621061b7b1a57683b5636582b372b17286909086b2638063b37290718690a1949183b263b3729362906290719286b27676838632713270327283918386528132
private theorem box12112_11_gram171_checked : box12112_11_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram171_run (by decide +kernel)

def box12112_11_gram169 : Tree 12 := .split 9 0xb16593629062753265327132613260329271 2 8 (-147729214248675) box12112_11_gram170 box12112_11_gram171
private theorem box12112_11_gram169_checked : box12112_11_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram169_run box12112_11_gram169_left_eq box12112_11_gram169_right_eq box12112_11_gram170_checked box12112_11_gram171_checked

private def box12112_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram168_right.bind (run row12112Orientation.signs 8 0x5032b165506386527532653261326032))).map Grid.toRows)
private def box12112_11_gram172_run0 : Option (Grid 12) := box12112_11_gram172_run0Rows.map Grid.ofRows
private theorem box12112_11_gram172_run0_eq : (box12112_11_gram168_right.bind (run row12112Orientation.signs 8 0x5032b165506386527532653261326032)) = box12112_11_gram172_run0 := by decide +kernel

private theorem box12112_11_gram172_run : box12112_11_gram168_right.bind (run row12112Orientation.signs 8 0x5032b165506386527532653261326032) = box12112_11_gram172_run0 :=
  box12112_11_gram172_run0_eq

private def box12112_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram172_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram172_left : Option (Grid 12) := box12112_11_gram172_leftRows.map Grid.ofRows
private theorem box12112_11_gram172_left_eq : splitChild? row12112Orientation.signs box12112_11_gram172_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram172_left := by decide +kernel

private def box12112_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram172_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram172_right : Option (Grid 12) := box12112_11_gram172_rightRows.map Grid.ofRows
private theorem box12112_11_gram172_right_eq : splitChild? row12112Orientation.signs box12112_11_gram172_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram172_right := by decide +kernel

private def box12112_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram172_left.bind (run row12112Orientation.signs 32 0x43626481438142818461864186908490429061988196908690714031869090659582703284914391927190717285906581939183936275327132703292719286728572835082805286328132))).map Grid.toRows)
private def box12112_11_gram173_run0 : Option (Grid 12) := box12112_11_gram173_run0Rows.map Grid.ofRows
private theorem box12112_11_gram173_run0_eq : (box12112_11_gram172_left.bind (run row12112Orientation.signs 32 0x43626481438142818461864186908490429061988196908690714031869090659582703284914391927190717285906581939183936275327132703292719286728572835082805286328132)) = box12112_11_gram173_run0 := by decide +kernel

private def box12112_11_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram173_run0.bind (run row12112Orientation.signs 6 0x436264814381428184618641))).map Grid.toRows)
private def box12112_11_gram173_run32 : Option (Grid 12) := box12112_11_gram173_run32Rows.map Grid.ofRows
private theorem box12112_11_gram173_run32_eq : (box12112_11_gram173_run0.bind (run row12112Orientation.signs 6 0x436264814381428184618641)) = box12112_11_gram173_run32 := by decide +kernel

private theorem box12112_11_gram173_run : box12112_11_gram172_left.bind (run row12112Orientation.signs 38 0x43626481438142818461864186908490429061988196908690714031869090659582703284914391927190717285906581939183936275327132703292719286728572835082805286328132) = box12112_11_gram173_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x43626481438142818461864186908490429061988196908690714031869090659582703284914391927190717285906581939183936275327132703292719286728572835082805286328132 box12112_11_gram173_run0_eq (box12112_11_gram173_run32_eq)

def box12112_11_gram173 : Tree 12 := .close 38 0x43626481438142818461864186908490429061988196908690714031869090659582703284914391927190717285906581939183936275327132703292719286728572835082805286328132
private theorem box12112_11_gram173_checked : box12112_11_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram173_run (by decide +kernel)

private def box12112_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram172_right.bind (run row12112Orientation.signs 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b172a1949183b263b37293629286b2767683863271329271728386528132))).map Grid.toRows)
private def box12112_11_gram174_run0 : Option (Grid 12) := box12112_11_gram174_run0Rows.map Grid.ofRows
private theorem box12112_11_gram174_run0_eq : (box12112_11_gram172_right.bind (run row12112Orientation.signs 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b172a1949183b263b37293629286b2767683863271329271728386528132)) = box12112_11_gram174_run0 := by decide +kernel

private theorem box12112_11_gram174_run : box12112_11_gram172_right.bind (run row12112Orientation.signs 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b172a1949183b263b37293629286b2767683863271329271728386528132) = box12112_11_gram174_run0 :=
  box12112_11_gram174_run0_eq

def box12112_11_gram174 : Tree 12 := .close 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b172a1949183b263b37293629286b2767683863271329271728386528132
private theorem box12112_11_gram174_checked : box12112_11_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram174_run (by decide +kernel)

def box12112_11_gram172 : Tree 12 := .split 8 0x5032b165506386527532653261326032 2 8 (-147729214248675) box12112_11_gram173 box12112_11_gram174
private theorem box12112_11_gram172_checked : box12112_11_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram172_run box12112_11_gram172_left_eq box12112_11_gram172_right_eq box12112_11_gram173_checked box12112_11_gram174_checked

def box12112_11_gram168 : Tree 12 := .split 12 0x728575327285513275217283726351628652613251322130 3 6 (-22143845714880) box12112_11_gram169 box12112_11_gram172
private theorem box12112_11_gram168_checked : box12112_11_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram168_run box12112_11_gram168_left_eq box12112_11_gram168_right_eq box12112_11_gram169_checked box12112_11_gram172_checked

def box12112_11_gram158 : Tree 12 := .split 0 0x0 2 3 (34052764602475) box12112_11_gram159 box12112_11_gram168
private theorem box12112_11_gram158_checked : box12112_11_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram158_run box12112_11_gram158_left_eq box12112_11_gram158_right_eq box12112_11_gram159_checked box12112_11_gram168_checked

private def box12112_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram157_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_11_gram175_run0 : Option (Grid 12) := box12112_11_gram175_run0Rows.map Grid.ofRows
private theorem box12112_11_gram175_run0_eq : (box12112_11_gram157_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652)) = box12112_11_gram175_run0 := by decide +kernel

private theorem box12112_11_gram175_run : box12112_11_gram157_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652) = box12112_11_gram175_run0 :=
  box12112_11_gram175_run0_eq

private def box12112_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram175_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram175_left : Option (Grid 12) := box12112_11_gram175_leftRows.map Grid.ofRows
private theorem box12112_11_gram175_left_eq : splitChild? row12112Orientation.signs box12112_11_gram175_run0 0 0 2 3 (34052764602475) false = box12112_11_gram175_left := by decide +kernel

private def box12112_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram175_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram175_right : Option (Grid 12) := box12112_11_gram175_rightRows.map Grid.ofRows
private theorem box12112_11_gram175_right_eq : splitChild? row12112Orientation.signs box12112_11_gram175_run0 0 0 2 3 (34052764602475) true = box12112_11_gram175_right := by decide +kernel

private def box12112_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram175_left.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a187a8b5a7b5b873b5637563b832b53275326532b1325132b387538676b3b873b263b83265328132b38753867283b873b26381635163b3725162b832863261322130))).map Grid.toRows)
private def box12112_11_gram176_run0 : Option (Grid 12) := box12112_11_gram176_run0Rows.map Grid.ofRows
private theorem box12112_11_gram176_run0_eq : (box12112_11_gram175_left.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a187a8b5a7b5b873b5637563b832b53275326532b1325132b387538676b3b873b263b83265328132b38753867283b873b26381635163b3725162b832863261322130)) = box12112_11_gram176_run0 := by decide +kernel

private def box12112_11_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram176_run0.bind (run row12112Orientation.signs 5 0x5031502151baa1b8a187))).map Grid.toRows)
private def box12112_11_gram176_run32 : Option (Grid 12) := box12112_11_gram176_run32Rows.map Grid.ofRows
private theorem box12112_11_gram176_run32_eq : (box12112_11_gram176_run0.bind (run row12112Orientation.signs 5 0x5031502151baa1b8a187)) = box12112_11_gram176_run32 := by decide +kernel

private theorem box12112_11_gram176_run : box12112_11_gram175_left.bind (run row12112Orientation.signs 37 0x5031502151baa1b8a187a8b5a7b5b873b5637563b832b53275326532b1325132b387538676b3b873b263b83265328132b38753867283b873b26381635163b3725162b832863261322130) = box12112_11_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x5031502151baa1b8a187a8b5a7b5b873b5637563b832b53275326532b1325132b387538676b3b873b263b83265328132b38753867283b873b26381635163b3725162b832863261322130 box12112_11_gram176_run0_eq (box12112_11_gram176_run32_eq)

def box12112_11_gram176 : Tree 12 := .close 37 0x5031502151baa1b8a187a8b5a7b5b873b5637563b832b53275326532b1325132b387538676b3b873b263b83265328132b38753867283b873b26381635163b3725162b832863261322130
private theorem box12112_11_gram176_checked : box12112_11_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram176_run (by decide +kernel)

private def box12112_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram175_right.bind (run row12112Orientation.signs 18 0xb37276b3b873b263b063b372a05250327283b26350635382b37251626532613260322130))).map Grid.toRows)
private def box12112_11_gram177_run0 : Option (Grid 12) := box12112_11_gram177_run0Rows.map Grid.ofRows
private theorem box12112_11_gram177_run0_eq : (box12112_11_gram175_right.bind (run row12112Orientation.signs 18 0xb37276b3b873b263b063b372a05250327283b26350635382b37251626532613260322130)) = box12112_11_gram177_run0 := by decide +kernel

private theorem box12112_11_gram177_run : box12112_11_gram175_right.bind (run row12112Orientation.signs 18 0xb37276b3b873b263b063b372a05250327283b26350635382b37251626532613260322130) = box12112_11_gram177_run0 :=
  box12112_11_gram177_run0_eq

private def box12112_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram177_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram177_left : Option (Grid 12) := box12112_11_gram177_leftRows.map Grid.ofRows
private theorem box12112_11_gram177_left_eq : splitChild? row12112Orientation.signs box12112_11_gram177_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram177_left := by decide +kernel

private def box12112_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram177_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram177_right : Option (Grid 12) := box12112_11_gram177_rightRows.map Grid.ofRows
private theorem box12112_11_gram177_right_eq : splitChild? row12112Orientation.signs box12112_11_gram177_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram177_right := by decide +kernel

private def box12112_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram177_left.bind (run row12112Orientation.signs 32 0x51bab1a5a152a2b1a150a0b8a8b5b1a5a285b873b5638063b3726532b1325132a150a0b85386a8b5b8738673b563b26372638063b372b832b53265325132b0325032538676b3b263863265326032))).map Grid.toRows)
private def box12112_11_gram178_run0 : Option (Grid 12) := box12112_11_gram178_run0Rows.map Grid.ofRows
private theorem box12112_11_gram178_run0_eq : (box12112_11_gram177_left.bind (run row12112Orientation.signs 32 0x51bab1a5a152a2b1a150a0b8a8b5b1a5a285b873b5638063b3726532b1325132a150a0b85386a8b5b8738673b563b26372638063b372b832b53265325132b0325032538676b3b263863265326032)) = box12112_11_gram178_run0 := by decide +kernel

private def box12112_11_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram178_run0.bind (run row12112Orientation.signs 7 0x51bab1a5a152a2b1a150a0b8a8b5))).map Grid.toRows)
private def box12112_11_gram178_run32 : Option (Grid 12) := box12112_11_gram178_run32Rows.map Grid.ofRows
private theorem box12112_11_gram178_run32_eq : (box12112_11_gram178_run0.bind (run row12112Orientation.signs 7 0x51bab1a5a152a2b1a150a0b8a8b5)) = box12112_11_gram178_run32 := by decide +kernel

private theorem box12112_11_gram178_run : box12112_11_gram177_left.bind (run row12112Orientation.signs 39 0x51bab1a5a152a2b1a150a0b8a8b5b1a5a285b873b5638063b3726532b1325132a150a0b85386a8b5b8738673b563b26372638063b372b832b53265325132b0325032538676b3b263863265326032) = box12112_11_gram178_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51bab1a5a152a2b1a150a0b8a8b5b1a5a285b873b5638063b3726532b1325132a150a0b85386a8b5b8738673b563b26372638063b372b832b53265325132b0325032538676b3b263863265326032 box12112_11_gram178_run0_eq (box12112_11_gram178_run32_eq)

def box12112_11_gram178 : Tree 12 := .close 39 0x51bab1a5a152a2b1a150a0b8a8b5b1a5a285b873b5638063b3726532b1325132a150a0b85386a8b5b8738673b563b26372638063b372b832b53265325132b0325032538676b3b263863265326032
private theorem box12112_11_gram178_checked : box12112_11_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram178_run (by decide +kernel)

private def box12112_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram177_right.bind (run row12112Orientation.signs 17 0xb1a5b563b372a1526532b1325132a2b85386a8b5a2858673b863b563b26386326532))).map Grid.toRows)
private def box12112_11_gram179_run0 : Option (Grid 12) := box12112_11_gram179_run0Rows.map Grid.ofRows
private theorem box12112_11_gram179_run0_eq : (box12112_11_gram177_right.bind (run row12112Orientation.signs 17 0xb1a5b563b372a1526532b1325132a2b85386a8b5a2858673b863b563b26386326532)) = box12112_11_gram179_run0 := by decide +kernel

private theorem box12112_11_gram179_run : box12112_11_gram177_right.bind (run row12112Orientation.signs 17 0xb1a5b563b372a1526532b1325132a2b85386a8b5a2858673b863b563b26386326532) = box12112_11_gram179_run0 :=
  box12112_11_gram179_run0_eq

def box12112_11_gram179 : Tree 12 := .close 17 0xb1a5b563b372a1526532b1325132a2b85386a8b5a2858673b863b563b26386326532
private theorem box12112_11_gram179_checked : box12112_11_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram179_run (by decide +kernel)

def box12112_11_gram177 : Tree 12 := .split 18 0xb37276b3b873b263b063b372a05250327283b26350635382b37251626532613260322130 3 6 (-22143845714880) box12112_11_gram178 box12112_11_gram179
private theorem box12112_11_gram177_checked : box12112_11_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram177_run box12112_11_gram177_left_eq box12112_11_gram177_right_eq box12112_11_gram178_checked box12112_11_gram179_checked

def box12112_11_gram175 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652 2 3 (34052764602475) box12112_11_gram176 box12112_11_gram177
private theorem box12112_11_gram175_checked : box12112_11_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram175_run box12112_11_gram175_left_eq box12112_11_gram175_right_eq box12112_11_gram176_checked box12112_11_gram177_checked

def box12112_11_gram157 : Tree 12 := .split 1 0x6532 2 8 (-136074157382388) box12112_11_gram158 box12112_11_gram175
private theorem box12112_11_gram157_checked : box12112_11_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram157_run box12112_11_gram157_left_eq box12112_11_gram157_right_eq box12112_11_gram158_checked box12112_11_gram175_checked

private def box12112_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram156_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_11_gram180_run0 : Option (Grid 12) := box12112_11_gram180_run0Rows.map Grid.ofRows
private theorem box12112_11_gram180_run0_eq : (box12112_11_gram156_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_11_gram180_run0 := by decide +kernel

private theorem box12112_11_gram180_run : box12112_11_gram156_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_11_gram180_run0 :=
  box12112_11_gram180_run0_eq

private def box12112_11_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram180_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram180_left : Option (Grid 12) := box12112_11_gram180_leftRows.map Grid.ofRows
private theorem box12112_11_gram180_left_eq : splitChild? row12112Orientation.signs box12112_11_gram180_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram180_left := by decide +kernel

private def box12112_11_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram180_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram180_right : Option (Grid 12) := box12112_11_gram180_rightRows.map Grid.ofRows
private theorem box12112_11_gram180_right_eq : splitChild? row12112Orientation.signs box12112_11_gram180_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram180_right := by decide +kernel

private def box12112_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram180_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_11_gram181_run0 : Option (Grid 12) := box12112_11_gram181_run0Rows.map Grid.ofRows
private theorem box12112_11_gram181_run0_eq : (box12112_11_gram180_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_11_gram181_run0 := by decide +kernel

private theorem box12112_11_gram181_run : box12112_11_gram180_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_11_gram181_run0 :=
  box12112_11_gram181_run0_eq

private def box12112_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram181_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram181_left : Option (Grid 12) := box12112_11_gram181_leftRows.map Grid.ofRows
private theorem box12112_11_gram181_left_eq : splitChild? row12112Orientation.signs box12112_11_gram181_run0 0 0 2 3 (34052764602475) false = box12112_11_gram181_left := by decide +kernel

private def box12112_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram181_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram181_right : Option (Grid 12) := box12112_11_gram181_rightRows.map Grid.ofRows
private theorem box12112_11_gram181_right_eq : splitChild? row12112Orientation.signs box12112_11_gram181_run0 0 0 2 3 (34052764602475) true = box12112_11_gram181_right := by decide +kernel

private def box12112_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram181_left.bind (run row12112Orientation.signs 6 0x421076838652653251322130))).map Grid.toRows)
private def box12112_11_gram182_run0 : Option (Grid 12) := box12112_11_gram182_run0Rows.map Grid.ofRows
private theorem box12112_11_gram182_run0_eq : (box12112_11_gram181_left.bind (run row12112Orientation.signs 6 0x421076838652653251322130)) = box12112_11_gram182_run0 := by decide +kernel

private theorem box12112_11_gram182_run : box12112_11_gram181_left.bind (run row12112Orientation.signs 6 0x421076838652653251322130) = box12112_11_gram182_run0 :=
  box12112_11_gram182_run0_eq

private def box12112_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram182_run0 0 0 3 6 (1871769474066) false).map Grid.toRows)
private def box12112_11_gram182_left : Option (Grid 12) := box12112_11_gram182_leftRows.map Grid.ofRows
private theorem box12112_11_gram182_left_eq : splitChild? row12112Orientation.signs box12112_11_gram182_run0 0 0 3 6 (1871769474066) false = box12112_11_gram182_left := by decide +kernel

private def box12112_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram182_run0 0 0 3 6 (1871769474066) true).map Grid.toRows)
private def box12112_11_gram182_right : Option (Grid 12) := box12112_11_gram182_rightRows.map Grid.ofRows
private theorem box12112_11_gram182_right_eq : splitChild? row12112Orientation.signs box12112_11_gram182_run0 0 0 3 6 (1871769474066) true = box12112_11_gram182_right := by decide +kernel

private def box12112_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram182_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b87343b2b372b832b432425154baa3b6b563b263b372b263b163b372b263b3727283b2637263516365326132))).map Grid.toRows)
private def box12112_11_gram183_run0 : Option (Grid 12) := box12112_11_gram183_run0Rows.map Grid.ofRows
private theorem box12112_11_gram183_run0_eq : (box12112_11_gram182_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b87343b2b372b832b432425154baa3b6b563b263b372b263b163b372b263b3727283b2637263516365326132)) = box12112_11_gram183_run0 := by decide +kernel

private def box12112_11_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram183_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132))).map Grid.toRows)
private def box12112_11_gram183_run32 : Option (Grid 12) := box12112_11_gram183_run32Rows.map Grid.ofRows
private theorem box12112_11_gram183_run32_eq : (box12112_11_gram183_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132)) = box12112_11_gram183_run32 := by decide +kernel

private theorem box12112_11_gram183_run : box12112_11_gram182_left.bind (run row12112Orientation.signs 36 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b87343b2b372b832b432425154baa3b6b563b263b372b263b163b372b263b3727283b2637263516365326132) = box12112_11_gram183_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b87343b2b372b832b432425154baa3b6b563b263b372b263b163b372b263b3727283b2637263516365326132 box12112_11_gram183_run0_eq (box12112_11_gram183_run32_eq)

def box12112_11_gram183 : Tree 12 := .close 36 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b5b87343b2b372b832b432425154baa3b6b563b263b372b263b163b372b263b3727283b2637263516365326132
private theorem box12112_11_gram183_checked : box12112_11_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram183_run (by decide +kernel)

private def box12112_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram182_right.bind (run row12112Orientation.signs 31 0xb1a4b432b1324251431054bab372a152b4324031a2b8a8b5b873b563b26343b2b372b832425154bab563b263b163b372b263b3727283b263726376835163))).map Grid.toRows)
private def box12112_11_gram184_run0 : Option (Grid 12) := box12112_11_gram184_run0Rows.map Grid.ofRows
private theorem box12112_11_gram184_run0_eq : (box12112_11_gram182_right.bind (run row12112Orientation.signs 31 0xb1a4b432b1324251431054bab372a152b4324031a2b8a8b5b873b563b26343b2b372b832425154bab563b263b163b372b263b3727283b263726376835163)) = box12112_11_gram184_run0 := by decide +kernel

private theorem box12112_11_gram184_run : box12112_11_gram182_right.bind (run row12112Orientation.signs 31 0xb1a4b432b1324251431054bab372a152b4324031a2b8a8b5b873b563b26343b2b372b832425154bab563b263b163b372b263b3727283b263726376835163) = box12112_11_gram184_run0 :=
  box12112_11_gram184_run0_eq

def box12112_11_gram184 : Tree 12 := .close 31 0xb1a4b432b1324251431054bab372a152b4324031a2b8a8b5b873b563b26343b2b372b832425154bab563b263b163b372b263b3727283b263726376835163
private theorem box12112_11_gram184_checked : box12112_11_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram184_run (by decide +kernel)

def box12112_11_gram182 : Tree 12 := .split 6 0x421076838652653251322130 3 6 (1871769474066) box12112_11_gram183 box12112_11_gram184
private theorem box12112_11_gram182_checked : box12112_11_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram182_run box12112_11_gram182_left_eq box12112_11_gram182_right_eq box12112_11_gram183_checked box12112_11_gram184_checked

private def box12112_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram181_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130))).map Grid.toRows)
private def box12112_11_gram185_run0 : Option (Grid 12) := box12112_11_gram185_run0Rows.map Grid.ofRows
private theorem box12112_11_gram185_run0_eq : (box12112_11_gram181_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130)) = box12112_11_gram185_run0 := by decide +kernel

private theorem box12112_11_gram185_run : box12112_11_gram181_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130) = box12112_11_gram185_run0 :=
  box12112_11_gram185_run0_eq

private def box12112_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram185_run0 0 0 3 6 (1871769474066) false).map Grid.toRows)
private def box12112_11_gram185_left : Option (Grid 12) := box12112_11_gram185_leftRows.map Grid.ofRows
private theorem box12112_11_gram185_left_eq : splitChild? row12112Orientation.signs box12112_11_gram185_run0 0 0 3 6 (1871769474066) false = box12112_11_gram185_left := by decide +kernel

private def box12112_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram185_run0 0 0 3 6 (1871769474066) true).map Grid.toRows)
private def box12112_11_gram185_right : Option (Grid 12) := box12112_11_gram185_rightRows.map Grid.ofRows
private theorem box12112_11_gram185_right_eq : splitChild? row12112Orientation.signs box12112_11_gram185_run0 0 0 3 6 (1871769474066) true = box12112_11_gram185_right := by decide +kernel

private def box12112_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram185_left.bind (run row12112Orientation.signs 7 0xb263936290626532613260329271))).map Grid.toRows)
private def box12112_11_gram186_run0 : Option (Grid 12) := box12112_11_gram186_run0Rows.map Grid.ofRows
private theorem box12112_11_gram186_run0_eq : (box12112_11_gram185_left.bind (run row12112Orientation.signs 7 0xb263936290626532613260329271)) = box12112_11_gram186_run0 := by decide +kernel

private theorem box12112_11_gram186_run : box12112_11_gram185_left.bind (run row12112Orientation.signs 7 0xb263936290626532613260329271) = box12112_11_gram186_run0 :=
  box12112_11_gram186_run0_eq

private def box12112_11_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram186_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram186_left : Option (Grid 12) := box12112_11_gram186_leftRows.map Grid.ofRows
private theorem box12112_11_gram186_left_eq : splitChild? row12112Orientation.signs box12112_11_gram186_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram186_left := by decide +kernel

private def box12112_11_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram186_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram186_right : Option (Grid 12) := box12112_11_gram186_rightRows.map Grid.ofRows
private theorem box12112_11_gram186_right_eq : splitChild? row12112Orientation.signs box12112_11_gram186_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram186_right := by decide +kernel

private def box12112_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram186_left.bind (run row12112Orientation.signs 32 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183b563b263b372b17293629062713286909286b263b37290718690b263b3727032927190717285b263753271327032b3877285a19472839183b863805286328132))).map Grid.toRows)
private def box12112_11_gram187_run0 : Option (Grid 12) := box12112_11_gram187_run0Rows.map Grid.ofRows
private theorem box12112_11_gram187_run0_eq : (box12112_11_gram186_left.bind (run row12112Orientation.signs 32 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183b563b263b372b17293629062713286909286b263b37290718690b263b3727032927190717285b263753271327032b3877285a19472839183b863805286328132)) = box12112_11_gram187_run0 := by decide +kernel

private def box12112_11_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram187_run0.bind (run row12112Orientation.signs 19 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183))).map Grid.toRows)
private def box12112_11_gram187_run32 : Option (Grid 12) := box12112_11_gram187_run32Rows.map Grid.ofRows
private theorem box12112_11_gram187_run32_eq : (box12112_11_gram187_run0.bind (run row12112Orientation.signs 19 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183)) = box12112_11_gram187_run32 := by decide +kernel

private theorem box12112_11_gram187_run : box12112_11_gram186_left.bind (run row12112Orientation.signs 51 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183b563b263b372b17293629062713286909286b263b37290718690b263b3727032927190717285b263753271327032b3877285a19472839183b863805286328132) = box12112_11_gram187_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183b563b263b372b17293629062713286909286b263b37290718690b263b3727032927190717285b263753271327032b3877285a19472839183b863805286328132 box12112_11_gram187_run0_eq (box12112_11_gram187_run32_eq)

def box12112_11_gram187 : Tree 12 := .close 51 0xb1a4b483b873b863b372b172a1527132a2b172b184914391b321869081969086b1a581939183b563b263b372b17293629062713286909286b263b37290718690b263b3727032927190717285b263753271327032b3877285a19472839183b863805286328132
private theorem box12112_11_gram187_checked : box12112_11_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram186_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram187_run (by decide +kernel)

private def box12112_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram186_right.bind (run row12112Orientation.signs 16 0xb1a5b172a152a2b1b1a5b563b263b372b172b263b3727132a194728391838132))).map Grid.toRows)
private def box12112_11_gram188_run0 : Option (Grid 12) := box12112_11_gram188_run0Rows.map Grid.ofRows
private theorem box12112_11_gram188_run0_eq : (box12112_11_gram186_right.bind (run row12112Orientation.signs 16 0xb1a5b172a152a2b1b1a5b563b263b372b172b263b3727132a194728391838132)) = box12112_11_gram188_run0 := by decide +kernel

private theorem box12112_11_gram188_run : box12112_11_gram186_right.bind (run row12112Orientation.signs 16 0xb1a5b172a152a2b1b1a5b563b263b372b172b263b3727132a194728391838132) = box12112_11_gram188_run0 :=
  box12112_11_gram188_run0_eq

def box12112_11_gram188 : Tree 12 := .close 16 0xb1a5b172a152a2b1b1a5b563b263b372b172b263b3727132a194728391838132
private theorem box12112_11_gram188_checked : box12112_11_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram188_run (by decide +kernel)

def box12112_11_gram186 : Tree 12 := .split 7 0xb263936290626532613260329271 2 8 (-147729214248675) box12112_11_gram187 box12112_11_gram188
private theorem box12112_11_gram186_checked : box12112_11_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram186_run box12112_11_gram186_left_eq box12112_11_gram186_right_eq box12112_11_gram187_checked box12112_11_gram188_checked

private def box12112_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram185_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_11_gram189_run0 : Option (Grid 12) := box12112_11_gram189_run0Rows.map Grid.ofRows
private theorem box12112_11_gram189_run0_eq : (box12112_11_gram185_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_11_gram189_run0 := by decide +kernel

private theorem box12112_11_gram189_run : box12112_11_gram185_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_11_gram189_run0 :=
  box12112_11_gram189_run0_eq

private def box12112_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram189_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram189_left : Option (Grid 12) := box12112_11_gram189_leftRows.map Grid.ofRows
private theorem box12112_11_gram189_left_eq : splitChild? row12112Orientation.signs box12112_11_gram189_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram189_left := by decide +kernel

private def box12112_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram189_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram189_right : Option (Grid 12) := box12112_11_gram189_rightRows.map Grid.ofRows
private theorem box12112_11_gram189_right_eq : splitChild? row12112Orientation.signs box12112_11_gram189_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram189_right := by decide +kernel

private def box12112_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram189_left.bind (run row12112Orientation.signs 20 0xa042a2b142b1b4514251a051b531b2315031b321532154ba51bab1a5a1949183b563b372b1328132))).map Grid.toRows)
private def box12112_11_gram190_run0 : Option (Grid 12) := box12112_11_gram190_run0Rows.map Grid.ofRows
private theorem box12112_11_gram190_run0_eq : (box12112_11_gram189_left.bind (run row12112Orientation.signs 20 0xa042a2b142b1b4514251a051b531b2315031b321532154ba51bab1a5a1949183b563b372b1328132)) = box12112_11_gram190_run0 := by decide +kernel

private theorem box12112_11_gram190_run : box12112_11_gram189_left.bind (run row12112Orientation.signs 20 0xa042a2b142b1b4514251a051b531b2315031b321532154ba51bab1a5a1949183b563b372b1328132) = box12112_11_gram190_run0 :=
  box12112_11_gram190_run0_eq

def box12112_11_gram190 : Tree 12 := .close 20 0xa042a2b142b1b4514251a051b531b2315031b321532154ba51bab1a5a1949183b563b372b1328132
private theorem box12112_11_gram190_checked : box12112_11_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram190_run (by decide +kernel)

private def box12112_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram189_right.bind (run row12112Orientation.signs 14 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b1328132))).map Grid.toRows)
private def box12112_11_gram191_run0 : Option (Grid 12) := box12112_11_gram191_run0Rows.map Grid.ofRows
private theorem box12112_11_gram191_run0_eq : (box12112_11_gram189_right.bind (run row12112Orientation.signs 14 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b1328132)) = box12112_11_gram191_run0 := by decide +kernel

private theorem box12112_11_gram191_run : box12112_11_gram189_right.bind (run row12112Orientation.signs 14 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b1328132) = box12112_11_gram191_run0 :=
  box12112_11_gram191_run0_eq

def box12112_11_gram191 : Tree 12 := .close 14 0xb1a5b563b372b172a1527132a2b1b1a5a19472839183b563b1328132
private theorem box12112_11_gram191_checked : box12112_11_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram191_run (by decide +kernel)

def box12112_11_gram189 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-147729214248675) box12112_11_gram190 box12112_11_gram191
private theorem box12112_11_gram189_checked : box12112_11_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram189_run box12112_11_gram189_left_eq box12112_11_gram189_right_eq box12112_11_gram190_checked box12112_11_gram191_checked

def box12112_11_gram185 : Tree 12 := .split 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130 3 6 (1871769474066) box12112_11_gram186 box12112_11_gram189
private theorem box12112_11_gram185_checked : box12112_11_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram185_run box12112_11_gram185_left_eq box12112_11_gram185_right_eq box12112_11_gram186_checked box12112_11_gram189_checked

def box12112_11_gram181 : Tree 12 := .split 1 0xa285 2 3 (34052764602475) box12112_11_gram182 box12112_11_gram185
private theorem box12112_11_gram181_checked : box12112_11_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram181_run box12112_11_gram181_left_eq box12112_11_gram181_right_eq box12112_11_gram182_checked box12112_11_gram185_checked

private def box12112_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram180_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b832b387b873b263b387b8326532b873b263b3725386b173b263b372b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_11_gram192_run0 : Option (Grid 12) := box12112_11_gram192_run0Rows.map Grid.ofRows
private theorem box12112_11_gram192_run0_eq : (box12112_11_gram180_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b832b387b873b263b387b8326532b873b263b3725386b173b263b372b2767683728372638163863276838652)) = box12112_11_gram192_run0 := by decide +kernel

private def box12112_11_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram192_run0.bind (run row12112Orientation.signs 7 0xa2b8b387a8b5b873b563b263b832))).map Grid.toRows)
private def box12112_11_gram192_run32 : Option (Grid 12) := box12112_11_gram192_run32Rows.map Grid.ofRows
private theorem box12112_11_gram192_run32_eq : (box12112_11_gram192_run0.bind (run row12112Orientation.signs 7 0xa2b8b387a8b5b873b563b263b832)) = box12112_11_gram192_run32 := by decide +kernel

private theorem box12112_11_gram192_run : box12112_11_gram180_right.bind (run row12112Orientation.signs 39 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b832b387b873b263b387b8326532b873b263b3725386b173b263b372b2767683728372638163863276838652) = box12112_11_gram192_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b832b387b873b263b387b8326532b873b263b3725386b173b263b372b2767683728372638163863276838652 box12112_11_gram192_run0_eq (box12112_11_gram192_run32_eq)

private def box12112_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram192_run32 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram192_left : Option (Grid 12) := box12112_11_gram192_leftRows.map Grid.ofRows
private theorem box12112_11_gram192_left_eq : splitChild? row12112Orientation.signs box12112_11_gram192_run32 0 0 2 3 (34052764602475) false = box12112_11_gram192_left := by decide +kernel

private def box12112_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram192_run32 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram192_right : Option (Grid 12) := box12112_11_gram192_rightRows.map Grid.ofRows
private theorem box12112_11_gram192_right_eq : splitChild? row12112Orientation.signs box12112_11_gram192_run32 0 0 2 3 (34052764602475) true = box12112_11_gram192_right := by decide +kernel

private def box12112_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram192_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b1a5b873b5635163a152b832a63286326532b1328132613251322130))).map Grid.toRows)
private def box12112_11_gram193_run0 : Option (Grid 12) := box12112_11_gram193_run0Rows.map Grid.ofRows
private theorem box12112_11_gram193_run0_eq : (box12112_11_gram192_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b1a5b873b5635163a152b832a63286326532b1328132613251322130)) = box12112_11_gram193_run0 := by decide +kernel

private theorem box12112_11_gram193_run : box12112_11_gram192_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b1a5b873b5635163a152b832a63286326532b1328132613251322130) = box12112_11_gram193_run0 :=
  box12112_11_gram193_run0_eq

def box12112_11_gram193 : Tree 12 := .close 18 0x51baa1b8a186a8b5b1a5b873b5635163a152b832a63286326532b1328132613251322130
private theorem box12112_11_gram193_checked : box12112_11_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram193_run (by decide +kernel)

private def box12112_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram192_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_11_gram194_run0 : Option (Grid 12) := box12112_11_gram194_run0Rows.map Grid.ofRows
private theorem box12112_11_gram194_run0_eq : (box12112_11_gram192_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_11_gram194_run0 := by decide +kernel

private theorem box12112_11_gram194_run : box12112_11_gram192_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_11_gram194_run0 :=
  box12112_11_gram194_run0_eq

def box12112_11_gram194 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_11_gram194_checked : box12112_11_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram194_run (by decide +kernel)

def box12112_11_gram192 : Tree 12 := .split 39 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b832b387b873b263b387b8326532b873b263b3725386b173b263b372b2767683728372638163863276838652 2 3 (34052764602475) box12112_11_gram193 box12112_11_gram194
private theorem box12112_11_gram192_checked : box12112_11_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram192_run box12112_11_gram192_left_eq box12112_11_gram192_right_eq box12112_11_gram193_checked box12112_11_gram194_checked

def box12112_11_gram180 : Tree 12 := .split 4 0x5163516265326132 2 8 (-136074157382388) box12112_11_gram181 box12112_11_gram192
private theorem box12112_11_gram180_checked : box12112_11_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram180_run box12112_11_gram180_left_eq box12112_11_gram180_right_eq box12112_11_gram181_checked box12112_11_gram192_checked

def box12112_11_gram156 : Tree 12 := .split 1 0x2130 3 6 (-10136038120407) box12112_11_gram157 box12112_11_gram180
theorem box12112_11_gram156_checked : box12112_11_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram156_run box12112_11_gram156_left_eq box12112_11_gram156_right_eq box12112_11_gram157_checked box12112_11_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
