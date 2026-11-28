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
private def box12112_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram151_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_9_gram152_run0 : Option (Grid 12) := box12112_9_gram152_run0Rows.map Grid.ofRows
private theorem box12112_9_gram152_run0_eq : (box12112_9_gram151_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_9_gram152_run0 := by decide +kernel

private theorem box12112_9_gram152_run : box12112_9_gram151_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_9_gram152_run0 :=
  box12112_9_gram152_run0_eq

private def box12112_9_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram152_run0 0 0 3 6 (-11003575320874) false).map Grid.toRows)
private def box12112_9_gram152_left : Option (Grid 12) := box12112_9_gram152_leftRows.map Grid.ofRows
private theorem box12112_9_gram152_left_eq : splitChild? row12112Orientation.signs box12112_9_gram152_run0 0 0 3 6 (-11003575320874) false = box12112_9_gram152_left := by decide +kernel

private def box12112_9_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram152_run0 0 0 3 6 (-11003575320874) true).map Grid.toRows)
private def box12112_9_gram152_right : Option (Grid 12) := box12112_9_gram152_rightRows.map Grid.ofRows
private theorem box12112_9_gram152_right_eq : splitChild? row12112Orientation.signs box12112_9_gram152_run0 0 0 3 6 (-11003575320874) true = box12112_9_gram152_right := by decide +kernel

private def box12112_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram152_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_9_gram153_run0 : Option (Grid 12) := box12112_9_gram153_run0Rows.map Grid.ofRows
private theorem box12112_9_gram153_run0_eq : (box12112_9_gram152_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_9_gram153_run0 := by decide +kernel

private theorem box12112_9_gram153_run : box12112_9_gram152_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_9_gram153_run0 :=
  box12112_9_gram153_run0_eq

private def box12112_9_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram153_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram153_left : Option (Grid 12) := box12112_9_gram153_leftRows.map Grid.ofRows
private theorem box12112_9_gram153_left_eq : splitChild? row12112Orientation.signs box12112_9_gram153_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram153_left := by decide +kernel

private def box12112_9_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram153_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram153_right : Option (Grid 12) := box12112_9_gram153_rightRows.map Grid.ofRows
private theorem box12112_9_gram153_right_eq : splitChild? row12112Orientation.signs box12112_9_gram153_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram153_right := by decide +kernel

private theorem box12112_9_gram154_run : box12112_9_gram153_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram153_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram153_left

private def box12112_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram153_left 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram154_left : Option (Grid 12) := box12112_9_gram154_leftRows.map Grid.ofRows
private theorem box12112_9_gram154_left_eq : splitChild? row12112Orientation.signs box12112_9_gram153_left 0 0 2 3 (33229218687929) false = box12112_9_gram154_left := by decide +kernel

private def box12112_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram153_left 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram154_right : Option (Grid 12) := box12112_9_gram154_rightRows.map Grid.ofRows
private theorem box12112_9_gram154_right_eq : splitChild? row12112Orientation.signs box12112_9_gram153_left 0 0 2 3 (33229218687929) true = box12112_9_gram154_right := by decide +kernel

private def box12112_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram154_left.bind (run row12112Orientation.signs 11 0x72837263768386325132421051628652653261322130))).map Grid.toRows)
private def box12112_9_gram155_run0 : Option (Grid 12) := box12112_9_gram155_run0Rows.map Grid.ofRows
private theorem box12112_9_gram155_run0_eq : (box12112_9_gram154_left.bind (run row12112Orientation.signs 11 0x72837263768386325132421051628652653261322130)) = box12112_9_gram155_run0 := by decide +kernel

private theorem box12112_9_gram155_run : box12112_9_gram154_left.bind (run row12112Orientation.signs 11 0x72837263768386325132421051628652653261322130) = box12112_9_gram155_run0 :=
  box12112_9_gram155_run0_eq

private def box12112_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram155_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram155_left : Option (Grid 12) := box12112_9_gram155_leftRows.map Grid.ofRows
private theorem box12112_9_gram155_left_eq : splitChild? row12112Orientation.signs box12112_9_gram155_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram155_left := by decide +kernel

private def box12112_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram155_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram155_right : Option (Grid 12) := box12112_9_gram155_rightRows.map Grid.ofRows
private theorem box12112_9_gram155_right_eq : splitChild? row12112Orientation.signs box12112_9_gram155_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram155_right := by decide +kernel

private def box12112_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram155_left.bind (run row12112Orientation.signs 6 0xb263b372b276b16576838163))).map Grid.toRows)
private def box12112_9_gram156_run0 : Option (Grid 12) := box12112_9_gram156_run0Rows.map Grid.ofRows
private theorem box12112_9_gram156_run0_eq : (box12112_9_gram155_left.bind (run row12112Orientation.signs 6 0xb263b372b276b16576838163)) = box12112_9_gram156_run0 := by decide +kernel

private theorem box12112_9_gram156_run : box12112_9_gram155_left.bind (run row12112Orientation.signs 6 0xb263b372b276b16576838163) = box12112_9_gram156_run0 :=
  box12112_9_gram156_run0_eq

private def box12112_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram156_run0 0 0 2 8 (-147137857037961) false).map Grid.toRows)
private def box12112_9_gram156_left : Option (Grid 12) := box12112_9_gram156_leftRows.map Grid.ofRows
private theorem box12112_9_gram156_left_eq : splitChild? row12112Orientation.signs box12112_9_gram156_run0 0 0 2 8 (-147137857037961) false = box12112_9_gram156_left := by decide +kernel

private def box12112_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram156_run0 0 0 2 8 (-147137857037961) true).map Grid.toRows)
private def box12112_9_gram156_right : Option (Grid 12) := box12112_9_gram156_rightRows.map Grid.ofRows
private theorem box12112_9_gram156_right_eq : splitChild? row12112Orientation.signs box12112_9_gram156_run0 0 0 2 8 (-147137857037961) true = box12112_9_gram156_right := by decide +kernel

private def box12112_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram156_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727283))).map Grid.toRows)
private def box12112_9_gram157_run0 : Option (Grid 12) := box12112_9_gram157_run0Rows.map Grid.ofRows
private theorem box12112_9_gram157_run0_eq : (box12112_9_gram156_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727283)) = box12112_9_gram157_run0 := by decide +kernel

private theorem box12112_9_gram157_run : box12112_9_gram156_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727283) = box12112_9_gram157_run0 :=
  box12112_9_gram157_run0_eq

private def box12112_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram157_run0 0 0 2 3 (25836611664206) false).map Grid.toRows)
private def box12112_9_gram157_left : Option (Grid 12) := box12112_9_gram157_leftRows.map Grid.ofRows
private theorem box12112_9_gram157_left_eq : splitChild? row12112Orientation.signs box12112_9_gram157_run0 0 0 2 3 (25836611664206) false = box12112_9_gram157_left := by decide +kernel

private def box12112_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram157_run0 0 0 2 3 (25836611664206) true).map Grid.toRows)
private def box12112_9_gram157_right : Option (Grid 12) := box12112_9_gram157_rightRows.map Grid.ofRows
private theorem box12112_9_gram157_right_eq : splitChild? row12112Orientation.signs box12112_9_gram157_run0 0 0 2 3 (25836611664206) true = box12112_9_gram157_right := by decide +kernel

private def box12112_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram157_left.bind (run row12112Orientation.signs 25 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532613292712130))).map Grid.toRows)
private def box12112_9_gram158_run0 : Option (Grid 12) := box12112_9_gram158_run0Rows.map Grid.ofRows
private theorem box12112_9_gram158_run0_eq : (box12112_9_gram157_left.bind (run row12112Orientation.signs 25 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532613292712130)) = box12112_9_gram158_run0 := by decide +kernel

private theorem box12112_9_gram158_run : box12112_9_gram157_left.bind (run row12112Orientation.signs 25 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532613292712130) = box12112_9_gram158_run0 :=
  box12112_9_gram158_run0_eq

def box12112_9_gram158 : Tree 12 := .close 25 0xb194b983b37291729362b832b432b1324251421054ba928692837283b563b26351635382b372936286326532613292712130
private theorem box12112_9_gram158_checked : box12112_9_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram158_run (by decide +kernel)

private def box12112_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram157_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_9_gram159_run0 : Option (Grid 12) := box12112_9_gram159_run0Rows.map Grid.ofRows
private theorem box12112_9_gram159_run0_eq : (box12112_9_gram157_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_9_gram159_run0 := by decide +kernel

private theorem box12112_9_gram159_run : box12112_9_gram157_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_9_gram159_run0 :=
  box12112_9_gram159_run0_eq

def box12112_9_gram159 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_9_gram159_checked : box12112_9_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram159_run (by decide +kernel)

def box12112_9_gram157 : Tree 12 := .split 5 0xb263b372b263b3727283 2 3 (25836611664206) box12112_9_gram158 box12112_9_gram159
private theorem box12112_9_gram157_checked : box12112_9_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram157_run box12112_9_gram157_left_eq box12112_9_gram157_right_eq box12112_9_gram158_checked box12112_9_gram159_checked

private def box12112_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram156_right.bind (run row12112Orientation.signs 23 0x51baa1b8b1a55163a182b832b532b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132))).map Grid.toRows)
private def box12112_9_gram160_run0 : Option (Grid 12) := box12112_9_gram160_run0Rows.map Grid.ofRows
private theorem box12112_9_gram160_run0_eq : (box12112_9_gram156_right.bind (run row12112Orientation.signs 23 0x51baa1b8b1a55163a182b832b532b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132)) = box12112_9_gram160_run0 := by decide +kernel

private theorem box12112_9_gram160_run : box12112_9_gram156_right.bind (run row12112Orientation.signs 23 0x51baa1b8b1a55163a182b832b532b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132) = box12112_9_gram160_run0 :=
  box12112_9_gram160_run0_eq

def box12112_9_gram160 : Tree 12 := .close 23 0x51baa1b8b1a55163a182b832b532b1325132a2b8a8b5b873b563b263b372b8326532a2857283b2635382b3728132
private theorem box12112_9_gram160_checked : box12112_9_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram160_run (by decide +kernel)

def box12112_9_gram156 : Tree 12 := .split 6 0xb263b372b276b16576838163 2 8 (-147137857037961) box12112_9_gram157 box12112_9_gram160
private theorem box12112_9_gram156_checked : box12112_9_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram156_run box12112_9_gram156_left_eq box12112_9_gram156_right_eq box12112_9_gram157_checked box12112_9_gram160_checked

private def box12112_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram155_right.bind (run row12112Orientation.signs 32 0xb1a4a154b45343b2431054bab432b13242514031431054bab432403143b2b372425154bab2637263b372b53276b3b263b372b263b163b372b263b372b2767683516386326132))).map Grid.toRows)
private def box12112_9_gram161_run0 : Option (Grid 12) := box12112_9_gram161_run0Rows.map Grid.ofRows
private theorem box12112_9_gram161_run0_eq : (box12112_9_gram155_right.bind (run row12112Orientation.signs 32 0xb1a4a154b45343b2431054bab432b13242514031431054bab432403143b2b372425154bab2637263b372b53276b3b263b372b263b163b372b263b372b2767683516386326132)) = box12112_9_gram161_run0 := by decide +kernel

private def box12112_9_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram161_run0.bind (run row12112Orientation.signs 3 0xb1a4a154b453))).map Grid.toRows)
private def box12112_9_gram161_run32 : Option (Grid 12) := box12112_9_gram161_run32Rows.map Grid.ofRows
private theorem box12112_9_gram161_run32_eq : (box12112_9_gram161_run0.bind (run row12112Orientation.signs 3 0xb1a4a154b453)) = box12112_9_gram161_run32 := by decide +kernel

private theorem box12112_9_gram161_run : box12112_9_gram155_right.bind (run row12112Orientation.signs 35 0xb1a4a154b45343b2431054bab432b13242514031431054bab432403143b2b372425154bab2637263b372b53276b3b263b372b263b163b372b263b372b2767683516386326132) = box12112_9_gram161_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a154b45343b2431054bab432b13242514031431054bab432403143b2b372425154bab2637263b372b53276b3b263b372b263b163b372b263b372b2767683516386326132 box12112_9_gram161_run0_eq (box12112_9_gram161_run32_eq)

def box12112_9_gram161 : Tree 12 := .close 35 0xb1a4a154b45343b2431054bab432b13242514031431054bab432403143b2b372425154bab2637263b372b53276b3b263b372b263b163b372b263b372b2767683516386326132
private theorem box12112_9_gram161_checked : box12112_9_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram161_run (by decide +kernel)

def box12112_9_gram155 : Tree 12 := .split 11 0x72837263768386325132421051628652653261322130 3 6 (-23039055209433) box12112_9_gram156 box12112_9_gram161
private theorem box12112_9_gram155_checked : box12112_9_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram155_run box12112_9_gram155_left_eq box12112_9_gram155_right_eq box12112_9_gram156_checked box12112_9_gram161_checked

private def box12112_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram154_right.bind (run row12112Orientation.signs 17 0x72857532728575327285503275217283726350635162865265326132513260322130))).map Grid.toRows)
private def box12112_9_gram162_run0 : Option (Grid 12) := box12112_9_gram162_run0Rows.map Grid.ofRows
private theorem box12112_9_gram162_run0_eq : (box12112_9_gram154_right.bind (run row12112Orientation.signs 17 0x72857532728575327285503275217283726350635162865265326132513260322130)) = box12112_9_gram162_run0 := by decide +kernel

private theorem box12112_9_gram162_run : box12112_9_gram154_right.bind (run row12112Orientation.signs 17 0x72857532728575327285503275217283726350635162865265326132513260322130) = box12112_9_gram162_run0 :=
  box12112_9_gram162_run0_eq

private def box12112_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram162_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram162_left : Option (Grid 12) := box12112_9_gram162_leftRows.map Grid.ofRows
private theorem box12112_9_gram162_left_eq : splitChild? row12112Orientation.signs box12112_9_gram162_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram162_left := by decide +kernel

private def box12112_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram162_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram162_right : Option (Grid 12) := box12112_9_gram162_rightRows.map Grid.ofRows
private theorem box12112_9_gram162_right_eq : splitChild? row12112Orientation.signs box12112_9_gram162_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram162_right := by decide +kernel

private def box12112_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram162_left.bind (run row12112Orientation.signs 6 0x936290627132613260329271))).map Grid.toRows)
private def box12112_9_gram163_run0 : Option (Grid 12) := box12112_9_gram163_run0Rows.map Grid.ofRows
private theorem box12112_9_gram163_run0_eq : (box12112_9_gram162_left.bind (run row12112Orientation.signs 6 0x936290627132613260329271)) = box12112_9_gram163_run0 := by decide +kernel

private theorem box12112_9_gram163_run : box12112_9_gram162_left.bind (run row12112Orientation.signs 6 0x936290627132613260329271) = box12112_9_gram163_run0 :=
  box12112_9_gram163_run0_eq

private def box12112_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram163_run0 0 0 2 8 (-147137857037961) false).map Grid.toRows)
private def box12112_9_gram163_left : Option (Grid 12) := box12112_9_gram163_leftRows.map Grid.ofRows
private theorem box12112_9_gram163_left_eq : splitChild? row12112Orientation.signs box12112_9_gram163_run0 0 0 2 8 (-147137857037961) false = box12112_9_gram163_left := by decide +kernel

private def box12112_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram163_run0 0 0 2 8 (-147137857037961) true).map Grid.toRows)
private def box12112_9_gram163_right : Option (Grid 12) := box12112_9_gram163_rightRows.map Grid.ofRows
private theorem box12112_9_gram163_right_eq : splitChild? row12112Orientation.signs box12112_9_gram163_run0 0 0 2 8 (-147137857037961) true = box12112_9_gram163_right := by decide +kernel

private def box12112_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram163_left.bind (run row12112Orientation.signs 21 0x619464838692849143919271819692867285918381638692936275327132927192867283918386328132))).map Grid.toRows)
private def box12112_9_gram164_run0 : Option (Grid 12) := box12112_9_gram164_run0Rows.map Grid.ofRows
private theorem box12112_9_gram164_run0_eq : (box12112_9_gram163_left.bind (run row12112Orientation.signs 21 0x619464838692849143919271819692867285918381638692936275327132927192867283918386328132)) = box12112_9_gram164_run0 := by decide +kernel

private theorem box12112_9_gram164_run : box12112_9_gram163_left.bind (run row12112Orientation.signs 21 0x619464838692849143919271819692867285918381638692936275327132927192867283918386328132) = box12112_9_gram164_run0 :=
  box12112_9_gram164_run0_eq

def box12112_9_gram164 : Tree 12 := .close 21 0x619464838692849143919271819692867285918381638692936275327132927192867283918386328132
private theorem box12112_9_gram164_checked : box12112_9_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram164_run (by decide +kernel)

private def box12112_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram163_right.bind (run row12112Orientation.signs 32 0x621061b7b1a57683b5636582b372b172869090869065a194b2639582b3729172927190719286b276b165768380638632653271325132703272839183508286528132))).map Grid.toRows)
private def box12112_9_gram165_run0 : Option (Grid 12) := box12112_9_gram165_run0Rows.map Grid.ofRows
private theorem box12112_9_gram165_run0_eq : (box12112_9_gram163_right.bind (run row12112Orientation.signs 32 0x621061b7b1a57683b5636582b372b172869090869065a194b2639582b3729172927190719286b276b165768380638632653271325132703272839183508286528132)) = box12112_9_gram165_run0 := by decide +kernel

private def box12112_9_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram165_run0.bind (run row12112Orientation.signs 1 0x6210))).map Grid.toRows)
private def box12112_9_gram165_run32 : Option (Grid 12) := box12112_9_gram165_run32Rows.map Grid.ofRows
private theorem box12112_9_gram165_run32_eq : (box12112_9_gram165_run0.bind (run row12112Orientation.signs 1 0x6210)) = box12112_9_gram165_run32 := by decide +kernel

private theorem box12112_9_gram165_run : box12112_9_gram163_right.bind (run row12112Orientation.signs 33 0x621061b7b1a57683b5636582b372b172869090869065a194b2639582b3729172927190719286b276b165768380638632653271325132703272839183508286528132) = box12112_9_gram165_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x621061b7b1a57683b5636582b372b172869090869065a194b2639582b3729172927190719286b276b165768380638632653271325132703272839183508286528132 box12112_9_gram165_run0_eq (box12112_9_gram165_run32_eq)

def box12112_9_gram165 : Tree 12 := .close 33 0x621061b7b1a57683b5636582b372b172869090869065a194b2639582b3729172927190719286b276b165768380638632653271325132703272839183508286528132
private theorem box12112_9_gram165_checked : box12112_9_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram165_run (by decide +kernel)

def box12112_9_gram163 : Tree 12 := .split 6 0x936290627132613260329271 2 8 (-147137857037961) box12112_9_gram164 box12112_9_gram165
private theorem box12112_9_gram163_checked : box12112_9_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram163_run box12112_9_gram163_left_eq box12112_9_gram163_right_eq box12112_9_gram164_checked box12112_9_gram165_checked

private def box12112_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram162_right.bind (run row12112Orientation.signs 5 0x86527532653261326032))).map Grid.toRows)
private def box12112_9_gram166_run0 : Option (Grid 12) := box12112_9_gram166_run0Rows.map Grid.ofRows
private theorem box12112_9_gram166_run0_eq : (box12112_9_gram162_right.bind (run row12112Orientation.signs 5 0x86527532653261326032)) = box12112_9_gram166_run0 := by decide +kernel

private theorem box12112_9_gram166_run : box12112_9_gram162_right.bind (run row12112Orientation.signs 5 0x86527532653261326032) = box12112_9_gram166_run0 :=
  box12112_9_gram166_run0_eq

private def box12112_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram166_run0 0 0 2 8 (-147137857037961) false).map Grid.toRows)
private def box12112_9_gram166_left : Option (Grid 12) := box12112_9_gram166_leftRows.map Grid.ofRows
private theorem box12112_9_gram166_left_eq : splitChild? row12112Orientation.signs box12112_9_gram166_run0 0 0 2 8 (-147137857037961) false = box12112_9_gram166_left := by decide +kernel

private def box12112_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram166_run0 0 0 2 8 (-147137857037961) true).map Grid.toRows)
private def box12112_9_gram166_right : Option (Grid 12) := box12112_9_gram166_rightRows.map Grid.ofRows
private theorem box12112_9_gram166_right_eq : splitChild? row12112Orientation.signs box12112_9_gram166_run0 0 0 2 8 (-147137857037961) true = box12112_9_gram166_right := by decide +kernel

private def box12112_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram166_left.bind (run row12112Orientation.signs 32 0x98628641849061988196928690868163907140318690906595827132703284914391927190717285906581939183936275327132703292719286728572835082805286328132))).map Grid.toRows)
private def box12112_9_gram167_run0 : Option (Grid 12) := box12112_9_gram167_run0Rows.map Grid.ofRows
private theorem box12112_9_gram167_run0_eq : (box12112_9_gram166_left.bind (run row12112Orientation.signs 32 0x98628641849061988196928690868163907140318690906595827132703284914391927190717285906581939183936275327132703292719286728572835082805286328132)) = box12112_9_gram167_run0 := by decide +kernel

private def box12112_9_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram167_run0.bind (run row12112Orientation.signs 3 0x986286418490))).map Grid.toRows)
private def box12112_9_gram167_run32 : Option (Grid 12) := box12112_9_gram167_run32Rows.map Grid.ofRows
private theorem box12112_9_gram167_run32_eq : (box12112_9_gram167_run0.bind (run row12112Orientation.signs 3 0x986286418490)) = box12112_9_gram167_run32 := by decide +kernel

private theorem box12112_9_gram167_run : box12112_9_gram166_left.bind (run row12112Orientation.signs 35 0x98628641849061988196928690868163907140318690906595827132703284914391927190717285906581939183936275327132703292719286728572835082805286328132) = box12112_9_gram167_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x98628641849061988196928690868163907140318690906595827132703284914391927190717285906581939183936275327132703292719286728572835082805286328132 box12112_9_gram167_run0_eq (box12112_9_gram167_run32_eq)

def box12112_9_gram167 : Tree 12 := .close 35 0x98628641849061988196928690868163907140318690906595827132703284914391927190717285906581939183936275327132703292719286728572835082805286328132
private theorem box12112_9_gram167_checked : box12112_9_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram166_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram167_run (by decide +kernel)

private def box12112_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram166_right.bind (run row12112Orientation.signs 25 0xb1a5b563b372b172713272b1b1a5a1949183b563b263b372936292719286b276b16576838632713251327283538286528132))).map Grid.toRows)
private def box12112_9_gram168_run0 : Option (Grid 12) := box12112_9_gram168_run0Rows.map Grid.ofRows
private theorem box12112_9_gram168_run0_eq : (box12112_9_gram166_right.bind (run row12112Orientation.signs 25 0xb1a5b563b372b172713272b1b1a5a1949183b563b263b372936292719286b276b16576838632713251327283538286528132)) = box12112_9_gram168_run0 := by decide +kernel

private theorem box12112_9_gram168_run : box12112_9_gram166_right.bind (run row12112Orientation.signs 25 0xb1a5b563b372b172713272b1b1a5a1949183b563b263b372936292719286b276b16576838632713251327283538286528132) = box12112_9_gram168_run0 :=
  box12112_9_gram168_run0_eq

def box12112_9_gram168 : Tree 12 := .close 25 0xb1a5b563b372b172713272b1b1a5a1949183b563b263b372936292719286b276b16576838632713251327283538286528132
private theorem box12112_9_gram168_checked : box12112_9_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram166_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram168_run (by decide +kernel)

def box12112_9_gram166 : Tree 12 := .split 5 0x86527532653261326032 2 8 (-147137857037961) box12112_9_gram167 box12112_9_gram168
private theorem box12112_9_gram166_checked : box12112_9_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram166_run box12112_9_gram166_left_eq box12112_9_gram166_right_eq box12112_9_gram167_checked box12112_9_gram168_checked

def box12112_9_gram162 : Tree 12 := .split 17 0x72857532728575327285503275217283726350635162865265326132513260322130 3 6 (-23039055209433) box12112_9_gram163 box12112_9_gram166
private theorem box12112_9_gram162_checked : box12112_9_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram162_run box12112_9_gram162_left_eq box12112_9_gram162_right_eq box12112_9_gram163_checked box12112_9_gram166_checked

def box12112_9_gram154 : Tree 12 := .split 0 0x0 2 3 (33229218687929) box12112_9_gram155 box12112_9_gram162
private theorem box12112_9_gram154_checked : box12112_9_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram153_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram154_run box12112_9_gram154_left_eq box12112_9_gram154_right_eq box12112_9_gram155_checked box12112_9_gram162_checked

private def box12112_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram153_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b173b263b372b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_9_gram169_run0 : Option (Grid 12) := box12112_9_gram169_run0Rows.map Grid.ofRows
private theorem box12112_9_gram169_run0_eq : (box12112_9_gram153_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b173b263b372b263b372b276768372837263863276838652)) = box12112_9_gram169_run0 := by decide +kernel

private theorem box12112_9_gram169_run : box12112_9_gram153_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b173b263b372b263b372b276768372837263863276838652) = box12112_9_gram169_run0 :=
  box12112_9_gram169_run0_eq

private def box12112_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram169_run0 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram169_left : Option (Grid 12) := box12112_9_gram169_leftRows.map Grid.ofRows
private theorem box12112_9_gram169_left_eq : splitChild? row12112Orientation.signs box12112_9_gram169_run0 0 0 2 3 (33229218687929) false = box12112_9_gram169_left := by decide +kernel

private def box12112_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram169_run0 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram169_right : Option (Grid 12) := box12112_9_gram169_rightRows.map Grid.ofRows
private theorem box12112_9_gram169_right_eq : splitChild? row12112Orientation.signs box12112_9_gram169_run0 0 0 2 3 (33229218687929) true = box12112_9_gram169_right := by decide +kernel

private def box12112_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram169_left.bind (run row12112Orientation.signs 31 0x51baa1b8a187a8b5a7b5b873b5327532b132b3875386b873b2635163b832653281325132b38753867283b873b26381635163b3725162b832863261322130))).map Grid.toRows)
private def box12112_9_gram170_run0 : Option (Grid 12) := box12112_9_gram170_run0Rows.map Grid.ofRows
private theorem box12112_9_gram170_run0_eq : (box12112_9_gram169_left.bind (run row12112Orientation.signs 31 0x51baa1b8a187a8b5a7b5b873b5327532b132b3875386b873b2635163b832653281325132b38753867283b873b26381635163b3725162b832863261322130)) = box12112_9_gram170_run0 := by decide +kernel

private theorem box12112_9_gram170_run : box12112_9_gram169_left.bind (run row12112Orientation.signs 31 0x51baa1b8a187a8b5a7b5b873b5327532b132b3875386b873b2635163b832653281325132b38753867283b873b26381635163b3725162b832863261322130) = box12112_9_gram170_run0 :=
  box12112_9_gram170_run0_eq

def box12112_9_gram170 : Tree 12 := .close 31 0x51baa1b8a187a8b5a7b5b873b5327532b132b3875386b873b2635163b832653281325132b38753867283b873b26381635163b3725162b832863261322130
private theorem box12112_9_gram170_checked : box12112_9_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram170_run (by decide +kernel)

private def box12112_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram169_right.bind (run row12112Orientation.signs 13 0xa285b873b372b832b263b3728132728381635382516261322130))).map Grid.toRows)
private def box12112_9_gram171_run0 : Option (Grid 12) := box12112_9_gram171_run0Rows.map Grid.ofRows
private theorem box12112_9_gram171_run0_eq : (box12112_9_gram169_right.bind (run row12112Orientation.signs 13 0xa285b873b372b832b263b3728132728381635382516261322130)) = box12112_9_gram171_run0 := by decide +kernel

private theorem box12112_9_gram171_run : box12112_9_gram169_right.bind (run row12112Orientation.signs 13 0xa285b873b372b832b263b3728132728381635382516261322130) = box12112_9_gram171_run0 :=
  box12112_9_gram171_run0_eq

private def box12112_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram171_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram171_left : Option (Grid 12) := box12112_9_gram171_leftRows.map Grid.ofRows
private theorem box12112_9_gram171_left_eq : splitChild? row12112Orientation.signs box12112_9_gram171_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram171_left := by decide +kernel

private def box12112_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram171_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram171_right : Option (Grid 12) := box12112_9_gram171_rightRows.map Grid.ofRows
private theorem box12112_9_gram171_right_eq : splitChild? row12112Orientation.signs box12112_9_gram171_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram171_right := by decide +kernel

private def box12112_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram171_left.bind (run row12112Orientation.signs 25 0x21b7b1a5b563b263b372a15271325132a2b15386b1a58673b5637263a1826532b13251325386a8b586b376b3b563b2636532))).map Grid.toRows)
private def box12112_9_gram172_run0 : Option (Grid 12) := box12112_9_gram172_run0Rows.map Grid.ofRows
private theorem box12112_9_gram172_run0_eq : (box12112_9_gram171_left.bind (run row12112Orientation.signs 25 0x21b7b1a5b563b263b372a15271325132a2b15386b1a58673b5637263a1826532b13251325386a8b586b376b3b563b2636532)) = box12112_9_gram172_run0 := by decide +kernel

private theorem box12112_9_gram172_run : box12112_9_gram171_left.bind (run row12112Orientation.signs 25 0x21b7b1a5b563b263b372a15271325132a2b15386b1a58673b5637263a1826532b13251325386a8b586b376b3b563b2636532) = box12112_9_gram172_run0 :=
  box12112_9_gram172_run0_eq

def box12112_9_gram172 : Tree 12 := .close 25 0x21b7b1a5b563b263b372a15271325132a2b15386b1a58673b5637263a1826532b13251325386a8b586b376b3b563b2636532
private theorem box12112_9_gram172_checked : box12112_9_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram172_run (by decide +kernel)

private def box12112_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram171_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b5b863b563b2638632))).map Grid.toRows)
private def box12112_9_gram173_run0 : Option (Grid 12) := box12112_9_gram173_run0Rows.map Grid.ofRows
private theorem box12112_9_gram173_run0_eq : (box12112_9_gram171_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b5b863b563b2638632)) = box12112_9_gram173_run0 := by decide +kernel

private theorem box12112_9_gram173_run : box12112_9_gram171_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b5b863b563b2638632) = box12112_9_gram173_run0 :=
  box12112_9_gram173_run0_eq

def box12112_9_gram173 : Tree 12 := .close 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b5b863b563b2638632
private theorem box12112_9_gram173_checked : box12112_9_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram173_run (by decide +kernel)

def box12112_9_gram171 : Tree 12 := .split 13 0xa285b873b372b832b263b3728132728381635382516261322130 3 6 (-23039055209433) box12112_9_gram172 box12112_9_gram173
private theorem box12112_9_gram171_checked : box12112_9_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram171_run box12112_9_gram171_left_eq box12112_9_gram171_right_eq box12112_9_gram172_checked box12112_9_gram173_checked

def box12112_9_gram169 : Tree 12 := .split 16 0xb263b372b263b372b173b263b372b263b372b276768372837263863276838652 2 3 (33229218687929) box12112_9_gram170 box12112_9_gram171
private theorem box12112_9_gram169_checked : box12112_9_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram153_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram169_run box12112_9_gram169_left_eq box12112_9_gram169_right_eq box12112_9_gram170_checked box12112_9_gram171_checked

def box12112_9_gram153 : Tree 12 := .split 1 0x6532 2 8 (-135438415910918) box12112_9_gram154 box12112_9_gram169
private theorem box12112_9_gram153_checked : box12112_9_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram153_run box12112_9_gram153_left_eq box12112_9_gram153_right_eq box12112_9_gram154_checked box12112_9_gram169_checked

private def box12112_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram152_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_9_gram174_run0 : Option (Grid 12) := box12112_9_gram174_run0Rows.map Grid.ofRows
private theorem box12112_9_gram174_run0_eq : (box12112_9_gram152_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_9_gram174_run0 := by decide +kernel

private theorem box12112_9_gram174_run : box12112_9_gram152_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_9_gram174_run0 :=
  box12112_9_gram174_run0_eq

private def box12112_9_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram174_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram174_left : Option (Grid 12) := box12112_9_gram174_leftRows.map Grid.ofRows
private theorem box12112_9_gram174_left_eq : splitChild? row12112Orientation.signs box12112_9_gram174_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram174_left := by decide +kernel

private def box12112_9_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram174_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram174_right : Option (Grid 12) := box12112_9_gram174_rightRows.map Grid.ofRows
private theorem box12112_9_gram174_right_eq : splitChild? row12112Orientation.signs box12112_9_gram174_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram174_right := by decide +kernel

private theorem box12112_9_gram175_run : box12112_9_gram174_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram174_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram174_left

private def box12112_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram174_left 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram175_left : Option (Grid 12) := box12112_9_gram175_leftRows.map Grid.ofRows
private theorem box12112_9_gram175_left_eq : splitChild? row12112Orientation.signs box12112_9_gram174_left 0 0 2 3 (33229218687929) false = box12112_9_gram175_left := by decide +kernel

private def box12112_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram174_left 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram175_right : Option (Grid 12) := box12112_9_gram175_rightRows.map Grid.ofRows
private theorem box12112_9_gram175_right_eq : splitChild? row12112Orientation.signs box12112_9_gram174_left 0 0 2 3 (33229218687929) true = box12112_9_gram175_right := by decide +kernel

private def box12112_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram175_left.bind (run row12112Orientation.signs 32 0xb1a4b432b13243104251403154ba43b2b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b372b263b372728372634210b1657683b263516386526532613251322130))).map Grid.toRows)
private def box12112_9_gram176_run0 : Option (Grid 12) := box12112_9_gram176_run0Rows.map Grid.ofRows
private theorem box12112_9_gram176_run0_eq : (box12112_9_gram175_left.bind (run row12112Orientation.signs 32 0xb1a4b432b13243104251403154ba43b2b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b372b263b372728372634210b1657683b263516386526532613251322130)) = box12112_9_gram176_run0 := by decide +kernel

private def box12112_9_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram176_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b1324310))).map Grid.toRows)
private def box12112_9_gram176_run32 : Option (Grid 12) := box12112_9_gram176_run32Rows.map Grid.ofRows
private theorem box12112_9_gram176_run32_eq : (box12112_9_gram176_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b1324310)) = box12112_9_gram176_run32 := by decide +kernel

private theorem box12112_9_gram176_run : box12112_9_gram175_left.bind (run row12112Orientation.signs 36 0xb1a4b432b13243104251403154ba43b2b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b372b263b372728372634210b1657683b263516386526532613251322130) = box12112_9_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b432b13243104251403154ba43b2b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b372b263b372728372634210b1657683b263516386526532613251322130 box12112_9_gram176_run0_eq (box12112_9_gram176_run32_eq)

def box12112_9_gram176 : Tree 12 := .close 36 0xb1a4b432b13243104251403154ba43b2b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b372b263b372728372634210b1657683b263516386526532613251322130
private theorem box12112_9_gram176_checked : box12112_9_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram176_run (by decide +kernel)

private def box12112_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram175_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285a05250327521728372635063b16281326132513260322130))).map Grid.toRows)
private def box12112_9_gram177_run0 : Option (Grid 12) := box12112_9_gram177_run0Rows.map Grid.ofRows
private theorem box12112_9_gram177_run0_eq : (box12112_9_gram175_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285a05250327521728372635063b16281326132513260322130)) = box12112_9_gram177_run0 := by decide +kernel

private theorem box12112_9_gram177_run : box12112_9_gram175_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285a05250327521728372635063b16281326132513260322130) = box12112_9_gram177_run0 :=
  box12112_9_gram177_run0_eq

private def box12112_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram177_run0 0 0 3 6 (1031904567684) false).map Grid.toRows)
private def box12112_9_gram177_left : Option (Grid 12) := box12112_9_gram177_leftRows.map Grid.ofRows
private theorem box12112_9_gram177_left_eq : splitChild? row12112Orientation.signs box12112_9_gram177_run0 0 0 3 6 (1031904567684) false = box12112_9_gram177_left := by decide +kernel

private def box12112_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram177_run0 0 0 3 6 (1031904567684) true).map Grid.toRows)
private def box12112_9_gram177_right : Option (Grid 12) := box12112_9_gram177_rightRows.map Grid.ofRows
private theorem box12112_9_gram177_right_eq : splitChild? row12112Orientation.signs box12112_9_gram177_run0 0 0 3 6 (1031904567684) true = box12112_9_gram177_right := by decide +kernel

private def box12112_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram177_left.bind (run row12112Orientation.signs 6 0xb26393627532653260329271))).map Grid.toRows)
private def box12112_9_gram178_run0 : Option (Grid 12) := box12112_9_gram178_run0Rows.map Grid.ofRows
private theorem box12112_9_gram178_run0_eq : (box12112_9_gram177_left.bind (run row12112Orientation.signs 6 0xb26393627532653260329271)) = box12112_9_gram178_run0 := by decide +kernel

private theorem box12112_9_gram178_run : box12112_9_gram177_left.bind (run row12112Orientation.signs 6 0xb26393627532653260329271) = box12112_9_gram178_run0 :=
  box12112_9_gram178_run0_eq

private def box12112_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram178_run0 0 0 2 8 (-147137857037961) false).map Grid.toRows)
private def box12112_9_gram178_left : Option (Grid 12) := box12112_9_gram178_leftRows.map Grid.ofRows
private theorem box12112_9_gram178_left_eq : splitChild? row12112Orientation.signs box12112_9_gram178_run0 0 0 2 8 (-147137857037961) false = box12112_9_gram178_left := by decide +kernel

private def box12112_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram178_run0 0 0 2 8 (-147137857037961) true).map Grid.toRows)
private def box12112_9_gram178_right : Option (Grid 12) := box12112_9_gram178_rightRows.map Grid.ofRows
private theorem box12112_9_gram178_right_eq : splitChild? row12112Orientation.signs box12112_9_gram178_run0 0 0 2 8 (-147137857037961) true = box12112_9_gram178_right := by decide +kernel

private def box12112_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram178_left.bind (run row12112Orientation.signs 32 0xb2a1a251a15051baa0b8a2b7a8b5b1a5b873b563b263b063b372b172a721b321b1a57285b563b263b37275327132b263b3727285b263b3727532a051a2857285a19472839183508280528132))).map Grid.toRows)
private def box12112_9_gram179_run0 : Option (Grid 12) := box12112_9_gram179_run0Rows.map Grid.ofRows
private theorem box12112_9_gram179_run0_eq : (box12112_9_gram178_left.bind (run row12112Orientation.signs 32 0xb2a1a251a15051baa0b8a2b7a8b5b1a5b873b563b263b063b372b172a721b321b1a57285b563b263b37275327132b263b3727285b263b3727532a051a2857285a19472839183508280528132)) = box12112_9_gram179_run0 := by decide +kernel

private def box12112_9_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram179_run0.bind (run row12112Orientation.signs 6 0xb2a1a251a15051baa0b8a2b7))).map Grid.toRows)
private def box12112_9_gram179_run32 : Option (Grid 12) := box12112_9_gram179_run32Rows.map Grid.ofRows
private theorem box12112_9_gram179_run32_eq : (box12112_9_gram179_run0.bind (run row12112Orientation.signs 6 0xb2a1a251a15051baa0b8a2b7)) = box12112_9_gram179_run32 := by decide +kernel

private theorem box12112_9_gram179_run : box12112_9_gram178_left.bind (run row12112Orientation.signs 38 0xb2a1a251a15051baa0b8a2b7a8b5b1a5b873b563b263b063b372b172a721b321b1a57285b563b263b37275327132b263b3727285b263b3727532a051a2857285a19472839183508280528132) = box12112_9_gram179_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb2a1a251a15051baa0b8a2b7a8b5b1a5b873b563b263b063b372b172a721b321b1a57285b563b263b37275327132b263b3727285b263b3727532a051a2857285a19472839183508280528132 box12112_9_gram179_run0_eq (box12112_9_gram179_run32_eq)

def box12112_9_gram179 : Tree 12 := .close 38 0xb2a1a251a15051baa0b8a2b7a8b5b1a5b873b563b263b063b372b172a721b321b1a57285b563b263b37275327132b263b3727285b263b3727532a051a2857285a19472839183508280528132
private theorem box12112_9_gram179_checked : box12112_9_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram178_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram179_run (by decide +kernel)

private def box12112_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram178_right.bind (run row12112Orientation.signs 18 0x107371b2703272b1b1a5b563b263b372b172b263b37271325132a1947283918353828132))).map Grid.toRows)
private def box12112_9_gram180_run0 : Option (Grid 12) := box12112_9_gram180_run0Rows.map Grid.ofRows
private theorem box12112_9_gram180_run0_eq : (box12112_9_gram178_right.bind (run row12112Orientation.signs 18 0x107371b2703272b1b1a5b563b263b372b172b263b37271325132a1947283918353828132)) = box12112_9_gram180_run0 := by decide +kernel

private theorem box12112_9_gram180_run : box12112_9_gram178_right.bind (run row12112Orientation.signs 18 0x107371b2703272b1b1a5b563b263b372b172b263b37271325132a1947283918353828132) = box12112_9_gram180_run0 :=
  box12112_9_gram180_run0_eq

def box12112_9_gram180 : Tree 12 := .close 18 0x107371b2703272b1b1a5b563b263b372b172b263b37271325132a1947283918353828132
private theorem box12112_9_gram180_checked : box12112_9_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram178_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram180_run (by decide +kernel)

def box12112_9_gram178 : Tree 12 := .split 6 0xb26393627532653260329271 2 8 (-147137857037961) box12112_9_gram179 box12112_9_gram180
private theorem box12112_9_gram178_checked : box12112_9_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram178_run box12112_9_gram178_left_eq box12112_9_gram178_right_eq box12112_9_gram179_checked box12112_9_gram180_checked

private def box12112_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram177_right.bind (run row12112Orientation.signs 26 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372a1949183b263936265329271))).map Grid.toRows)
private def box12112_9_gram181_run0 : Option (Grid 12) := box12112_9_gram181_run0Rows.map Grid.ofRows
private theorem box12112_9_gram181_run0_eq : (box12112_9_gram177_right.bind (run row12112Orientation.signs 26 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372a1949183b263936265329271)) = box12112_9_gram181_run0 := by decide +kernel

private theorem box12112_9_gram181_run : box12112_9_gram177_right.bind (run row12112Orientation.signs 26 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372a1949183b263936265329271) = box12112_9_gram181_run0 :=
  box12112_9_gram181_run0_eq

def box12112_9_gram181 : Tree 12 := .close 26 0x51bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372a1949183b263936265329271
private theorem box12112_9_gram181_checked : box12112_9_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram181_run (by decide +kernel)

def box12112_9_gram177 : Tree 12 := .split 19 0x7285753272857532728575327285a05250327521728372635063b16281326132513260322130 3 6 (1031904567684) box12112_9_gram178 box12112_9_gram181
private theorem box12112_9_gram177_checked : box12112_9_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram177_run box12112_9_gram177_left_eq box12112_9_gram177_right_eq box12112_9_gram178_checked box12112_9_gram181_checked

def box12112_9_gram175 : Tree 12 := .split 0 0x0 2 3 (33229218687929) box12112_9_gram176 box12112_9_gram177
private theorem box12112_9_gram175_checked : box12112_9_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram174_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram175_run box12112_9_gram175_left_eq box12112_9_gram175_right_eq box12112_9_gram176_checked box12112_9_gram177_checked

private def box12112_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram174_right.bind (run row12112Orientation.signs 32 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b8326532b3875386b873b263b832b387b832b873b263b372b173b263b372b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_9_gram182_run0 : Option (Grid 12) := box12112_9_gram182_run0Rows.map Grid.ofRows
private theorem box12112_9_gram182_run0_eq : (box12112_9_gram174_right.bind (run row12112Orientation.signs 32 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b8326532b3875386b873b263b832b387b832b873b263b372b173b263b372b2767683728372638163863276838652)) = box12112_9_gram182_run0 := by decide +kernel

private def box12112_9_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram182_run0.bind (run row12112Orientation.signs 24 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_9_gram182_run32 : Option (Grid 12) := box12112_9_gram182_run32Rows.map Grid.ofRows
private theorem box12112_9_gram182_run32_eq : (box12112_9_gram182_run0.bind (run row12112Orientation.signs 24 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387)) = box12112_9_gram182_run32 := by decide +kernel

private theorem box12112_9_gram182_run : box12112_9_gram174_right.bind (run row12112Orientation.signs 56 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b8326532b3875386b873b263b832b387b832b873b263b372b173b263b372b2767683728372638163863276838652) = box12112_9_gram182_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b8326532b3875386b873b263b832b387b832b873b263b372b173b263b372b2767683728372638163863276838652 box12112_9_gram182_run0_eq (box12112_9_gram182_run32_eq)

private def box12112_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram182_run32 0 0 2 3 (33229218687929) false).map Grid.toRows)
private def box12112_9_gram182_left : Option (Grid 12) := box12112_9_gram182_leftRows.map Grid.ofRows
private theorem box12112_9_gram182_left_eq : splitChild? row12112Orientation.signs box12112_9_gram182_run32 0 0 2 3 (33229218687929) false = box12112_9_gram182_left := by decide +kernel

private def box12112_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram182_run32 0 0 2 3 (33229218687929) true).map Grid.toRows)
private def box12112_9_gram182_right : Option (Grid 12) := box12112_9_gram182_rightRows.map Grid.ofRows
private theorem box12112_9_gram182_right_eq : splitChild? row12112Orientation.signs box12112_9_gram182_run32 0 0 2 3 (33229218687929) true = box12112_9_gram182_right := by decide +kernel

private def box12112_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram182_left.bind (run row12112Orientation.signs 8 0x51baa1b8a152b832b132813251322130))).map Grid.toRows)
private def box12112_9_gram183_run0 : Option (Grid 12) := box12112_9_gram183_run0Rows.map Grid.ofRows
private theorem box12112_9_gram183_run0_eq : (box12112_9_gram182_left.bind (run row12112Orientation.signs 8 0x51baa1b8a152b832b132813251322130)) = box12112_9_gram183_run0 := by decide +kernel

private theorem box12112_9_gram183_run : box12112_9_gram182_left.bind (run row12112Orientation.signs 8 0x51baa1b8a152b832b132813251322130) = box12112_9_gram183_run0 :=
  box12112_9_gram183_run0_eq

def box12112_9_gram183 : Tree 12 := .close 8 0x51baa1b8a152b832b132813251322130
private theorem box12112_9_gram183_checked : box12112_9_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram183_run (by decide +kernel)

private def box12112_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram182_right.bind (run row12112Orientation.signs 12 0xb194b983b87391829362b832b432b1328132927142512130))).map Grid.toRows)
private def box12112_9_gram184_run0 : Option (Grid 12) := box12112_9_gram184_run0Rows.map Grid.ofRows
private theorem box12112_9_gram184_run0_eq : (box12112_9_gram182_right.bind (run row12112Orientation.signs 12 0xb194b983b87391829362b832b432b1328132927142512130)) = box12112_9_gram184_run0 := by decide +kernel

private theorem box12112_9_gram184_run : box12112_9_gram182_right.bind (run row12112Orientation.signs 12 0xb194b983b87391829362b832b432b1328132927142512130) = box12112_9_gram184_run0 :=
  box12112_9_gram184_run0_eq

def box12112_9_gram184 : Tree 12 := .close 12 0xb194b983b87391829362b832b432b1328132927142512130
private theorem box12112_9_gram184_checked : box12112_9_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram184_run (by decide +kernel)

def box12112_9_gram182 : Tree 12 := .split 56 0xb38742a5b873b2637263b832513254baa2b8b3875386b873b563b263b832b387b873b263b832b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b8326532b3875386b873b263b832b387b832b873b263b372b173b263b372b2767683728372638163863276838652 2 3 (33229218687929) box12112_9_gram183 box12112_9_gram184
private theorem box12112_9_gram182_checked : box12112_9_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram174_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram182_run box12112_9_gram182_left_eq box12112_9_gram182_right_eq box12112_9_gram183_checked box12112_9_gram184_checked

def box12112_9_gram174 : Tree 12 := .split 4 0x5163516265326132 2 8 (-135438415910918) box12112_9_gram175 box12112_9_gram182
private theorem box12112_9_gram174_checked : box12112_9_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram174_run box12112_9_gram174_left_eq box12112_9_gram174_right_eq box12112_9_gram175_checked box12112_9_gram182_checked

def box12112_9_gram152 : Tree 12 := .split 1 0x2130 3 6 (-11003575320874) box12112_9_gram153 box12112_9_gram174
theorem box12112_9_gram152_checked : box12112_9_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram152_run box12112_9_gram152_left_eq box12112_9_gram152_right_eq box12112_9_gram153_checked box12112_9_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
