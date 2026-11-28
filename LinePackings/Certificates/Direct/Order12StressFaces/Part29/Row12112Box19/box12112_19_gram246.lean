module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram206_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_19_gram246_run0 : Option (Grid 12) := box12112_19_gram246_run0Rows.map Grid.ofRows
private theorem box12112_19_gram246_run0_eq : (box12112_19_gram206_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_19_gram246_run0 := by decide +kernel

private theorem box12112_19_gram246_run : box12112_19_gram206_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_19_gram246_run0 :=
  box12112_19_gram246_run0_eq

private def box12112_19_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram246_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram246_left : Option (Grid 12) := box12112_19_gram246_leftRows.map Grid.ofRows
private theorem box12112_19_gram246_left_eq : splitChild? row12112Orientation.signs box12112_19_gram246_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram246_left := by decide +kernel

private def box12112_19_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram246_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram246_right : Option (Grid 12) := box12112_19_gram246_rightRows.map Grid.ofRows
private theorem box12112_19_gram246_right_eq : splitChild? row12112Orientation.signs box12112_19_gram246_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram246_right := by decide +kernel

private theorem box12112_19_gram247_run : box12112_19_gram246_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram246_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram246_left

private def box12112_19_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram246_left 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram247_left : Option (Grid 12) := box12112_19_gram247_leftRows.map Grid.ofRows
private theorem box12112_19_gram247_left_eq : splitChild? row12112Orientation.signs box12112_19_gram246_left 0 0 2 3 (37340539293347) false = box12112_19_gram247_left := by decide +kernel

private def box12112_19_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram246_left 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram247_right : Option (Grid 12) := box12112_19_gram247_rightRows.map Grid.ofRows
private theorem box12112_19_gram247_right_eq : splitChild? row12112Orientation.signs box12112_19_gram246_left 0 0 2 3 (37340539293347) true = box12112_19_gram247_right := by decide +kernel

private def box12112_19_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram247_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130))).map Grid.toRows)
private def box12112_19_gram248_run0 : Option (Grid 12) := box12112_19_gram248_run0Rows.map Grid.ofRows
private theorem box12112_19_gram248_run0_eq : (box12112_19_gram247_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130)) = box12112_19_gram248_run0 := by decide +kernel

private theorem box12112_19_gram248_run : box12112_19_gram247_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130) = box12112_19_gram248_run0 :=
  box12112_19_gram248_run0_eq

private def box12112_19_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram248_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram248_left : Option (Grid 12) := box12112_19_gram248_leftRows.map Grid.ofRows
private theorem box12112_19_gram248_left_eq : splitChild? row12112Orientation.signs box12112_19_gram248_run0 0 0 3 6 (5276488015076) false = box12112_19_gram248_left := by decide +kernel

private def box12112_19_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram248_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram248_right : Option (Grid 12) := box12112_19_gram248_rightRows.map Grid.ofRows
private theorem box12112_19_gram248_right_eq : splitChild? row12112Orientation.signs box12112_19_gram248_run0 0 0 3 6 (5276488015076) true = box12112_19_gram248_right := by decide +kernel

private def box12112_19_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram248_left.bind (run row12112Orientation.signs 4 0x7563726376326132))).map Grid.toRows)
private def box12112_19_gram249_run0 : Option (Grid 12) := box12112_19_gram249_run0Rows.map Grid.ofRows
private theorem box12112_19_gram249_run0_eq : (box12112_19_gram248_left.bind (run row12112Orientation.signs 4 0x7563726376326132)) = box12112_19_gram249_run0 := by decide +kernel

private theorem box12112_19_gram249_run : box12112_19_gram248_left.bind (run row12112Orientation.signs 4 0x7563726376326132) = box12112_19_gram249_run0 :=
  box12112_19_gram249_run0_eq

private def box12112_19_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram249_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram249_left : Option (Grid 12) := box12112_19_gram249_leftRows.map Grid.ofRows
private theorem box12112_19_gram249_left_eq : splitChild? row12112Orientation.signs box12112_19_gram249_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram249_left := by decide +kernel

private def box12112_19_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram249_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram249_right : Option (Grid 12) := box12112_19_gram249_rightRows.map Grid.ofRows
private theorem box12112_19_gram249_right_eq : splitChild? row12112Orientation.signs box12112_19_gram249_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram249_right := by decide +kernel

private def box12112_19_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram249_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26375327285753272835082))).map Grid.toRows)
private def box12112_19_gram250_run0 : Option (Grid 12) := box12112_19_gram250_run0Rows.map Grid.ofRows
private theorem box12112_19_gram250_run0_eq : (box12112_19_gram249_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26375327285753272835082)) = box12112_19_gram250_run0 := by decide +kernel

private theorem box12112_19_gram250_run : box12112_19_gram249_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26375327285753272835082) = box12112_19_gram250_run0 :=
  box12112_19_gram250_run0_eq

private def box12112_19_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram250_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram250_left : Option (Grid 12) := box12112_19_gram250_leftRows.map Grid.ofRows
private theorem box12112_19_gram250_left_eq : splitChild? row12112Orientation.signs box12112_19_gram250_run0 0 0 2 3 (30600929857057) false = box12112_19_gram250_left := by decide +kernel

private def box12112_19_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram250_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram250_right : Option (Grid 12) := box12112_19_gram250_rightRows.map Grid.ofRows
private theorem box12112_19_gram250_right_eq : splitChild? row12112Orientation.signs box12112_19_gram250_run0 0 0 2 3 (30600929857057) true = box12112_19_gram250_right := by decide +kernel

private def box12112_19_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram250_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_19_gram251_run0 : Option (Grid 12) := box12112_19_gram251_run0Rows.map Grid.ofRows
private theorem box12112_19_gram251_run0_eq : (box12112_19_gram250_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130)) = box12112_19_gram251_run0 := by decide +kernel

private theorem box12112_19_gram251_run : box12112_19_gram250_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130) = box12112_19_gram251_run0 :=
  box12112_19_gram251_run0_eq

def box12112_19_gram251 : Tree 12 := .close 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130
private theorem box12112_19_gram251_checked : box12112_19_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram251_run (by decide +kernel)

private def box12112_19_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram250_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram252_run0 : Option (Grid 12) := box12112_19_gram252_run0Rows.map Grid.ofRows
private theorem box12112_19_gram252_run0_eq : (box12112_19_gram250_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_19_gram252_run0 := by decide +kernel

private theorem box12112_19_gram252_run : box12112_19_gram250_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_19_gram252_run0 :=
  box12112_19_gram252_run0_eq

def box12112_19_gram252 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_19_gram252_checked : box12112_19_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram252_run (by decide +kernel)

def box12112_19_gram250 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b3727285b165b26375327285753272835082 2 3 (30600929857057) box12112_19_gram251 box12112_19_gram252
private theorem box12112_19_gram250_checked : box12112_19_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram250_run box12112_19_gram250_left_eq box12112_19_gram250_right_eq box12112_19_gram251_checked box12112_19_gram252_checked

private def box12112_19_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram249_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a3414310a2b8a3b543b2b372a152b83251324251405154baa2b8a3b7a8b5a285b873b863b563b2635163b3725386b263b163b37265325386b2767683728350828632))).map Grid.toRows)
private def box12112_19_gram253_run0 : Option (Grid 12) := box12112_19_gram253_run0Rows.map Grid.ofRows
private theorem box12112_19_gram253_run0_eq : (box12112_19_gram249_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a3414310a2b8a3b543b2b372a152b83251324251405154baa2b8a3b7a8b5a285b873b863b563b2635163b3725386b263b163b37265325386b2767683728350828632)) = box12112_19_gram253_run0 := by decide +kernel

private def box12112_19_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram253_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341))).map Grid.toRows)
private def box12112_19_gram253_run32 : Option (Grid 12) := box12112_19_gram253_run32Rows.map Grid.ofRows
private theorem box12112_19_gram253_run32_eq : (box12112_19_gram253_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341)) = box12112_19_gram253_run32 := by decide +kernel

private theorem box12112_19_gram253_run : box12112_19_gram249_right.bind (run row12112Orientation.signs 37 0x51bab1a5b132a132a3414310a2b8a3b543b2b372a152b83251324251405154baa2b8a3b7a8b5a285b873b863b563b2635163b3725386b263b163b37265325386b2767683728350828632) = box12112_19_gram253_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5b132a132a3414310a2b8a3b543b2b372a152b83251324251405154baa2b8a3b7a8b5a285b873b863b563b2635163b3725386b263b163b37265325386b2767683728350828632 box12112_19_gram253_run0_eq (box12112_19_gram253_run32_eq)

def box12112_19_gram253 : Tree 12 := .close 37 0x51bab1a5b132a132a3414310a2b8a3b543b2b372a152b83251324251405154baa2b8a3b7a8b5a285b873b863b563b2635163b3725386b263b163b37265325386b2767683728350828632
private theorem box12112_19_gram253_checked : box12112_19_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram253_run (by decide +kernel)

def box12112_19_gram249 : Tree 12 := .split 4 0x7563726376326132 2 8 (-150100704149381) box12112_19_gram250 box12112_19_gram253
private theorem box12112_19_gram249_checked : box12112_19_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram248_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram249_run box12112_19_gram249_left_eq box12112_19_gram249_right_eq box12112_19_gram250_checked box12112_19_gram253_checked

private def box12112_19_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram248_right.bind (run row12112Orientation.signs 11 0x7285b165b263b37275327285753272857563b2636132))).map Grid.toRows)
private def box12112_19_gram254_run0 : Option (Grid 12) := box12112_19_gram254_run0Rows.map Grid.ofRows
private theorem box12112_19_gram254_run0_eq : (box12112_19_gram248_right.bind (run row12112Orientation.signs 11 0x7285b165b263b37275327285753272857563b2636132)) = box12112_19_gram254_run0 := by decide +kernel

private theorem box12112_19_gram254_run : box12112_19_gram248_right.bind (run row12112Orientation.signs 11 0x7285b165b263b37275327285753272857563b2636132) = box12112_19_gram254_run0 :=
  box12112_19_gram254_run0_eq

private def box12112_19_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram254_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram254_left : Option (Grid 12) := box12112_19_gram254_leftRows.map Grid.ofRows
private theorem box12112_19_gram254_left_eq : splitChild? row12112Orientation.signs box12112_19_gram254_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram254_left := by decide +kernel

private def box12112_19_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram254_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram254_right : Option (Grid 12) := box12112_19_gram254_rightRows.map Grid.ofRows
private theorem box12112_19_gram254_right_eq : splitChild? row12112Orientation.signs box12112_19_gram254_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram254_right := by decide +kernel

private def box12112_19_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram254_left.bind (run row12112Orientation.signs 14 0xa8b5b873b563b263b3727285b263b3727532a2857283b2635082b372))).map Grid.toRows)
private def box12112_19_gram255_run0 : Option (Grid 12) := box12112_19_gram255_run0Rows.map Grid.ofRows
private theorem box12112_19_gram255_run0_eq : (box12112_19_gram254_left.bind (run row12112Orientation.signs 14 0xa8b5b873b563b263b3727285b263b3727532a2857283b2635082b372)) = box12112_19_gram255_run0 := by decide +kernel

private theorem box12112_19_gram255_run : box12112_19_gram254_left.bind (run row12112Orientation.signs 14 0xa8b5b873b563b263b3727285b263b3727532a2857283b2635082b372) = box12112_19_gram255_run0 :=
  box12112_19_gram255_run0_eq

private def box12112_19_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram255_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram255_left : Option (Grid 12) := box12112_19_gram255_leftRows.map Grid.ofRows
private theorem box12112_19_gram255_left_eq : splitChild? row12112Orientation.signs box12112_19_gram255_run0 0 0 2 3 (30600929857057) false = box12112_19_gram255_left := by decide +kernel

private def box12112_19_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram255_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram255_right : Option (Grid 12) := box12112_19_gram255_rightRows.map Grid.ofRows
private theorem box12112_19_gram255_right_eq : splitChild? row12112Orientation.signs box12112_19_gram255_run0 0 0 2 3 (30600929857057) true = box12112_19_gram255_right := by decide +kernel

private def box12112_19_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram255_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341a1504310a2b8a0b8a8b5a3b5b873b563b263b06343b2b3725132b03242514051421054baa3b6a0857283b563b26351635382b3725062b8326532613280322130))).map Grid.toRows)
private def box12112_19_gram256_run0 : Option (Grid 12) := box12112_19_gram256_run0Rows.map Grid.ofRows
private theorem box12112_19_gram256_run0_eq : (box12112_19_gram255_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341a1504310a2b8a0b8a8b5a3b5b873b563b263b06343b2b3725132b03242514051421054baa3b6a0857283b563b26351635382b3725062b8326532613280322130)) = box12112_19_gram256_run0 := by decide +kernel

private def box12112_19_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram256_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341))).map Grid.toRows)
private def box12112_19_gram256_run32 : Option (Grid 12) := box12112_19_gram256_run32Rows.map Grid.ofRows
private theorem box12112_19_gram256_run32_eq : (box12112_19_gram256_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341)) = box12112_19_gram256_run32 := by decide +kernel

private theorem box12112_19_gram256_run : box12112_19_gram255_left.bind (run row12112Orientation.signs 37 0xb1a4b432b132a132a341a1504310a2b8a0b8a8b5a3b5b873b563b263b06343b2b3725132b03242514051421054baa3b6a0857283b563b26351635382b3725062b8326532613280322130) = box12112_19_gram256_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4b432b132a132a341a1504310a2b8a0b8a8b5a3b5b873b563b263b06343b2b3725132b03242514051421054baa3b6a0857283b563b26351635382b3725062b8326532613280322130 box12112_19_gram256_run0_eq (box12112_19_gram256_run32_eq)

def box12112_19_gram256 : Tree 12 := .close 37 0xb1a4b432b132a132a341a1504310a2b8a0b8a8b5a3b5b873b563b263b06343b2b3725132b03242514051421054baa3b6a0857283b563b26351635382b3725062b8326532613280322130
private theorem box12112_19_gram256_checked : box12112_19_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram256_run (by decide +kernel)

private def box12112_19_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram255_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram257_run0 : Option (Grid 12) := box12112_19_gram257_run0Rows.map Grid.ofRows
private theorem box12112_19_gram257_run0_eq : (box12112_19_gram255_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_19_gram257_run0 := by decide +kernel

private theorem box12112_19_gram257_run : box12112_19_gram255_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_19_gram257_run0 :=
  box12112_19_gram257_run0_eq

def box12112_19_gram257 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_19_gram257_checked : box12112_19_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram257_run (by decide +kernel)

def box12112_19_gram255 : Tree 12 := .split 14 0xa8b5b873b563b263b3727285b263b3727532a2857283b2635082b372 2 3 (30600929857057) box12112_19_gram256 box12112_19_gram257
private theorem box12112_19_gram255_checked : box12112_19_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram255_run box12112_19_gram255_left_eq box12112_19_gram255_right_eq box12112_19_gram256_checked box12112_19_gram257_checked

private def box12112_19_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram254_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632))).map Grid.toRows)
private def box12112_19_gram258_run0 : Option (Grid 12) := box12112_19_gram258_run0Rows.map Grid.ofRows
private theorem box12112_19_gram258_run0_eq : (box12112_19_gram254_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632)) = box12112_19_gram258_run0 := by decide +kernel

private theorem box12112_19_gram258_run : box12112_19_gram254_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632) = box12112_19_gram258_run0 :=
  box12112_19_gram258_run0_eq

def box12112_19_gram258 : Tree 12 := .close 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632
private theorem box12112_19_gram258_checked : box12112_19_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram254_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram258_run (by decide +kernel)

def box12112_19_gram254 : Tree 12 := .split 11 0x7285b165b263b37275327285753272857563b2636132 2 8 (-150100704149381) box12112_19_gram255 box12112_19_gram258
private theorem box12112_19_gram254_checked : box12112_19_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram254_run box12112_19_gram254_left_eq box12112_19_gram254_right_eq box12112_19_gram255_checked box12112_19_gram258_checked

def box12112_19_gram248 : Tree 12 := .split 6 0x421076837283865265322130 3 6 (5276488015076) box12112_19_gram249 box12112_19_gram254
private theorem box12112_19_gram248_checked : box12112_19_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram248_run box12112_19_gram248_left_eq box12112_19_gram248_right_eq box12112_19_gram249_checked box12112_19_gram254_checked

private def box12112_19_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram247_right.bind (run row12112Orientation.signs 13 0x753272857532728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_19_gram259_run0 : Option (Grid 12) := box12112_19_gram259_run0Rows.map Grid.ofRows
private theorem box12112_19_gram259_run0_eq : (box12112_19_gram247_right.bind (run row12112Orientation.signs 13 0x753272857532728575327285752172837263b162613251322130)) = box12112_19_gram259_run0 := by decide +kernel

private theorem box12112_19_gram259_run : box12112_19_gram247_right.bind (run row12112Orientation.signs 13 0x753272857532728575327285752172837263b162613251322130) = box12112_19_gram259_run0 :=
  box12112_19_gram259_run0_eq

private def box12112_19_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram259_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram259_left : Option (Grid 12) := box12112_19_gram259_leftRows.map Grid.ofRows
private theorem box12112_19_gram259_left_eq : splitChild? row12112Orientation.signs box12112_19_gram259_run0 0 0 3 6 (5276488015076) false = box12112_19_gram259_left := by decide +kernel

private def box12112_19_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram259_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram259_right : Option (Grid 12) := box12112_19_gram259_rightRows.map Grid.ofRows
private theorem box12112_19_gram259_right_eq : splitChild? row12112Orientation.signs box12112_19_gram259_run0 0 0 3 6 (5276488015076) true = box12112_19_gram259_right := by decide +kernel

private def box12112_19_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram259_left.bind (run row12112Orientation.signs 4 0x5032506361326032))).map Grid.toRows)
private def box12112_19_gram260_run0 : Option (Grid 12) := box12112_19_gram260_run0Rows.map Grid.ofRows
private theorem box12112_19_gram260_run0_eq : (box12112_19_gram259_left.bind (run row12112Orientation.signs 4 0x5032506361326032)) = box12112_19_gram260_run0 := by decide +kernel

private theorem box12112_19_gram260_run : box12112_19_gram259_left.bind (run row12112Orientation.signs 4 0x5032506361326032) = box12112_19_gram260_run0 :=
  box12112_19_gram260_run0_eq

private def box12112_19_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram260_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram260_left : Option (Grid 12) := box12112_19_gram260_leftRows.map Grid.ofRows
private theorem box12112_19_gram260_left_eq : splitChild? row12112Orientation.signs box12112_19_gram260_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram260_left := by decide +kernel

private def box12112_19_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram260_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram260_right : Option (Grid 12) := box12112_19_gram260_rightRows.map Grid.ofRows
private theorem box12112_19_gram260_right_eq : splitChild? row12112Orientation.signs box12112_19_gram260_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram260_right := by decide +kernel

private def box12112_19_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram260_left.bind (run row12112Orientation.signs 32 0x619464818690648061988196908681939362849190714031869092869183867393629062763243919271907192867285918386739362906276327532713270329271728572838152805286328132))).map Grid.toRows)
private def box12112_19_gram261_run0 : Option (Grid 12) := box12112_19_gram261_run0Rows.map Grid.ofRows
private theorem box12112_19_gram261_run0_eq : (box12112_19_gram260_left.bind (run row12112Orientation.signs 32 0x619464818690648061988196908681939362849190714031869092869183867393629062763243919271907192867285918386739362906276327532713270329271728572838152805286328132)) = box12112_19_gram261_run0 := by decide +kernel

private def box12112_19_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram261_run0.bind (run row12112Orientation.signs 7 0x6194648186906480619881969086))).map Grid.toRows)
private def box12112_19_gram261_run32 : Option (Grid 12) := box12112_19_gram261_run32Rows.map Grid.ofRows
private theorem box12112_19_gram261_run32_eq : (box12112_19_gram261_run0.bind (run row12112Orientation.signs 7 0x6194648186906480619881969086)) = box12112_19_gram261_run32 := by decide +kernel

private theorem box12112_19_gram261_run : box12112_19_gram260_left.bind (run row12112Orientation.signs 39 0x619464818690648061988196908681939362849190714031869092869183867393629062763243919271907192867285918386739362906276327532713270329271728572838152805286328132) = box12112_19_gram261_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619464818690648061988196908681939362849190714031869092869183867393629062763243919271907192867285918386739362906276327532713270329271728572838152805286328132 box12112_19_gram261_run0_eq (box12112_19_gram261_run32_eq)

def box12112_19_gram261 : Tree 12 := .close 39 0x619464818690648061988196908681939362849190714031869092869183867393629062763243919271907192867285918386739362906276327532713270329271728572838152805286328132
private theorem box12112_19_gram261_checked : box12112_19_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram261_run (by decide +kernel)

private def box12112_19_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram260_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263))).map Grid.toRows)
private def box12112_19_gram262_run0 : Option (Grid 12) := box12112_19_gram262_run0Rows.map Grid.ofRows
private theorem box12112_19_gram262_run0_eq : (box12112_19_gram260_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263)) = box12112_19_gram262_run0 := by decide +kernel

private theorem box12112_19_gram262_run : box12112_19_gram260_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263) = box12112_19_gram262_run0 :=
  box12112_19_gram262_run0_eq

private def box12112_19_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram262_run0 0 0 2 3 (44080148729637) false).map Grid.toRows)
private def box12112_19_gram262_left : Option (Grid 12) := box12112_19_gram262_leftRows.map Grid.ofRows
private theorem box12112_19_gram262_left_eq : splitChild? row12112Orientation.signs box12112_19_gram262_run0 0 0 2 3 (44080148729637) false = box12112_19_gram262_left := by decide +kernel

private def box12112_19_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram262_run0 0 0 2 3 (44080148729637) true).map Grid.toRows)
private def box12112_19_gram262_right : Option (Grid 12) := box12112_19_gram262_rightRows.map Grid.ofRows
private theorem box12112_19_gram262_right_eq : splitChild? row12112Orientation.signs box12112_19_gram262_run0 0 0 2 3 (44080148729637) true = box12112_19_gram262_right := by decide +kernel

private def box12112_19_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram262_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram263_run0 : Option (Grid 12) := box12112_19_gram263_run0Rows.map Grid.ofRows
private theorem box12112_19_gram263_run0_eq : (box12112_19_gram262_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130)) = box12112_19_gram263_run0 := by decide +kernel

private theorem box12112_19_gram263_run : box12112_19_gram262_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130) = box12112_19_gram263_run0 :=
  box12112_19_gram263_run0_eq

def box12112_19_gram263 : Tree 12 := .close 12 0xb1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_19_gram263_checked : box12112_19_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram263_run (by decide +kernel)

private def box12112_19_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram262_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram264_run0 : Option (Grid 12) := box12112_19_gram264_run0Rows.map Grid.ofRows
private theorem box12112_19_gram264_run0_eq : (box12112_19_gram262_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_19_gram264_run0 := by decide +kernel

private theorem box12112_19_gram264_run : box12112_19_gram262_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_19_gram264_run0 :=
  box12112_19_gram264_run0_eq

def box12112_19_gram264 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_19_gram264_checked : box12112_19_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram264_run (by decide +kernel)

def box12112_19_gram262 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263 2 3 (44080148729637) box12112_19_gram263 box12112_19_gram264
private theorem box12112_19_gram262_checked : box12112_19_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram262_run box12112_19_gram262_left_eq box12112_19_gram262_right_eq box12112_19_gram263_checked box12112_19_gram264_checked

def box12112_19_gram260 : Tree 12 := .split 4 0x5032506361326032 2 8 (-150100704149381) box12112_19_gram261 box12112_19_gram262
private theorem box12112_19_gram260_checked : box12112_19_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram260_run box12112_19_gram260_left_eq box12112_19_gram260_right_eq box12112_19_gram261_checked box12112_19_gram262_checked

private def box12112_19_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram259_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271))).map Grid.toRows)
private def box12112_19_gram265_run0 : Option (Grid 12) := box12112_19_gram265_run0Rows.map Grid.ofRows
private theorem box12112_19_gram265_run0_eq : (box12112_19_gram259_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271)) = box12112_19_gram265_run0 := by decide +kernel

private theorem box12112_19_gram265_run : box12112_19_gram259_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271) = box12112_19_gram265_run0 :=
  box12112_19_gram265_run0_eq

private def box12112_19_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram265_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram265_left : Option (Grid 12) := box12112_19_gram265_leftRows.map Grid.ofRows
private theorem box12112_19_gram265_left_eq : splitChild? row12112Orientation.signs box12112_19_gram265_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram265_left := by decide +kernel

private def box12112_19_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram265_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram265_right : Option (Grid 12) := box12112_19_gram265_rightRows.map Grid.ofRows
private theorem box12112_19_gram265_right_eq : splitChild? row12112Orientation.signs box12112_19_gram265_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram265_right := by decide +kernel

private def box12112_19_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram265_left.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_19_gram266_run0 : Option (Grid 12) := box12112_19_gram266_run0Rows.map Grid.ofRows
private theorem box12112_19_gram266_run0_eq : (box12112_19_gram265_left.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132)) = box12112_19_gram266_run0 := by decide +kernel

private theorem box12112_19_gram266_run : box12112_19_gram265_left.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132) = box12112_19_gram266_run0 :=
  box12112_19_gram266_run0_eq

def box12112_19_gram266 : Tree 12 := .close 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132
private theorem box12112_19_gram266_checked : box12112_19_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram266_run (by decide +kernel)

private def box12112_19_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram265_right.bind (run row12112Orientation.signs 32 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a1949183b563b263b3729362a1527532b132a2b19271b1a5a1949183b563b263b3729362b132713292717285b263b3727532713272859183b263b372865281528132))).map Grid.toRows)
private def box12112_19_gram267_run0 : Option (Grid 12) := box12112_19_gram267_run0Rows.map Grid.ofRows
private theorem box12112_19_gram267_run0_eq : (box12112_19_gram265_right.bind (run row12112Orientation.signs 32 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a1949183b563b263b3729362a1527532b132a2b19271b1a5a1949183b563b263b3729362b132713292717285b263b3727532713272859183b263b372865281528132)) = box12112_19_gram267_run0 := by decide +kernel

private def box12112_19_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram267_run0.bind (run row12112Orientation.signs 19 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a194))).map Grid.toRows)
private def box12112_19_gram267_run32 : Option (Grid 12) := box12112_19_gram267_run32Rows.map Grid.ofRows
private theorem box12112_19_gram267_run32_eq : (box12112_19_gram267_run0.bind (run row12112Orientation.signs 19 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a194)) = box12112_19_gram267_run32 := by decide +kernel

private theorem box12112_19_gram267_run : box12112_19_gram265_right.bind (run row12112Orientation.signs 51 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a1949183b563b263b3729362a1527532b132a2b19271b1a5a1949183b563b263b3729362b132713292717285b263b3727532713272859183b263b372865281528132) = box12112_19_gram267_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a1949183b563b263b3729362a1527532b132a2b19271b1a5a1949183b563b263b3729362b132713292717285b263b3727532713272859183b263b372865281528132 box12112_19_gram267_run0_eq (box12112_19_gram267_run32_eq)

def box12112_19_gram267 : Tree 12 := .close 51 0x21b881969176b1a591a486b376b3b873b563b372a15276327132a2b172b1b321b1a57285a1949183b563b263b3729362a1527532b132a2b19271b1a5a1949183b563b263b3729362b132713292717285b263b3727532713272859183b263b372865281528132
private theorem box12112_19_gram267_checked : box12112_19_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram267_run (by decide +kernel)

def box12112_19_gram265 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362653261329271 2 8 (-150100704149381) box12112_19_gram266 box12112_19_gram267
private theorem box12112_19_gram265_checked : box12112_19_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram265_run box12112_19_gram265_left_eq box12112_19_gram265_right_eq box12112_19_gram266_checked box12112_19_gram267_checked

def box12112_19_gram259 : Tree 12 := .split 13 0x753272857532728575327285752172837263b162613251322130 3 6 (5276488015076) box12112_19_gram260 box12112_19_gram265
private theorem box12112_19_gram259_checked : box12112_19_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram247_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram259_run box12112_19_gram259_left_eq box12112_19_gram259_right_eq box12112_19_gram260_checked box12112_19_gram265_checked

def box12112_19_gram247 : Tree 12 := .split 0 0x0 2 3 (37340539293347) box12112_19_gram248 box12112_19_gram259
private theorem box12112_19_gram247_checked : box12112_19_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram247_run box12112_19_gram247_left_eq box12112_19_gram247_right_eq box12112_19_gram248_checked box12112_19_gram259_checked

private def box12112_19_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram246_right.bind (run row12112Orientation.signs 2 0x76838652))).map Grid.toRows)
private def box12112_19_gram268_run0 : Option (Grid 12) := box12112_19_gram268_run0Rows.map Grid.ofRows
private theorem box12112_19_gram268_run0_eq : (box12112_19_gram246_right.bind (run row12112Orientation.signs 2 0x76838652)) = box12112_19_gram268_run0 := by decide +kernel

private theorem box12112_19_gram268_run : box12112_19_gram246_right.bind (run row12112Orientation.signs 2 0x76838652) = box12112_19_gram268_run0 :=
  box12112_19_gram268_run0_eq

private def box12112_19_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram268_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram268_left : Option (Grid 12) := box12112_19_gram268_leftRows.map Grid.ofRows
private theorem box12112_19_gram268_left_eq : splitChild? row12112Orientation.signs box12112_19_gram268_run0 0 0 2 3 (37340539293347) false = box12112_19_gram268_left := by decide +kernel

private def box12112_19_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram268_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram268_right : Option (Grid 12) := box12112_19_gram268_rightRows.map Grid.ofRows
private theorem box12112_19_gram268_right_eq : splitChild? row12112Orientation.signs box12112_19_gram268_run0 0 0 2 3 (37340539293347) true = box12112_19_gram268_right := by decide +kernel

private def box12112_19_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram268_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a7b5b1a57532b132a1875386a8b5a7b5b873b563b372b832b2635163b37275326532813251325386b276b16576837283726381638632653261322130))).map Grid.toRows)
private def box12112_19_gram269_run0 : Option (Grid 12) := box12112_19_gram269_run0Rows.map Grid.ofRows
private theorem box12112_19_gram269_run0_eq : (box12112_19_gram268_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a7b5b1a57532b132a1875386a8b5a7b5b873b563b372b832b2635163b37275326532813251325386b276b16576837283726381638632653261322130)) = box12112_19_gram269_run0 := by decide +kernel

private def box12112_19_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram269_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_19_gram269_run32 : Option (Grid 12) := box12112_19_gram269_run32Rows.map Grid.ofRows
private theorem box12112_19_gram269_run32_eq : (box12112_19_gram269_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_19_gram269_run32 := by decide +kernel

private theorem box12112_19_gram269_run : box12112_19_gram268_left.bind (run row12112Orientation.signs 33 0x51baa1b8a187a7b5b1a57532b132a1875386a8b5a7b5b873b563b372b832b2635163b37275326532813251325386b276b16576837283726381638632653261322130) = box12112_19_gram269_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a187a7b5b1a57532b132a1875386a8b5a7b5b873b563b372b832b2635163b37275326532813251325386b276b16576837283726381638632653261322130 box12112_19_gram269_run0_eq (box12112_19_gram269_run32_eq)

def box12112_19_gram269 : Tree 12 := .close 33 0x51baa1b8a187a7b5b1a57532b132a1875386a8b5a7b5b873b563b372b832b2635163b37275326532813251325386b276b16576837283726381638632653261322130
private theorem box12112_19_gram269_checked : box12112_19_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram269_run (by decide +kernel)

private def box12112_19_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram268_right.bind (run row12112Orientation.signs 17 0xb832b263b372b873b263b372b263b372b263b372b26372837263b162863261322130))).map Grid.toRows)
private def box12112_19_gram270_run0 : Option (Grid 12) := box12112_19_gram270_run0Rows.map Grid.ofRows
private theorem box12112_19_gram270_run0_eq : (box12112_19_gram268_right.bind (run row12112Orientation.signs 17 0xb832b263b372b873b263b372b263b372b263b372b26372837263b162863261322130)) = box12112_19_gram270_run0 := by decide +kernel

private theorem box12112_19_gram270_run : box12112_19_gram268_right.bind (run row12112Orientation.signs 17 0xb832b263b372b873b263b372b263b372b263b372b26372837263b162863261322130) = box12112_19_gram270_run0 :=
  box12112_19_gram270_run0_eq

private def box12112_19_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram270_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram270_left : Option (Grid 12) := box12112_19_gram270_leftRows.map Grid.ofRows
private theorem box12112_19_gram270_left_eq : splitChild? row12112Orientation.signs box12112_19_gram270_run0 0 0 3 6 (5276488015076) false = box12112_19_gram270_left := by decide +kernel

private def box12112_19_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram270_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram270_right : Option (Grid 12) := box12112_19_gram270_rightRows.map Grid.ofRows
private theorem box12112_19_gram270_right_eq : splitChild? row12112Orientation.signs box12112_19_gram270_run0 0 0 3 6 (5276488015076) true = box12112_19_gram270_right := by decide +kernel

private def box12112_19_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram270_left.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a1526532b1325132a2b15386b1a58673b563b2637263b372a1526532b1325132a2b85386a8b5a28576b3b563b2636532))).map Grid.toRows)
private def box12112_19_gram271_run0 : Option (Grid 12) := box12112_19_gram271_run0Rows.map Grid.ofRows
private theorem box12112_19_gram271_run0_eq : (box12112_19_gram270_left.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a1526532b1325132a2b15386b1a58673b563b2637263b372a1526532b1325132a2b85386a8b5a28576b3b563b2636532)) = box12112_19_gram271_run0 := by decide +kernel

private theorem box12112_19_gram271_run : box12112_19_gram270_left.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a1526532b1325132a2b15386b1a58673b563b2637263b372a1526532b1325132a2b85386a8b5a28576b3b563b2636532) = box12112_19_gram271_run0 :=
  box12112_19_gram271_run0_eq

def box12112_19_gram271 : Tree 12 := .close 28 0x51bab1a5b563b372a1526532b1325132a2b15386b1a58673b563b2637263b372a1526532b1325132a2b85386a8b5a28576b3b563b2636532
private theorem box12112_19_gram271_checked : box12112_19_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram271_run (by decide +kernel)

private def box12112_19_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram270_right.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a1525132a2b85386a8b5b563b26386326532b132))).map Grid.toRows)
private def box12112_19_gram272_run0 : Option (Grid 12) := box12112_19_gram272_run0Rows.map Grid.ofRows
private theorem box12112_19_gram272_run0_eq : (box12112_19_gram270_right.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a1525132a2b85386a8b5b563b26386326532b132)) = box12112_19_gram272_run0 := by decide +kernel

private theorem box12112_19_gram272_run : box12112_19_gram270_right.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a1525132a2b85386a8b5b563b26386326532b132) = box12112_19_gram272_run0 :=
  box12112_19_gram272_run0_eq

def box12112_19_gram272 : Tree 12 := .close 14 0x51bab1a5b563b372a1525132a2b85386a8b5b563b26386326532b132
private theorem box12112_19_gram272_checked : box12112_19_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram272_run (by decide +kernel)

def box12112_19_gram270 : Tree 12 := .split 17 0xb832b263b372b873b263b372b263b372b263b372b26372837263b162863261322130 3 6 (5276488015076) box12112_19_gram271 box12112_19_gram272
private theorem box12112_19_gram270_checked : box12112_19_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram270_run box12112_19_gram270_left_eq box12112_19_gram270_right_eq box12112_19_gram271_checked box12112_19_gram272_checked

def box12112_19_gram268 : Tree 12 := .split 2 0x76838652 2 3 (37340539293347) box12112_19_gram269 box12112_19_gram270
private theorem box12112_19_gram268_checked : box12112_19_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram246_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram268_run box12112_19_gram268_left_eq box12112_19_gram268_right_eq box12112_19_gram269_checked box12112_19_gram270_checked

def box12112_19_gram246 : Tree 12 := .split 4 0x5163516265326132 2 8 (-138624396537689) box12112_19_gram247 box12112_19_gram268
theorem box12112_19_gram246_checked : box12112_19_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram246_run box12112_19_gram246_left_eq box12112_19_gram246_right_eq box12112_19_gram247_checked box12112_19_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
