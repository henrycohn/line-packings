module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram214_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_20_gram254_run0 : Option (Grid 12) := box12112_20_gram254_run0Rows.map Grid.ofRows
private theorem box12112_20_gram254_run0_eq : (box12112_20_gram214_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_20_gram254_run0 := by decide +kernel

private theorem box12112_20_gram254_run : box12112_20_gram214_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_20_gram254_run0 :=
  box12112_20_gram254_run0_eq

private def box12112_20_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram254_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram254_left : Option (Grid 12) := box12112_20_gram254_leftRows.map Grid.ofRows
private theorem box12112_20_gram254_left_eq : splitChild? row12112Orientation.signs box12112_20_gram254_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram254_left := by decide +kernel

private def box12112_20_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram254_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram254_right : Option (Grid 12) := box12112_20_gram254_rightRows.map Grid.ofRows
private theorem box12112_20_gram254_right_eq : splitChild? row12112Orientation.signs box12112_20_gram254_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram254_right := by decide +kernel

private theorem box12112_20_gram255_run : box12112_20_gram254_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram254_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram254_left

private def box12112_20_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram254_left 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram255_left : Option (Grid 12) := box12112_20_gram255_leftRows.map Grid.ofRows
private theorem box12112_20_gram255_left_eq : splitChild? row12112Orientation.signs box12112_20_gram254_left 0 0 2 3 (37750531277426) false = box12112_20_gram255_left := by decide +kernel

private def box12112_20_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram254_left 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram255_right : Option (Grid 12) := box12112_20_gram255_rightRows.map Grid.ofRows
private theorem box12112_20_gram255_right_eq : splitChild? row12112Orientation.signs box12112_20_gram254_left 0 0 2 3 (37750531277426) true = box12112_20_gram255_right := by decide +kernel

private def box12112_20_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram255_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130))).map Grid.toRows)
private def box12112_20_gram256_run0 : Option (Grid 12) := box12112_20_gram256_run0Rows.map Grid.ofRows
private theorem box12112_20_gram256_run0_eq : (box12112_20_gram255_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130)) = box12112_20_gram256_run0 := by decide +kernel

private theorem box12112_20_gram256_run : box12112_20_gram255_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130) = box12112_20_gram256_run0 :=
  box12112_20_gram256_run0_eq

private def box12112_20_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram256_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram256_left : Option (Grid 12) := box12112_20_gram256_leftRows.map Grid.ofRows
private theorem box12112_20_gram256_left_eq : splitChild? row12112Orientation.signs box12112_20_gram256_run0 0 0 3 6 (5707186192698) false = box12112_20_gram256_left := by decide +kernel

private def box12112_20_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram256_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram256_right : Option (Grid 12) := box12112_20_gram256_rightRows.map Grid.ofRows
private theorem box12112_20_gram256_right_eq : splitChild? row12112Orientation.signs box12112_20_gram256_run0 0 0 3 6 (5707186192698) true = box12112_20_gram256_right := by decide +kernel

private def box12112_20_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram256_left.bind (run row12112Orientation.signs 4 0x7563726376326132))).map Grid.toRows)
private def box12112_20_gram257_run0 : Option (Grid 12) := box12112_20_gram257_run0Rows.map Grid.ofRows
private theorem box12112_20_gram257_run0_eq : (box12112_20_gram256_left.bind (run row12112Orientation.signs 4 0x7563726376326132)) = box12112_20_gram257_run0 := by decide +kernel

private theorem box12112_20_gram257_run : box12112_20_gram256_left.bind (run row12112Orientation.signs 4 0x7563726376326132) = box12112_20_gram257_run0 :=
  box12112_20_gram257_run0_eq

private def box12112_20_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram257_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram257_left : Option (Grid 12) := box12112_20_gram257_leftRows.map Grid.ofRows
private theorem box12112_20_gram257_left_eq : splitChild? row12112Orientation.signs box12112_20_gram257_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram257_left := by decide +kernel

private def box12112_20_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram257_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram257_right : Option (Grid 12) := box12112_20_gram257_rightRows.map Grid.ofRows
private theorem box12112_20_gram257_right_eq : splitChild? row12112Orientation.signs box12112_20_gram257_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram257_right := by decide +kernel

private def box12112_20_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram257_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b3727285b165b2637532728572835082))).map Grid.toRows)
private def box12112_20_gram258_run0 : Option (Grid 12) := box12112_20_gram258_run0Rows.map Grid.ofRows
private theorem box12112_20_gram258_run0_eq : (box12112_20_gram257_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b3727285b165b2637532728572835082)) = box12112_20_gram258_run0 := by decide +kernel

private theorem box12112_20_gram258_run : box12112_20_gram257_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b3727285b165b2637532728572835082) = box12112_20_gram258_run0 :=
  box12112_20_gram258_run0_eq

private def box12112_20_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram258_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram258_left : Option (Grid 12) := box12112_20_gram258_leftRows.map Grid.ofRows
private theorem box12112_20_gram258_left_eq : splitChild? row12112Orientation.signs box12112_20_gram258_run0 0 0 2 3 (31078125070838) false = box12112_20_gram258_left := by decide +kernel

private def box12112_20_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram258_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram258_right : Option (Grid 12) := box12112_20_gram258_rightRows.map Grid.ofRows
private theorem box12112_20_gram258_right_eq : splitChild? row12112Orientation.signs box12112_20_gram258_run0 0 0 2 3 (31078125070838) true = box12112_20_gram258_right := by decide +kernel

private def box12112_20_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram258_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b563b372b832b432b1324251431054bab563b263b372b432813242514051421054ba7283b563b26381635163b37286326532613251322130))).map Grid.toRows)
private def box12112_20_gram259_run0 : Option (Grid 12) := box12112_20_gram259_run0Rows.map Grid.ofRows
private theorem box12112_20_gram259_run0_eq : (box12112_20_gram258_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b563b372b832b432b1324251431054bab563b263b372b432813242514051421054ba7283b563b26381635163b37286326532613251322130)) = box12112_20_gram259_run0 := by decide +kernel

private def box12112_20_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram259_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_20_gram259_run32 : Option (Grid 12) := box12112_20_gram259_run32Rows.map Grid.ofRows
private theorem box12112_20_gram259_run32_eq : (box12112_20_gram259_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_20_gram259_run32 := by decide +kernel

private theorem box12112_20_gram259_run : box12112_20_gram258_left.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a4a154b563b372b832b432b1324251431054bab563b263b372b432813242514051421054ba7283b563b26381635163b37286326532613251322130) = box12112_20_gram259_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a4a154b563b372b832b432b1324251431054bab563b263b372b432813242514051421054ba7283b563b26381635163b37286326532613251322130 box12112_20_gram259_run0_eq (box12112_20_gram259_run32_eq)

def box12112_20_gram259 : Tree 12 := .close 33 0x51baa1b8a8b5b1a4a154b563b372b832b432b1324251431054bab563b263b372b432813242514051421054ba7283b563b26381635163b37286326532613251322130
private theorem box12112_20_gram259_checked : box12112_20_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram258_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram259_run (by decide +kernel)

private def box12112_20_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram258_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram260_run0 : Option (Grid 12) := box12112_20_gram260_run0Rows.map Grid.ofRows
private theorem box12112_20_gram260_run0_eq : (box12112_20_gram258_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_20_gram260_run0 := by decide +kernel

private theorem box12112_20_gram260_run : box12112_20_gram258_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_20_gram260_run0 :=
  box12112_20_gram260_run0_eq

def box12112_20_gram260 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_20_gram260_checked : box12112_20_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram258_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram260_run (by decide +kernel)

def box12112_20_gram258 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b3727285b165b2637532728572835082 2 3 (31078125070838) box12112_20_gram259 box12112_20_gram260
private theorem box12112_20_gram258_checked : box12112_20_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram257_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram258_run box12112_20_gram258_left_eq box12112_20_gram258_right_eq box12112_20_gram259_checked box12112_20_gram260_checked

private def box12112_20_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram257_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b4324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b7a7b5a285b563b2635163b3727532653251325386b263b163b3726532b276768372838632))).map Grid.toRows)
private def box12112_20_gram261_run0 : Option (Grid 12) := box12112_20_gram261_run0Rows.map Grid.ofRows
private theorem box12112_20_gram261_run0_eq : (box12112_20_gram257_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b4324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b7a7b5a285b563b2635163b3727532653251325386b263b163b3726532b276768372838632)) = box12112_20_gram261_run0 := by decide +kernel

private def box12112_20_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram261_run0.bind (run row12112Orientation.signs 13 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b432))).map Grid.toRows)
private def box12112_20_gram261_run32 : Option (Grid 12) := box12112_20_gram261_run32Rows.map Grid.ofRows
private theorem box12112_20_gram261_run32_eq : (box12112_20_gram261_run0.bind (run row12112Orientation.signs 13 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b432)) = box12112_20_gram261_run32 := by decide +kernel

private theorem box12112_20_gram261_run : box12112_20_gram257_right.bind (run row12112Orientation.signs 45 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b4324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b7a7b5a285b563b2635163b3727532653251325386b263b163b3726532b276768372838632) = box12112_20_gram261_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b4324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b7a7b5a285b563b2635163b3727532653251325386b263b163b3726532b276768372838632 box12112_20_gram261_run0_eq (box12112_20_gram261_run32_eq)

def box12112_20_gram261 : Tree 12 := .close 45 0xb1a4b432b132a1324251a341431054baa3b542a543b2a152b4324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b7a7b5a285b563b2635163b3727532653251325386b263b163b3726532b276768372838632
private theorem box12112_20_gram261_checked : box12112_20_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram261_run (by decide +kernel)

def box12112_20_gram257 : Tree 12 := .split 4 0x7563726376326132 2 8 (-150397822255977) box12112_20_gram258 box12112_20_gram261
private theorem box12112_20_gram257_checked : box12112_20_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram257_run box12112_20_gram257_left_eq box12112_20_gram257_right_eq box12112_20_gram258_checked box12112_20_gram261_checked

private def box12112_20_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram256_right.bind (run row12112Orientation.signs 13 0xb263b372b263b37272857532728575327285b1657563b2636132))).map Grid.toRows)
private def box12112_20_gram262_run0 : Option (Grid 12) := box12112_20_gram262_run0Rows.map Grid.ofRows
private theorem box12112_20_gram262_run0_eq : (box12112_20_gram256_right.bind (run row12112Orientation.signs 13 0xb263b372b263b37272857532728575327285b1657563b2636132)) = box12112_20_gram262_run0 := by decide +kernel

private theorem box12112_20_gram262_run : box12112_20_gram256_right.bind (run row12112Orientation.signs 13 0xb263b372b263b37272857532728575327285b1657563b2636132) = box12112_20_gram262_run0 :=
  box12112_20_gram262_run0_eq

private def box12112_20_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram262_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram262_left : Option (Grid 12) := box12112_20_gram262_leftRows.map Grid.ofRows
private theorem box12112_20_gram262_left_eq : splitChild? row12112Orientation.signs box12112_20_gram262_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram262_left := by decide +kernel

private def box12112_20_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram262_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram262_right : Option (Grid 12) := box12112_20_gram262_rightRows.map Grid.ofRows
private theorem box12112_20_gram262_right_eq : splitChild? row12112Orientation.signs box12112_20_gram262_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram262_right := by decide +kernel

private def box12112_20_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram262_left.bind (run row12112Orientation.signs 7 0xb3727285b263753272835082b372))).map Grid.toRows)
private def box12112_20_gram263_run0 : Option (Grid 12) := box12112_20_gram263_run0Rows.map Grid.ofRows
private theorem box12112_20_gram263_run0_eq : (box12112_20_gram262_left.bind (run row12112Orientation.signs 7 0xb3727285b263753272835082b372)) = box12112_20_gram263_run0 := by decide +kernel

private theorem box12112_20_gram263_run : box12112_20_gram262_left.bind (run row12112Orientation.signs 7 0xb3727285b263753272835082b372) = box12112_20_gram263_run0 :=
  box12112_20_gram263_run0_eq

private def box12112_20_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram263_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram263_left : Option (Grid 12) := box12112_20_gram263_leftRows.map Grid.ofRows
private theorem box12112_20_gram263_left_eq : splitChild? row12112Orientation.signs box12112_20_gram263_run0 0 0 2 3 (31078125070838) false = box12112_20_gram263_left := by decide +kernel

private def box12112_20_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram263_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram263_right : Option (Grid 12) := box12112_20_gram263_rightRows.map Grid.ofRows
private theorem box12112_20_gram263_right_eq : splitChild? row12112Orientation.signs box12112_20_gram263_run0 0 0 2 3 (31078125070838) true = box12112_20_gram263_right := by decide +kernel

private def box12112_20_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram263_left.bind (run row12112Orientation.signs 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_20_gram264_run0 : Option (Grid 12) := box12112_20_gram264_run0Rows.map Grid.ofRows
private theorem box12112_20_gram264_run0_eq : (box12112_20_gram263_left.bind (run row12112Orientation.signs 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130)) = box12112_20_gram264_run0 := by decide +kernel

private theorem box12112_20_gram264_run : box12112_20_gram263_left.bind (run row12112Orientation.signs 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130) = box12112_20_gram264_run0 :=
  box12112_20_gram264_run0_eq

def box12112_20_gram264 : Tree 12 := .close 27 0xb1a4a152b432b13242314310a2b8a8b5b873b563b26343b2b372b83242514051421054ba7283b563b2635163b3726532613251322130
private theorem box12112_20_gram264_checked : box12112_20_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram263_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram264_run (by decide +kernel)

private def box12112_20_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram263_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram265_run0 : Option (Grid 12) := box12112_20_gram265_run0Rows.map Grid.ofRows
private theorem box12112_20_gram265_run0_eq : (box12112_20_gram263_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_20_gram265_run0 := by decide +kernel

private theorem box12112_20_gram265_run : box12112_20_gram263_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_20_gram265_run0 :=
  box12112_20_gram265_run0_eq

def box12112_20_gram265 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_20_gram265_checked : box12112_20_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram265_run (by decide +kernel)

def box12112_20_gram263 : Tree 12 := .split 7 0xb3727285b263753272835082b372 2 3 (31078125070838) box12112_20_gram264 box12112_20_gram265
private theorem box12112_20_gram263_checked : box12112_20_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram262_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram263_run box12112_20_gram263_left_eq box12112_20_gram263_right_eq box12112_20_gram264_checked box12112_20_gram265_checked

private def box12112_20_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram262_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632))).map Grid.toRows)
private def box12112_20_gram266_run0 : Option (Grid 12) := box12112_20_gram266_run0Rows.map Grid.ofRows
private theorem box12112_20_gram266_run0_eq : (box12112_20_gram262_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632)) = box12112_20_gram266_run0 := by decide +kernel

private theorem box12112_20_gram266_run : box12112_20_gram262_right.bind (run row12112Orientation.signs 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632) = box12112_20_gram266_run0 :=
  box12112_20_gram266_run0_eq

def box12112_20_gram266 : Tree 12 := .close 30 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a152b832b132a2b8a8b5a285b873b863b563b263b37265328132513253867283b26381635163b3728632
private theorem box12112_20_gram266_checked : box12112_20_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram266_run (by decide +kernel)

def box12112_20_gram262 : Tree 12 := .split 13 0xb263b372b263b37272857532728575327285b1657563b2636132 2 8 (-150397822255977) box12112_20_gram263 box12112_20_gram266
private theorem box12112_20_gram262_checked : box12112_20_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram262_run box12112_20_gram262_left_eq box12112_20_gram262_right_eq box12112_20_gram263_checked box12112_20_gram266_checked

def box12112_20_gram256 : Tree 12 := .split 6 0x421076837283865265322130 3 6 (5707186192698) box12112_20_gram257 box12112_20_gram262
private theorem box12112_20_gram256_checked : box12112_20_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram256_run box12112_20_gram256_left_eq box12112_20_gram256_right_eq box12112_20_gram257_checked box12112_20_gram262_checked

private def box12112_20_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram255_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575217285752172837263b162613251322130))).map Grid.toRows)
private def box12112_20_gram267_run0 : Option (Grid 12) := box12112_20_gram267_run0Rows.map Grid.ofRows
private theorem box12112_20_gram267_run0_eq : (box12112_20_gram255_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575217285752172837263b162613251322130)) = box12112_20_gram267_run0 := by decide +kernel

private theorem box12112_20_gram267_run : box12112_20_gram255_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575217285752172837263b162613251322130) = box12112_20_gram267_run0 :=
  box12112_20_gram267_run0_eq

private def box12112_20_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram267_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram267_left : Option (Grid 12) := box12112_20_gram267_leftRows.map Grid.ofRows
private theorem box12112_20_gram267_left_eq : splitChild? row12112Orientation.signs box12112_20_gram267_run0 0 0 3 6 (5707186192698) false = box12112_20_gram267_left := by decide +kernel

private def box12112_20_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram267_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram267_right : Option (Grid 12) := box12112_20_gram267_rightRows.map Grid.ofRows
private theorem box12112_20_gram267_right_eq : splitChild? row12112Orientation.signs box12112_20_gram267_run0 0 0 3 6 (5707186192698) true = box12112_20_gram267_right := by decide +kernel

private def box12112_20_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram267_left.bind (run row12112Orientation.signs 4 0x5032867350636032))).map Grid.toRows)
private def box12112_20_gram268_run0 : Option (Grid 12) := box12112_20_gram268_run0Rows.map Grid.ofRows
private theorem box12112_20_gram268_run0_eq : (box12112_20_gram267_left.bind (run row12112Orientation.signs 4 0x5032867350636032)) = box12112_20_gram268_run0 := by decide +kernel

private theorem box12112_20_gram268_run : box12112_20_gram267_left.bind (run row12112Orientation.signs 4 0x5032867350636032) = box12112_20_gram268_run0 :=
  box12112_20_gram268_run0_eq

private def box12112_20_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram268_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram268_left : Option (Grid 12) := box12112_20_gram268_leftRows.map Grid.ofRows
private theorem box12112_20_gram268_left_eq : splitChild? row12112Orientation.signs box12112_20_gram268_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram268_left := by decide +kernel

private def box12112_20_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram268_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram268_right : Option (Grid 12) := box12112_20_gram268_rightRows.map Grid.ofRows
private theorem box12112_20_gram268_right_eq : splitChild? row12112Orientation.signs box12112_20_gram268_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram268_right := by decide +kernel

private def box12112_20_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram268_left.bind (run row12112Orientation.signs 32 0x61946481869064806198819690866132849186908193918386739362763292719071928672859183867370639362906280527632753271329271928672857683728386328132))).map Grid.toRows)
private def box12112_20_gram269_run0 : Option (Grid 12) := box12112_20_gram269_run0Rows.map Grid.ofRows
private theorem box12112_20_gram269_run0_eq : (box12112_20_gram268_left.bind (run row12112Orientation.signs 32 0x61946481869064806198819690866132849186908193918386739362763292719071928672859183867370639362906280527632753271329271928672857683728386328132)) = box12112_20_gram269_run0 := by decide +kernel

private def box12112_20_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram269_run0.bind (run row12112Orientation.signs 3 0x619464818690))).map Grid.toRows)
private def box12112_20_gram269_run32 : Option (Grid 12) := box12112_20_gram269_run32Rows.map Grid.ofRows
private theorem box12112_20_gram269_run32_eq : (box12112_20_gram269_run0.bind (run row12112Orientation.signs 3 0x619464818690)) = box12112_20_gram269_run32 := by decide +kernel

private theorem box12112_20_gram269_run : box12112_20_gram268_left.bind (run row12112Orientation.signs 35 0x61946481869064806198819690866132849186908193918386739362763292719071928672859183867370639362906280527632753271329271928672857683728386328132) = box12112_20_gram269_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x61946481869064806198819690866132849186908193918386739362763292719071928672859183867370639362906280527632753271329271928672857683728386328132 box12112_20_gram269_run0_eq (box12112_20_gram269_run32_eq)

def box12112_20_gram269 : Tree 12 := .close 35 0x61946481869064806198819690866132849186908193918386739362763292719071928672859183867370639362906280527632753271329271928672857683728386328132
private theorem box12112_20_gram269_checked : box12112_20_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram269_run (by decide +kernel)

private def box12112_20_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram268_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b263))).map Grid.toRows)
private def box12112_20_gram270_run0 : Option (Grid 12) := box12112_20_gram270_run0Rows.map Grid.ofRows
private theorem box12112_20_gram270_run0_eq : (box12112_20_gram268_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b263)) = box12112_20_gram270_run0 := by decide +kernel

private theorem box12112_20_gram270_run : box12112_20_gram268_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b263) = box12112_20_gram270_run0 :=
  box12112_20_gram270_run0_eq

private def box12112_20_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram270_run0 0 0 2 3 (44422937484014) false).map Grid.toRows)
private def box12112_20_gram270_left : Option (Grid 12) := box12112_20_gram270_leftRows.map Grid.ofRows
private theorem box12112_20_gram270_left_eq : splitChild? row12112Orientation.signs box12112_20_gram270_run0 0 0 2 3 (44422937484014) false = box12112_20_gram270_left := by decide +kernel

private def box12112_20_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram270_run0 0 0 2 3 (44422937484014) true).map Grid.toRows)
private def box12112_20_gram270_right : Option (Grid 12) := box12112_20_gram270_rightRows.map Grid.ofRows
private theorem box12112_20_gram270_right_eq : splitChild? row12112Orientation.signs box12112_20_gram270_run0 0 0 2 3 (44422937484014) true = box12112_20_gram270_right := by decide +kernel

private def box12112_20_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram270_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram271_run0 : Option (Grid 12) := box12112_20_gram271_run0Rows.map Grid.ofRows
private theorem box12112_20_gram271_run0_eq : (box12112_20_gram270_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_20_gram271_run0 := by decide +kernel

private theorem box12112_20_gram271_run : box12112_20_gram270_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_20_gram271_run0 :=
  box12112_20_gram271_run0_eq

def box12112_20_gram271 : Tree 12 := .close 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_20_gram271_checked : box12112_20_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram271_run (by decide +kernel)

private def box12112_20_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram270_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram272_run0 : Option (Grid 12) := box12112_20_gram272_run0Rows.map Grid.ofRows
private theorem box12112_20_gram272_run0_eq : (box12112_20_gram270_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_20_gram272_run0 := by decide +kernel

private theorem box12112_20_gram272_run : box12112_20_gram270_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_20_gram272_run0 :=
  box12112_20_gram272_run0_eq

def box12112_20_gram272 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_20_gram272_checked : box12112_20_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram272_run (by decide +kernel)

def box12112_20_gram270 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b263 2 3 (44422937484014) box12112_20_gram271 box12112_20_gram272
private theorem box12112_20_gram270_checked : box12112_20_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram270_run box12112_20_gram270_left_eq box12112_20_gram270_right_eq box12112_20_gram271_checked box12112_20_gram272_checked

def box12112_20_gram268 : Tree 12 := .split 4 0x5032867350636032 2 8 (-150397822255977) box12112_20_gram269 box12112_20_gram270
private theorem box12112_20_gram268_checked : box12112_20_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram268_run box12112_20_gram268_left_eq box12112_20_gram268_right_eq box12112_20_gram269_checked box12112_20_gram270_checked

private def box12112_20_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram267_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_20_gram273_run0 : Option (Grid 12) := box12112_20_gram273_run0Rows.map Grid.ofRows
private theorem box12112_20_gram273_run0_eq : (box12112_20_gram267_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_20_gram273_run0 := by decide +kernel

private theorem box12112_20_gram273_run : box12112_20_gram267_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_20_gram273_run0 :=
  box12112_20_gram273_run0_eq

private def box12112_20_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram273_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram273_left : Option (Grid 12) := box12112_20_gram273_leftRows.map Grid.ofRows
private theorem box12112_20_gram273_left_eq : splitChild? row12112Orientation.signs box12112_20_gram273_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram273_left := by decide +kernel

private def box12112_20_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram273_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram273_right : Option (Grid 12) := box12112_20_gram273_rightRows.map Grid.ofRows
private theorem box12112_20_gram273_right_eq : splitChild? row12112Orientation.signs box12112_20_gram273_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram273_right := by decide +kernel

private def box12112_20_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram273_left.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_20_gram274_run0 : Option (Grid 12) := box12112_20_gram274_run0Rows.map Grid.ofRows
private theorem box12112_20_gram274_run0_eq : (box12112_20_gram273_left.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132)) = box12112_20_gram274_run0 := by decide +kernel

private theorem box12112_20_gram274_run : box12112_20_gram273_left.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132) = box12112_20_gram274_run0 :=
  box12112_20_gram274_run0_eq

def box12112_20_gram274 : Tree 12 := .close 11 0xb1a2a152a2b1a25151bab1a5a1949183b563b1328132
private theorem box12112_20_gram274_checked : box12112_20_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram274_run (by decide +kernel)

private def box12112_20_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram273_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b37293627532b132927172859183b263b372753271327285b2638132))).map Grid.toRows)
private def box12112_20_gram275_run0 : Option (Grid 12) := box12112_20_gram275_run0Rows.map Grid.ofRows
private theorem box12112_20_gram275_run0_eq : (box12112_20_gram273_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b37293627532b132927172859183b263b372753271327285b2638132)) = box12112_20_gram275_run0 := by decide +kernel

private def box12112_20_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram275_run0.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183b563b3729362))).map Grid.toRows)
private def box12112_20_gram275_run32 : Option (Grid 12) := box12112_20_gram275_run32Rows.map Grid.ofRows
private theorem box12112_20_gram275_run32_eq : (box12112_20_gram275_run0.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183b563b3729362)) = box12112_20_gram275_run32 := by decide +kernel

private theorem box12112_20_gram275_run : box12112_20_gram273_right.bind (run row12112Orientation.signs 39 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b37293627532b132927172859183b263b372753271327285b2638132) = box12112_20_gram275_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b37293627532b132927172859183b263b372753271327285b2638132 box12112_20_gram275_run0_eq (box12112_20_gram275_run32_eq)

def box12112_20_gram275 : Tree 12 := .close 39 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b37293627532b132927172859183b263b372753271327285b2638132
private theorem box12112_20_gram275_checked : box12112_20_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram275_run (by decide +kernel)

def box12112_20_gram273 : Tree 12 := .split 17 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-150397822255977) box12112_20_gram274 box12112_20_gram275
private theorem box12112_20_gram273_checked : box12112_20_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram273_run box12112_20_gram273_left_eq box12112_20_gram273_right_eq box12112_20_gram274_checked box12112_20_gram275_checked

def box12112_20_gram267 : Tree 12 := .split 14 0x7285753272857532728575217285752172837263b162613251322130 3 6 (5707186192698) box12112_20_gram268 box12112_20_gram273
private theorem box12112_20_gram267_checked : box12112_20_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram267_run box12112_20_gram267_left_eq box12112_20_gram267_right_eq box12112_20_gram268_checked box12112_20_gram273_checked

def box12112_20_gram255 : Tree 12 := .split 0 0x0 2 3 (37750531277426) box12112_20_gram256 box12112_20_gram267
private theorem box12112_20_gram255_checked : box12112_20_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram255_run box12112_20_gram255_left_eq box12112_20_gram255_right_eq box12112_20_gram256_checked box12112_20_gram267_checked

private def box12112_20_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram254_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_20_gram276_run0 : Option (Grid 12) := box12112_20_gram276_run0Rows.map Grid.ofRows
private theorem box12112_20_gram276_run0_eq : (box12112_20_gram254_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_20_gram276_run0 := by decide +kernel

private theorem box12112_20_gram276_run : box12112_20_gram254_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_20_gram276_run0 :=
  box12112_20_gram276_run0_eq

private def box12112_20_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram276_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram276_left : Option (Grid 12) := box12112_20_gram276_leftRows.map Grid.ofRows
private theorem box12112_20_gram276_left_eq : splitChild? row12112Orientation.signs box12112_20_gram276_run0 0 0 2 3 (37750531277426) false = box12112_20_gram276_left := by decide +kernel

private def box12112_20_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram276_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram276_right : Option (Grid 12) := box12112_20_gram276_rightRows.map Grid.ofRows
private theorem box12112_20_gram276_right_eq : splitChild? row12112Orientation.signs box12112_20_gram276_run0 0 0 2 3 (37750531277426) true = box12112_20_gram276_right := by decide +kernel

private def box12112_20_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram276_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b5637563b372a152b83275326532b1325132a2b8a8b576b3b873b563b263b372b832b2635163b37281325386b276b16576837283726381638632653261322130))).map Grid.toRows)
private def box12112_20_gram277_run0 : Option (Grid 12) := box12112_20_gram277_run0Rows.map Grid.ofRows
private theorem box12112_20_gram277_run0_eq : (box12112_20_gram276_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b5637563b372a152b83275326532b1325132a2b8a8b576b3b873b563b263b372b832b2635163b37281325386b276b16576837283726381638632653261322130)) = box12112_20_gram277_run0 := by decide +kernel

private def box12112_20_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram277_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a187a8b5a7b5b1a5b873))).map Grid.toRows)
private def box12112_20_gram277_run32 : Option (Grid 12) := box12112_20_gram277_run32Rows.map Grid.ofRows
private theorem box12112_20_gram277_run32_eq : (box12112_20_gram277_run0.bind (run row12112Orientation.signs 7 0x51baa1b8a187a8b5a7b5b1a5b873)) = box12112_20_gram277_run32 := by decide +kernel

private theorem box12112_20_gram277_run : box12112_20_gram276_left.bind (run row12112Orientation.signs 39 0x51baa1b8a187a8b5a7b5b1a5b873b5637563b372a152b83275326532b1325132a2b8a8b576b3b873b563b263b372b832b2635163b37281325386b276b16576837283726381638632653261322130) = box12112_20_gram277_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa1b8a187a8b5a7b5b1a5b873b5637563b372a152b83275326532b1325132a2b8a8b576b3b873b563b263b372b832b2635163b37281325386b276b16576837283726381638632653261322130 box12112_20_gram277_run0_eq (box12112_20_gram277_run32_eq)

def box12112_20_gram277 : Tree 12 := .close 39 0x51baa1b8a187a8b5a7b5b1a5b873b5637563b372a152b83275326532b1325132a2b8a8b576b3b873b563b263b372b832b2635163b37281325386b276b16576837283726381638632653261322130
private theorem box12112_20_gram277_checked : box12112_20_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram276_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram277_run (by decide +kernel)

private def box12112_20_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram276_right.bind (run row12112Orientation.signs 23 0x76b3b263b372b263b372b263b372b263b372b263b372b263813272837263816386327683b1628652653261322130))).map Grid.toRows)
private def box12112_20_gram278_run0 : Option (Grid 12) := box12112_20_gram278_run0Rows.map Grid.ofRows
private theorem box12112_20_gram278_run0_eq : (box12112_20_gram276_right.bind (run row12112Orientation.signs 23 0x76b3b263b372b263b372b263b372b263b372b263b372b263813272837263816386327683b1628652653261322130)) = box12112_20_gram278_run0 := by decide +kernel

private theorem box12112_20_gram278_run : box12112_20_gram276_right.bind (run row12112Orientation.signs 23 0x76b3b263b372b263b372b263b372b263b372b263b372b263813272837263816386327683b1628652653261322130) = box12112_20_gram278_run0 :=
  box12112_20_gram278_run0_eq

private def box12112_20_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram278_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram278_left : Option (Grid 12) := box12112_20_gram278_leftRows.map Grid.ofRows
private theorem box12112_20_gram278_left_eq : splitChild? row12112Orientation.signs box12112_20_gram278_run0 0 0 3 6 (5707186192698) false = box12112_20_gram278_left := by decide +kernel

private def box12112_20_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram278_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram278_right : Option (Grid 12) := box12112_20_gram278_rightRows.map Grid.ofRows
private theorem box12112_20_gram278_right_eq : splitChild? row12112Orientation.signs box12112_20_gram278_run0 0 0 3 6 (5707186192698) true = box12112_20_gram278_right := by decide +kernel

private def box12112_20_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram278_left.bind (run row12112Orientation.signs 28 0x81528132825151baa152b132a2b1b1a5b563b263b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b83265325386a28576b3))).map Grid.toRows)
private def box12112_20_gram279_run0 : Option (Grid 12) := box12112_20_gram279_run0Rows.map Grid.ofRows
private theorem box12112_20_gram279_run0_eq : (box12112_20_gram278_left.bind (run row12112Orientation.signs 28 0x81528132825151baa152b132a2b1b1a5b563b263b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b83265325386a28576b3)) = box12112_20_gram279_run0 := by decide +kernel

private theorem box12112_20_gram279_run : box12112_20_gram278_left.bind (run row12112Orientation.signs 28 0x81528132825151baa152b132a2b1b1a5b563b263b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b83265325386a28576b3) = box12112_20_gram279_run0 :=
  box12112_20_gram279_run0_eq

def box12112_20_gram279 : Tree 12 := .close 28 0x81528132825151baa152b132a2b1b1a5b563b263b372a1526532b1325132a2b85386a8b5b8738673b563b2637263b83265325386a28576b3
private theorem box12112_20_gram279_checked : box12112_20_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram279_run (by decide +kernel)

private def box12112_20_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram278_right.bind (run row12112Orientation.signs 21 0x325151ba5386b1a5b563b372a1526532b1325132a2b85386a8b5a285b873b563b2637263b83286326532))).map Grid.toRows)
private def box12112_20_gram280_run0 : Option (Grid 12) := box12112_20_gram280_run0Rows.map Grid.ofRows
private theorem box12112_20_gram280_run0_eq : (box12112_20_gram278_right.bind (run row12112Orientation.signs 21 0x325151ba5386b1a5b563b372a1526532b1325132a2b85386a8b5a285b873b563b2637263b83286326532)) = box12112_20_gram280_run0 := by decide +kernel

private theorem box12112_20_gram280_run : box12112_20_gram278_right.bind (run row12112Orientation.signs 21 0x325151ba5386b1a5b563b372a1526532b1325132a2b85386a8b5a285b873b563b2637263b83286326532) = box12112_20_gram280_run0 :=
  box12112_20_gram280_run0_eq

def box12112_20_gram280 : Tree 12 := .close 21 0x325151ba5386b1a5b563b372a1526532b1325132a2b85386a8b5a285b873b563b2637263b83286326532
private theorem box12112_20_gram280_checked : box12112_20_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram280_run (by decide +kernel)

def box12112_20_gram278 : Tree 12 := .split 23 0x76b3b263b372b263b372b263b372b263b372b263b372b263813272837263816386327683b1628652653261322130 3 6 (5707186192698) box12112_20_gram279 box12112_20_gram280
private theorem box12112_20_gram278_checked : box12112_20_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram278_run box12112_20_gram278_left_eq box12112_20_gram278_right_eq box12112_20_gram279_checked box12112_20_gram280_checked

def box12112_20_gram276 : Tree 12 := .split 1 0x8652 2 3 (37750531277426) box12112_20_gram277 box12112_20_gram278
private theorem box12112_20_gram276_checked : box12112_20_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram276_run box12112_20_gram276_left_eq box12112_20_gram276_right_eq box12112_20_gram277_checked box12112_20_gram278_checked

def box12112_20_gram254 : Tree 12 := .split 4 0x5163516265326132 2 8 (-138943994674911) box12112_20_gram255 box12112_20_gram276
theorem box12112_20_gram254_checked : box12112_20_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram214_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram254_run box12112_20_gram254_left_eq box12112_20_gram254_right_eq box12112_20_gram255_checked box12112_20_gram276_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
