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
private def box12112_19_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram543_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_19_gram544_run0 : Option (Grid 12) := box12112_19_gram544_run0Rows.map Grid.ofRows
private theorem box12112_19_gram544_run0_eq : (box12112_19_gram543_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_19_gram544_run0 := by decide +kernel

private theorem box12112_19_gram544_run : box12112_19_gram543_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_19_gram544_run0 :=
  box12112_19_gram544_run0_eq

private def box12112_19_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram544_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram544_left : Option (Grid 12) := box12112_19_gram544_leftRows.map Grid.ofRows
private theorem box12112_19_gram544_left_eq : splitChild? row12112Orientation.signs box12112_19_gram544_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram544_left := by decide +kernel

private def box12112_19_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram544_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram544_right : Option (Grid 12) := box12112_19_gram544_rightRows.map Grid.ofRows
private theorem box12112_19_gram544_right_eq : splitChild? row12112Orientation.signs box12112_19_gram544_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram544_right := by decide +kernel

private theorem box12112_19_gram545_run : box12112_19_gram544_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram544_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram544_left

private def box12112_19_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram544_left 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram545_left : Option (Grid 12) := box12112_19_gram545_leftRows.map Grid.ofRows
private theorem box12112_19_gram545_left_eq : splitChild? row12112Orientation.signs box12112_19_gram544_left 0 0 2 3 (37340539293347) false = box12112_19_gram545_left := by decide +kernel

private def box12112_19_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram544_left 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram545_right : Option (Grid 12) := box12112_19_gram545_rightRows.map Grid.ofRows
private theorem box12112_19_gram545_right_eq : splitChild? row12112Orientation.signs box12112_19_gram544_left 0 0 2 3 (37340539293347) true = box12112_19_gram545_right := by decide +kernel

private def box12112_19_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram545_left.bind (run row12112Orientation.signs 6 0x4210b1657283b56351632130))).map Grid.toRows)
private def box12112_19_gram546_run0 : Option (Grid 12) := box12112_19_gram546_run0Rows.map Grid.ofRows
private theorem box12112_19_gram546_run0_eq : (box12112_19_gram545_left.bind (run row12112Orientation.signs 6 0x4210b1657283b56351632130)) = box12112_19_gram546_run0 := by decide +kernel

private theorem box12112_19_gram546_run : box12112_19_gram545_left.bind (run row12112Orientation.signs 6 0x4210b1657283b56351632130) = box12112_19_gram546_run0 :=
  box12112_19_gram546_run0_eq

private def box12112_19_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram546_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram546_left : Option (Grid 12) := box12112_19_gram546_leftRows.map Grid.ofRows
private theorem box12112_19_gram546_left_eq : splitChild? row12112Orientation.signs box12112_19_gram546_run0 0 0 3 6 (29065400273049) false = box12112_19_gram546_left := by decide +kernel

private def box12112_19_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram546_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram546_right : Option (Grid 12) := box12112_19_gram546_rightRows.map Grid.ofRows
private theorem box12112_19_gram546_right_eq : splitChild? row12112Orientation.signs box12112_19_gram546_run0 0 0 3 6 (29065400273049) true = box12112_19_gram546_right := by decide +kernel

private def box12112_19_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram546_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b2637683865265326132))).map Grid.toRows)
private def box12112_19_gram547_run0 : Option (Grid 12) := box12112_19_gram547_run0Rows.map Grid.ofRows
private theorem box12112_19_gram547_run0_eq : (box12112_19_gram546_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b2637683865265326132)) = box12112_19_gram547_run0 := by decide +kernel

private theorem box12112_19_gram547_run : box12112_19_gram546_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b2637683865265326132) = box12112_19_gram547_run0 :=
  box12112_19_gram547_run0_eq

private def box12112_19_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram547_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram547_left : Option (Grid 12) := box12112_19_gram547_leftRows.map Grid.ofRows
private theorem box12112_19_gram547_left_eq : splitChild? row12112Orientation.signs box12112_19_gram547_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram547_left := by decide +kernel

private def box12112_19_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram547_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram547_right : Option (Grid 12) := box12112_19_gram547_rightRows.map Grid.ofRows
private theorem box12112_19_gram547_right_eq : splitChild? row12112Orientation.signs box12112_19_gram547_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram547_right := by decide +kernel

private def box12112_19_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram547_left.bind (run row12112Orientation.signs 13 0xb263b3727285b263b372753272857532a2857283b2635082b372))).map Grid.toRows)
private def box12112_19_gram548_run0 : Option (Grid 12) := box12112_19_gram548_run0Rows.map Grid.ofRows
private theorem box12112_19_gram548_run0_eq : (box12112_19_gram547_left.bind (run row12112Orientation.signs 13 0xb263b3727285b263b372753272857532a2857283b2635082b372)) = box12112_19_gram548_run0 := by decide +kernel

private theorem box12112_19_gram548_run : box12112_19_gram547_left.bind (run row12112Orientation.signs 13 0xb263b3727285b263b372753272857532a2857283b2635082b372) = box12112_19_gram548_run0 :=
  box12112_19_gram548_run0_eq

private def box12112_19_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram548_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram548_left : Option (Grid 12) := box12112_19_gram548_leftRows.map Grid.ofRows
private theorem box12112_19_gram548_left_eq : splitChild? row12112Orientation.signs box12112_19_gram548_run0 0 0 2 3 (30600929857057) false = box12112_19_gram548_left := by decide +kernel

private def box12112_19_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram548_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram548_right : Option (Grid 12) := box12112_19_gram548_rightRows.map Grid.ofRows
private theorem box12112_19_gram548_right_eq : splitChild? row12112Orientation.signs box12112_19_gram548_run0 0 0 2 3 (30600929857057) true = box12112_19_gram548_right := by decide +kernel

private def box12112_19_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram548_left.bind (run row12112Orientation.signs 32 0xb1a4b432b13242314310a186a8b5b873b563b263a6b243b2b372b8326532813242514051421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130))).map Grid.toRows)
private def box12112_19_gram549_run0 : Option (Grid 12) := box12112_19_gram549_run0Rows.map Grid.ofRows
private theorem box12112_19_gram549_run0_eq : (box12112_19_gram548_left.bind (run row12112Orientation.signs 32 0xb1a4b432b13242314310a186a8b5b873b563b263a6b243b2b372b8326532813242514051421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130)) = box12112_19_gram549_run0 := by decide +kernel

private def box12112_19_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram549_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132))).map Grid.toRows)
private def box12112_19_gram549_run32 : Option (Grid 12) := box12112_19_gram549_run32Rows.map Grid.ofRows
private theorem box12112_19_gram549_run32_eq : (box12112_19_gram549_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132)) = box12112_19_gram549_run32 := by decide +kernel

private theorem box12112_19_gram549_run : box12112_19_gram548_left.bind (run row12112Orientation.signs 35 0xb1a4b432b13242314310a186a8b5b873b563b263a6b243b2b372b8326532813242514051421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130) = box12112_19_gram549_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4b432b13242314310a186a8b5b873b563b263a6b243b2b372b8326532813242514051421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130 box12112_19_gram549_run0_eq (box12112_19_gram549_run32_eq)

def box12112_19_gram549 : Tree 12 := .close 35 0xb1a4b432b13242314310a186a8b5b873b563b263a6b243b2b372b8326532813242514051421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130
private theorem box12112_19_gram549_checked : box12112_19_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram548_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram549_run (by decide +kernel)

private def box12112_19_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram548_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram550_run0 : Option (Grid 12) := box12112_19_gram550_run0Rows.map Grid.ofRows
private theorem box12112_19_gram550_run0_eq : (box12112_19_gram548_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_19_gram550_run0 := by decide +kernel

private theorem box12112_19_gram550_run : box12112_19_gram548_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_19_gram550_run0 :=
  box12112_19_gram550_run0_eq

def box12112_19_gram550 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_19_gram550_checked : box12112_19_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram548_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram550_run (by decide +kernel)

def box12112_19_gram548 : Tree 12 := .split 13 0xb263b3727285b263b372753272857532a2857283b2635082b372 2 3 (30600929857057) box12112_19_gram549 box12112_19_gram550
private theorem box12112_19_gram548_checked : box12112_19_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram547_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram548_run box12112_19_gram548_left_eq box12112_19_gram548_right_eq box12112_19_gram549_checked box12112_19_gram550_checked

private def box12112_19_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram547_right.bind (run row12112Orientation.signs 18 0x51bab1a5a152b132a2b8a8b5b873b863b563b2635163b372513253867283b263b3728632))).map Grid.toRows)
private def box12112_19_gram551_run0 : Option (Grid 12) := box12112_19_gram551_run0Rows.map Grid.ofRows
private theorem box12112_19_gram551_run0_eq : (box12112_19_gram547_right.bind (run row12112Orientation.signs 18 0x51bab1a5a152b132a2b8a8b5b873b863b563b2635163b372513253867283b263b3728632)) = box12112_19_gram551_run0 := by decide +kernel

private theorem box12112_19_gram551_run : box12112_19_gram547_right.bind (run row12112Orientation.signs 18 0x51bab1a5a152b132a2b8a8b5b873b863b563b2635163b372513253867283b263b3728632) = box12112_19_gram551_run0 :=
  box12112_19_gram551_run0_eq

def box12112_19_gram551 : Tree 12 := .close 18 0x51bab1a5a152b132a2b8a8b5b873b863b563b2635163b372513253867283b263b3728632
private theorem box12112_19_gram551_checked : box12112_19_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram547_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram551_run (by decide +kernel)

def box12112_19_gram547 : Tree 12 := .split 9 0xb263b37272857563b2637683865265326132 2 8 (-150100704149381) box12112_19_gram548 box12112_19_gram551
private theorem box12112_19_gram547_checked : box12112_19_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram546_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram547_run box12112_19_gram547_left_eq box12112_19_gram547_right_eq box12112_19_gram548_checked box12112_19_gram551_checked

private def box12112_19_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram546_right.bind (run row12112Orientation.signs 12 0xb263b372b263b37272857563b26376835163865265326132))).map Grid.toRows)
private def box12112_19_gram552_run0 : Option (Grid 12) := box12112_19_gram552_run0Rows.map Grid.ofRows
private theorem box12112_19_gram552_run0_eq : (box12112_19_gram546_right.bind (run row12112Orientation.signs 12 0xb263b372b263b37272857563b26376835163865265326132)) = box12112_19_gram552_run0 := by decide +kernel

private theorem box12112_19_gram552_run : box12112_19_gram546_right.bind (run row12112Orientation.signs 12 0xb263b372b263b37272857563b26376835163865265326132) = box12112_19_gram552_run0 :=
  box12112_19_gram552_run0_eq

private def box12112_19_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram552_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram552_left : Option (Grid 12) := box12112_19_gram552_leftRows.map Grid.ofRows
private theorem box12112_19_gram552_left_eq : splitChild? row12112Orientation.signs box12112_19_gram552_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram552_left := by decide +kernel

private def box12112_19_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram552_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram552_right : Option (Grid 12) := box12112_19_gram552_rightRows.map Grid.ofRows
private theorem box12112_19_gram552_right_eq : splitChild? row12112Orientation.signs box12112_19_gram552_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram552_right := by decide +kernel

private def box12112_19_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram552_left.bind (run row12112Orientation.signs 17 0xa253a3b5b563b263b37254baa3b6b263a6b2b3727285b563b263b3727532a2857283))).map Grid.toRows)
private def box12112_19_gram553_run0 : Option (Grid 12) := box12112_19_gram553_run0Rows.map Grid.ofRows
private theorem box12112_19_gram553_run0_eq : (box12112_19_gram552_left.bind (run row12112Orientation.signs 17 0xa253a3b5b563b263b37254baa3b6b263a6b2b3727285b563b263b3727532a2857283)) = box12112_19_gram553_run0 := by decide +kernel

private theorem box12112_19_gram553_run : box12112_19_gram552_left.bind (run row12112Orientation.signs 17 0xa253a3b5b563b263b37254baa3b6b263a6b2b3727285b563b263b3727532a2857283) = box12112_19_gram553_run0 :=
  box12112_19_gram553_run0_eq

private def box12112_19_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram553_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram553_left : Option (Grid 12) := box12112_19_gram553_leftRows.map Grid.ofRows
private theorem box12112_19_gram553_left_eq : splitChild? row12112Orientation.signs box12112_19_gram553_run0 0 0 2 3 (30600929857057) false = box12112_19_gram553_left := by decide +kernel

private def box12112_19_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram553_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram553_right : Option (Grid 12) := box12112_19_gram553_rightRows.map Grid.ofRows
private theorem box12112_19_gram553_right_eq : splitChild? row12112Orientation.signs box12112_19_gram553_run0 0 0 2 3 (30600929857057) true = box12112_19_gram553_right := by decide +kernel

private def box12112_19_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram553_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b563b263816351635382b37286326532b4326132513242512130))).map Grid.toRows)
private def box12112_19_gram554_run0 : Option (Grid 12) := box12112_19_gram554_run0Rows.map Grid.ofRows
private theorem box12112_19_gram554_run0_eq : (box12112_19_gram553_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b563b263816351635382b37286326532b4326132513242512130)) = box12112_19_gram554_run0 := by decide +kernel

private theorem box12112_19_gram554_run : box12112_19_gram553_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b563b263816351635382b37286326532b4326132513242512130) = box12112_19_gram554_run0 :=
  box12112_19_gram554_run0_eq

def box12112_19_gram554 : Tree 12 := .close 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b563b263816351635382b37286326532b4326132513242512130
private theorem box12112_19_gram554_checked : box12112_19_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram553_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram554_run (by decide +kernel)

private def box12112_19_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram553_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram555_run0 : Option (Grid 12) := box12112_19_gram555_run0Rows.map Grid.ofRows
private theorem box12112_19_gram555_run0_eq : (box12112_19_gram553_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130)) = box12112_19_gram555_run0 := by decide +kernel

private theorem box12112_19_gram555_run : box12112_19_gram553_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130) = box12112_19_gram555_run0 :=
  box12112_19_gram555_run0_eq

def box12112_19_gram555 : Tree 12 := .close 10 0xb1a5a19491839362a152b1328132513292712130
private theorem box12112_19_gram555_checked : box12112_19_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram553_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram555_run (by decide +kernel)

def box12112_19_gram553 : Tree 12 := .split 17 0xa253a3b5b563b263b37254baa3b6b263a6b2b3727285b563b263b3727532a2857283 2 3 (30600929857057) box12112_19_gram554 box12112_19_gram555
private theorem box12112_19_gram553_checked : box12112_19_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram552_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram553_run box12112_19_gram553_left_eq box12112_19_gram553_right_eq box12112_19_gram554_checked box12112_19_gram555_checked

private def box12112_19_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram552_right.bind (run row12112Orientation.signs 28 0xb1a5b132a1325132a231a186a8b5a3b5a385a365b873b863b563b263a6b2b372653281325386a8b5a2857283b873b563b2638163b3728632))).map Grid.toRows)
private def box12112_19_gram556_run0 : Option (Grid 12) := box12112_19_gram556_run0Rows.map Grid.ofRows
private theorem box12112_19_gram556_run0_eq : (box12112_19_gram552_right.bind (run row12112Orientation.signs 28 0xb1a5b132a1325132a231a186a8b5a3b5a385a365b873b863b563b263a6b2b372653281325386a8b5a2857283b873b563b2638163b3728632)) = box12112_19_gram556_run0 := by decide +kernel

private theorem box12112_19_gram556_run : box12112_19_gram552_right.bind (run row12112Orientation.signs 28 0xb1a5b132a1325132a231a186a8b5a3b5a385a365b873b863b563b263a6b2b372653281325386a8b5a2857283b873b563b2638163b3728632) = box12112_19_gram556_run0 :=
  box12112_19_gram556_run0_eq

def box12112_19_gram556 : Tree 12 := .close 28 0xb1a5b132a1325132a231a186a8b5a3b5a385a365b873b863b563b263a6b2b372653281325386a8b5a2857283b873b563b2638163b3728632
private theorem box12112_19_gram556_checked : box12112_19_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram556_run (by decide +kernel)

def box12112_19_gram552 : Tree 12 := .split 12 0xb263b372b263b37272857563b26376835163865265326132 2 8 (-150100704149381) box12112_19_gram553 box12112_19_gram556
private theorem box12112_19_gram552_checked : box12112_19_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram546_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram552_run box12112_19_gram552_left_eq box12112_19_gram552_right_eq box12112_19_gram553_checked box12112_19_gram556_checked

def box12112_19_gram546 : Tree 12 := .split 6 0x4210b1657283b56351632130 3 6 (29065400273049) box12112_19_gram547 box12112_19_gram552
private theorem box12112_19_gram546_checked : box12112_19_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram546_run box12112_19_gram546_left_eq box12112_19_gram546_right_eq box12112_19_gram547_checked box12112_19_gram552_checked

private def box12112_19_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram545_right.bind (run row12112Orientation.signs 16 0x728591727532713272857532728575327285752172857283b162613251322130))).map Grid.toRows)
private def box12112_19_gram557_run0 : Option (Grid 12) := box12112_19_gram557_run0Rows.map Grid.ofRows
private theorem box12112_19_gram557_run0_eq : (box12112_19_gram545_right.bind (run row12112Orientation.signs 16 0x728591727532713272857532728575327285752172857283b162613251322130)) = box12112_19_gram557_run0 := by decide +kernel

private theorem box12112_19_gram557_run : box12112_19_gram545_right.bind (run row12112Orientation.signs 16 0x728591727532713272857532728575327285752172857283b162613251322130) = box12112_19_gram557_run0 :=
  box12112_19_gram557_run0_eq

private def box12112_19_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram557_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram557_left : Option (Grid 12) := box12112_19_gram557_leftRows.map Grid.ofRows
private theorem box12112_19_gram557_left_eq : splitChild? row12112Orientation.signs box12112_19_gram557_run0 0 0 3 6 (29065400273049) false = box12112_19_gram557_left := by decide +kernel

private def box12112_19_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram557_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram557_right : Option (Grid 12) := box12112_19_gram557_rightRows.map Grid.ofRows
private theorem box12112_19_gram557_right_eq : splitChild? row12112Orientation.signs box12112_19_gram557_run0 0 0 3 6 (29065400273049) true = box12112_19_gram557_right := by decide +kernel

private def box12112_19_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram557_left.bind (run row12112Orientation.signs 14 0xb372b563b263b372b263b372b263b372b263b3729362b26365329271))).map Grid.toRows)
private def box12112_19_gram558_run0 : Option (Grid 12) := box12112_19_gram558_run0Rows.map Grid.ofRows
private theorem box12112_19_gram558_run0_eq : (box12112_19_gram557_left.bind (run row12112Orientation.signs 14 0xb372b563b263b372b263b372b263b372b263b3729362b26365329271)) = box12112_19_gram558_run0 := by decide +kernel

private theorem box12112_19_gram558_run : box12112_19_gram557_left.bind (run row12112Orientation.signs 14 0xb372b563b263b372b263b372b263b372b263b3729362b26365329271) = box12112_19_gram558_run0 :=
  box12112_19_gram558_run0_eq

private def box12112_19_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram558_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram558_left : Option (Grid 12) := box12112_19_gram558_leftRows.map Grid.ofRows
private theorem box12112_19_gram558_left_eq : splitChild? row12112Orientation.signs box12112_19_gram558_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram558_left := by decide +kernel

private def box12112_19_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram558_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram558_right : Option (Grid 12) := box12112_19_gram558_rightRows.map Grid.ofRows
private theorem box12112_19_gram558_right_eq : splitChild? row12112Orientation.signs box12112_19_gram558_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram558_right := by decide +kernel

private def box12112_19_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram558_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132))).map Grid.toRows)
private def box12112_19_gram559_run0 : Option (Grid 12) := box12112_19_gram559_run0Rows.map Grid.ofRows
private theorem box12112_19_gram559_run0_eq : (box12112_19_gram558_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132)) = box12112_19_gram559_run0 := by decide +kernel

private theorem box12112_19_gram559_run : box12112_19_gram558_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132) = box12112_19_gram559_run0 :=
  box12112_19_gram559_run0_eq

def box12112_19_gram559 : Tree 12 := .close 11 0xa052a2b1a051502151bab1a5a19491835082b1328132
private theorem box12112_19_gram559_checked : box12112_19_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram558_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram559_run (by decide +kernel)

private def box12112_19_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram558_right.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1527532b1327132a2b1b1a5a1949183b563b263b372936292717285b1328132))).map Grid.toRows)
private def box12112_19_gram560_run0 : Option (Grid 12) := box12112_19_gram560_run0Rows.map Grid.ofRows
private theorem box12112_19_gram560_run0_eq : (box12112_19_gram558_right.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1527532b1327132a2b1b1a5a1949183b563b263b372936292717285b1328132)) = box12112_19_gram560_run0 := by decide +kernel

private theorem box12112_19_gram560_run : box12112_19_gram558_right.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1527532b1327132a2b1b1a5a1949183b563b263b372936292717285b1328132) = box12112_19_gram560_run0 :=
  box12112_19_gram560_run0_eq

def box12112_19_gram560 : Tree 12 := .close 29 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1527532b1327132a2b1b1a5a1949183b563b263b372936292717285b1328132
private theorem box12112_19_gram560_checked : box12112_19_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram560_run (by decide +kernel)

def box12112_19_gram558 : Tree 12 := .split 14 0xb372b563b263b372b263b372b263b372b263b3729362b26365329271 2 8 (-150100704149381) box12112_19_gram559 box12112_19_gram560
private theorem box12112_19_gram558_checked : box12112_19_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram557_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram558_run box12112_19_gram558_left_eq box12112_19_gram558_right_eq box12112_19_gram559_checked box12112_19_gram560_checked

private def box12112_19_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram557_right.bind (run row12112Orientation.signs 17 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_19_gram561_run0 : Option (Grid 12) := box12112_19_gram561_run0Rows.map Grid.ofRows
private theorem box12112_19_gram561_run0_eq : (box12112_19_gram557_right.bind (run row12112Orientation.signs 17 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_19_gram561_run0 := by decide +kernel

private theorem box12112_19_gram561_run : box12112_19_gram557_right.bind (run row12112Orientation.signs 17 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_19_gram561_run0 :=
  box12112_19_gram561_run0_eq

private def box12112_19_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram561_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram561_left : Option (Grid 12) := box12112_19_gram561_leftRows.map Grid.ofRows
private theorem box12112_19_gram561_left_eq : splitChild? row12112Orientation.signs box12112_19_gram561_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram561_left := by decide +kernel

private def box12112_19_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram561_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram561_right : Option (Grid 12) := box12112_19_gram561_rightRows.map Grid.ofRows
private theorem box12112_19_gram561_right_eq : splitChild? row12112Orientation.signs box12112_19_gram561_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram561_right := by decide +kernel

private def box12112_19_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram561_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_19_gram562_run0 : Option (Grid 12) := box12112_19_gram562_run0Rows.map Grid.ofRows
private theorem box12112_19_gram562_run0_eq : (box12112_19_gram561_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_19_gram562_run0 := by decide +kernel

private theorem box12112_19_gram562_run : box12112_19_gram561_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_19_gram562_run0 :=
  box12112_19_gram562_run0_eq

def box12112_19_gram562 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_19_gram562_checked : box12112_19_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram562_run (by decide +kernel)

private def box12112_19_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram561_right.bind (run row12112Orientation.signs 6 0x7285b263b372753271327285))).map Grid.toRows)
private def box12112_19_gram563_run0 : Option (Grid 12) := box12112_19_gram563_run0Rows.map Grid.ofRows
private theorem box12112_19_gram563_run0_eq : (box12112_19_gram561_right.bind (run row12112Orientation.signs 6 0x7285b263b372753271327285)) = box12112_19_gram563_run0 := by decide +kernel

private theorem box12112_19_gram563_run : box12112_19_gram561_right.bind (run row12112Orientation.signs 6 0x7285b263b372753271327285) = box12112_19_gram563_run0 :=
  box12112_19_gram563_run0_eq

private def box12112_19_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram563_run0 0 0 2 3 (44080148729637) false).map Grid.toRows)
private def box12112_19_gram563_left : Option (Grid 12) := box12112_19_gram563_leftRows.map Grid.ofRows
private theorem box12112_19_gram563_left_eq : splitChild? row12112Orientation.signs box12112_19_gram563_run0 0 0 2 3 (44080148729637) false = box12112_19_gram563_left := by decide +kernel

private def box12112_19_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram563_run0 0 0 2 3 (44080148729637) true).map Grid.toRows)
private def box12112_19_gram563_right : Option (Grid 12) := box12112_19_gram563_rightRows.map Grid.ofRows
private theorem box12112_19_gram563_right_eq : splitChild? row12112Orientation.signs box12112_19_gram563_run0 0 0 2 3 (44080148729637) true = box12112_19_gram563_right := by decide +kernel

private def box12112_19_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram563_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_19_gram564_run0 : Option (Grid 12) := box12112_19_gram564_run0Rows.map Grid.ofRows
private theorem box12112_19_gram564_run0_eq : (box12112_19_gram563_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130)) = box12112_19_gram564_run0 := by decide +kernel

private theorem box12112_19_gram564_run : box12112_19_gram563_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130) = box12112_19_gram564_run0 :=
  box12112_19_gram564_run0_eq

def box12112_19_gram564 : Tree 12 := .close 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130
private theorem box12112_19_gram564_checked : box12112_19_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram563_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram564_run (by decide +kernel)

private def box12112_19_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram563_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130))).map Grid.toRows)
private def box12112_19_gram565_run0 : Option (Grid 12) := box12112_19_gram565_run0Rows.map Grid.ofRows
private theorem box12112_19_gram565_run0_eq : (box12112_19_gram563_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130)) = box12112_19_gram565_run0 := by decide +kernel

private theorem box12112_19_gram565_run : box12112_19_gram563_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130) = box12112_19_gram565_run0 :=
  box12112_19_gram565_run0_eq

def box12112_19_gram565 : Tree 12 := .close 6 0xb1a5a1949183813251322130
private theorem box12112_19_gram565_checked : box12112_19_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram563_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram565_run (by decide +kernel)

def box12112_19_gram563 : Tree 12 := .split 6 0x7285b263b372753271327285 2 3 (44080148729637) box12112_19_gram564 box12112_19_gram565
private theorem box12112_19_gram563_checked : box12112_19_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram563_run box12112_19_gram563_left_eq box12112_19_gram563_right_eq box12112_19_gram564_checked box12112_19_gram565_checked

def box12112_19_gram561 : Tree 12 := .split 17 0xb132b563b372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-150100704149381) box12112_19_gram562 box12112_19_gram563
private theorem box12112_19_gram561_checked : box12112_19_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram557_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram561_run box12112_19_gram561_left_eq box12112_19_gram561_right_eq box12112_19_gram562_checked box12112_19_gram563_checked

def box12112_19_gram557 : Tree 12 := .split 16 0x728591727532713272857532728575327285752172857283b162613251322130 3 6 (29065400273049) box12112_19_gram558 box12112_19_gram561
private theorem box12112_19_gram557_checked : box12112_19_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram545_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram557_run box12112_19_gram557_left_eq box12112_19_gram557_right_eq box12112_19_gram558_checked box12112_19_gram561_checked

def box12112_19_gram545 : Tree 12 := .split 0 0x0 2 3 (37340539293347) box12112_19_gram546 box12112_19_gram557
private theorem box12112_19_gram545_checked : box12112_19_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram545_run box12112_19_gram545_left_eq box12112_19_gram545_right_eq box12112_19_gram546_checked box12112_19_gram557_checked

private def box12112_19_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram544_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_19_gram566_run0 : Option (Grid 12) := box12112_19_gram566_run0Rows.map Grid.ofRows
private theorem box12112_19_gram566_run0_eq : (box12112_19_gram544_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_19_gram566_run0 := by decide +kernel

private theorem box12112_19_gram566_run : box12112_19_gram544_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_19_gram566_run0 :=
  box12112_19_gram566_run0_eq

private def box12112_19_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram566_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram566_left : Option (Grid 12) := box12112_19_gram566_leftRows.map Grid.ofRows
private theorem box12112_19_gram566_left_eq : splitChild? row12112Orientation.signs box12112_19_gram566_run0 0 0 2 3 (37340539293347) false = box12112_19_gram566_left := by decide +kernel

private def box12112_19_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram566_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram566_right : Option (Grid 12) := box12112_19_gram566_rightRows.map Grid.ofRows
private theorem box12112_19_gram566_right_eq : splitChild? row12112Orientation.signs box12112_19_gram566_run0 0 0 2 3 (37340539293347) true = box12112_19_gram566_right := by decide +kernel

private def box12112_19_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram566_left.bind (run row12112Orientation.signs 32 0x51baa187a8b5a7b5b1a5b873b5637563b372b832b1325132b3875386a186a8b576b3b873b173b863b563b263b372a632753265328132a3b75386b376b27676837283816351638632653261322130))).map Grid.toRows)
private def box12112_19_gram567_run0 : Option (Grid 12) := box12112_19_gram567_run0Rows.map Grid.ofRows
private theorem box12112_19_gram567_run0_eq : (box12112_19_gram566_left.bind (run row12112Orientation.signs 32 0x51baa187a8b5a7b5b1a5b873b5637563b372b832b1325132b3875386a186a8b576b3b873b173b863b563b263b372a632753265328132a3b75386b376b27676837283816351638632653261322130)) = box12112_19_gram567_run0 := by decide +kernel

private def box12112_19_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram567_run0.bind (run row12112Orientation.signs 7 0x51baa187a8b5a7b5b1a5b873b563))).map Grid.toRows)
private def box12112_19_gram567_run32 : Option (Grid 12) := box12112_19_gram567_run32Rows.map Grid.ofRows
private theorem box12112_19_gram567_run32_eq : (box12112_19_gram567_run0.bind (run row12112Orientation.signs 7 0x51baa187a8b5a7b5b1a5b873b563)) = box12112_19_gram567_run32 := by decide +kernel

private theorem box12112_19_gram567_run : box12112_19_gram566_left.bind (run row12112Orientation.signs 39 0x51baa187a8b5a7b5b1a5b873b5637563b372b832b1325132b3875386a186a8b576b3b873b173b863b563b263b372a632753265328132a3b75386b376b27676837283816351638632653261322130) = box12112_19_gram567_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa187a8b5a7b5b1a5b873b5637563b372b832b1325132b3875386a186a8b576b3b873b173b863b563b263b372a632753265328132a3b75386b376b27676837283816351638632653261322130 box12112_19_gram567_run0_eq (box12112_19_gram567_run32_eq)

def box12112_19_gram567 : Tree 12 := .close 39 0x51baa187a8b5a7b5b1a5b873b5637563b372b832b1325132b3875386a186a8b576b3b873b173b863b563b263b372a632753265328132a3b75386b376b27676837283816351638632653261322130
private theorem box12112_19_gram567_checked : box12112_19_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram566_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram567_run (by decide +kernel)

private def box12112_19_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram566_right.bind (run row12112Orientation.signs 32 0x85328251532151baa152b132a2b1b1a5a265b563b263b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130))).map Grid.toRows)
private def box12112_19_gram568_run0 : Option (Grid 12) := box12112_19_gram568_run0Rows.map Grid.ofRows
private theorem box12112_19_gram568_run0_eq : (box12112_19_gram566_right.bind (run row12112Orientation.signs 32 0x85328251532151baa152b132a2b1b1a5a265b563b263b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130)) = box12112_19_gram568_run0 := by decide +kernel

private def box12112_19_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram568_run0.bind (run row12112Orientation.signs 3 0x853282515321))).map Grid.toRows)
private def box12112_19_gram568_run32 : Option (Grid 12) := box12112_19_gram568_run32Rows.map Grid.ofRows
private theorem box12112_19_gram568_run32_eq : (box12112_19_gram568_run0.bind (run row12112Orientation.signs 3 0x853282515321)) = box12112_19_gram568_run32 := by decide +kernel

private theorem box12112_19_gram568_run : box12112_19_gram566_right.bind (run row12112Orientation.signs 35 0x85328251532151baa152b132a2b1b1a5a265b563b263b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130) = box12112_19_gram568_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x85328251532151baa152b132a2b1b1a5a265b563b263b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130 box12112_19_gram568_run0_eq (box12112_19_gram568_run32_eq)

def box12112_19_gram568 : Tree 12 := .close 35 0x85328251532151baa152b132a2b1b1a5a265b563b263b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130
private theorem box12112_19_gram568_checked : box12112_19_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram568_run (by decide +kernel)

def box12112_19_gram566 : Tree 12 := .split 2 0x72858652 2 3 (37340539293347) box12112_19_gram567 box12112_19_gram568
private theorem box12112_19_gram566_checked : box12112_19_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram544_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram566_run box12112_19_gram566_left_eq box12112_19_gram566_right_eq box12112_19_gram567_checked box12112_19_gram568_checked

def box12112_19_gram544 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-138624396537689) box12112_19_gram545 box12112_19_gram566
theorem box12112_19_gram544_checked : box12112_19_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram543_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram544_run box12112_19_gram544_left_eq box12112_19_gram544_right_eq box12112_19_gram545_checked box12112_19_gram566_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
