module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_21_gram545_run : box12112_21_gram544_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram544_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram544_left

private def box12112_21_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram544_left 0 0 3 6 (41735373854520) false).map Grid.toRows)
private def box12112_21_gram545_left : Option (Grid 12) := box12112_21_gram545_leftRows.map Grid.ofRows
private theorem box12112_21_gram545_left_eq : splitChild? row12112Orientation.signs box12112_21_gram544_left 0 0 3 6 (41735373854520) false = box12112_21_gram545_left := by decide +kernel

private def box12112_21_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram544_left 0 0 3 6 (41735373854520) true).map Grid.toRows)
private def box12112_21_gram545_right : Option (Grid 12) := box12112_21_gram545_rightRows.map Grid.ofRows
private theorem box12112_21_gram545_right_eq : splitChild? row12112Orientation.signs box12112_21_gram544_left 0 0 3 6 (41735373854520) true = box12112_21_gram545_right := by decide +kernel

private theorem box12112_21_gram546_run : box12112_21_gram545_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram545_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram545_left

private def box12112_21_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram545_left 0 0 2 8 (-184989043624473) false).map Grid.toRows)
private def box12112_21_gram546_left : Option (Grid 12) := box12112_21_gram546_leftRows.map Grid.ofRows
private theorem box12112_21_gram546_left_eq : splitChild? row12112Orientation.signs box12112_21_gram545_left 0 0 2 8 (-184989043624473) false = box12112_21_gram546_left := by decide +kernel

private def box12112_21_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram545_left 0 0 2 8 (-184989043624473) true).map Grid.toRows)
private def box12112_21_gram546_right : Option (Grid 12) := box12112_21_gram546_rightRows.map Grid.ofRows
private theorem box12112_21_gram546_right_eq : splitChild? row12112Orientation.signs box12112_21_gram545_left 0 0 2 8 (-184989043624473) true = box12112_21_gram546_right := by decide +kernel

private def box12112_21_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram546_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram547_run0 : Option (Grid 12) := box12112_21_gram547_run0Rows.map Grid.ofRows
private theorem box12112_21_gram547_run0_eq : (box12112_21_gram546_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram547_run0 := by decide +kernel

private theorem box12112_21_gram547_run : box12112_21_gram546_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram547_run0 :=
  box12112_21_gram547_run0_eq

def box12112_21_gram547 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram547_checked : box12112_21_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram546_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram547_run (by decide +kernel)

private theorem box12112_21_gram548_run : box12112_21_gram546_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram546_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram546_right

private def box12112_21_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram546_right 0 0 2 3 (47548255356798) false).map Grid.toRows)
private def box12112_21_gram548_left : Option (Grid 12) := box12112_21_gram548_leftRows.map Grid.ofRows
private theorem box12112_21_gram548_left_eq : splitChild? row12112Orientation.signs box12112_21_gram546_right 0 0 2 3 (47548255356798) false = box12112_21_gram548_left := by decide +kernel

private def box12112_21_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram546_right 0 0 2 3 (47548255356798) true).map Grid.toRows)
private def box12112_21_gram548_right : Option (Grid 12) := box12112_21_gram548_rightRows.map Grid.ofRows
private theorem box12112_21_gram548_right_eq : splitChild? row12112Orientation.signs box12112_21_gram546_right 0 0 2 3 (47548255356798) true = box12112_21_gram548_right := by decide +kernel

private def box12112_21_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram548_left.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_21_gram549_run0 : Option (Grid 12) := box12112_21_gram549_run0Rows.map Grid.ofRows
private theorem box12112_21_gram549_run0_eq : (box12112_21_gram548_left.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_21_gram549_run0 := by decide +kernel

private theorem box12112_21_gram549_run : box12112_21_gram548_left.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_21_gram549_run0 :=
  box12112_21_gram549_run0_eq

private def box12112_21_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram549_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram549_left : Option (Grid 12) := box12112_21_gram549_leftRows.map Grid.ofRows
private theorem box12112_21_gram549_left_eq : splitChild? row12112Orientation.signs box12112_21_gram549_run0 0 0 3 6 (29869923550216) false = box12112_21_gram549_left := by decide +kernel

private def box12112_21_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram549_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram549_right : Option (Grid 12) := box12112_21_gram549_rightRows.map Grid.ofRows
private theorem box12112_21_gram549_right_eq : splitChild? row12112Orientation.signs box12112_21_gram549_run0 0 0 3 6 (29869923550216) true = box12112_21_gram549_right := by decide +kernel

private def box12112_21_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram549_left.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_21_gram550_run0 : Option (Grid 12) := box12112_21_gram550_run0Rows.map Grid.ofRows
private theorem box12112_21_gram550_run0_eq : (box12112_21_gram549_left.bind (run row12112Orientation.signs 1 0x5163)) = box12112_21_gram550_run0 := by decide +kernel

private theorem box12112_21_gram550_run : box12112_21_gram549_left.bind (run row12112Orientation.signs 1 0x5163) = box12112_21_gram550_run0 :=
  box12112_21_gram550_run0_eq

private def box12112_21_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram550_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram550_left : Option (Grid 12) := box12112_21_gram550_leftRows.map Grid.ofRows
private theorem box12112_21_gram550_left_eq : splitChild? row12112Orientation.signs box12112_21_gram550_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram550_left := by decide +kernel

private def box12112_21_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram550_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram550_right : Option (Grid 12) := box12112_21_gram550_rightRows.map Grid.ofRows
private theorem box12112_21_gram550_right_eq : splitChild? row12112Orientation.signs box12112_21_gram550_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram550_right := by decide +kernel

private def box12112_21_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram550_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram551_run0 : Option (Grid 12) := box12112_21_gram551_run0Rows.map Grid.ofRows
private theorem box12112_21_gram551_run0_eq : (box12112_21_gram550_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram551_run0 := by decide +kernel

private theorem box12112_21_gram551_run : box12112_21_gram550_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram551_run0 :=
  box12112_21_gram551_run0_eq

def box12112_21_gram551 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram551_checked : box12112_21_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram550_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram551_run (by decide +kernel)

private def box12112_21_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram550_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_21_gram552_run0 : Option (Grid 12) := box12112_21_gram552_run0Rows.map Grid.ofRows
private theorem box12112_21_gram552_run0_eq : (box12112_21_gram550_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632)) = box12112_21_gram552_run0 := by decide +kernel

private theorem box12112_21_gram552_run : box12112_21_gram550_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632) = box12112_21_gram552_run0 :=
  box12112_21_gram552_run0_eq

private def box12112_21_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram552_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram552_left : Option (Grid 12) := box12112_21_gram552_leftRows.map Grid.ofRows
private theorem box12112_21_gram552_left_eq : splitChild? row12112Orientation.signs box12112_21_gram552_run0 0 0 2 3 (36249428774579) false = box12112_21_gram552_left := by decide +kernel

private def box12112_21_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram552_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram552_right : Option (Grid 12) := box12112_21_gram552_rightRows.map Grid.ofRows
private theorem box12112_21_gram552_right_eq : splitChild? row12112Orientation.signs box12112_21_gram552_run0 0 0 2 3 (36249428774579) true = box12112_21_gram552_right := by decide +kernel

private def box12112_21_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram552_left.bind (run row12112Orientation.signs 32 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251405154ba9586b43271324310b563b263b3724251405154bab563b263b37242107285926572837563b263816351635382b3725062865286326532613251322130))).map Grid.toRows)
private def box12112_21_gram553_run0 : Option (Grid 12) := box12112_21_gram553_run0Rows.map Grid.ofRows
private theorem box12112_21_gram553_run0_eq : (box12112_21_gram552_left.bind (run row12112Orientation.signs 32 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251405154ba9586b43271324310b563b263b3724251405154bab563b263b37242107285926572837563b263816351635382b3725062865286326532613251322130)) = box12112_21_gram553_run0 := by decide +kernel

private def box12112_21_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram553_run0.bind (run row12112Orientation.signs 25 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251))).map Grid.toRows)
private def box12112_21_gram553_run32 : Option (Grid 12) := box12112_21_gram553_run32Rows.map Grid.ofRows
private theorem box12112_21_gram553_run32_eq : (box12112_21_gram553_run0.bind (run row12112Orientation.signs 25 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251)) = box12112_21_gram553_run32 := by decide +kernel

private theorem box12112_21_gram553_run : box12112_21_gram552_left.bind (run row12112Orientation.signs 57 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251405154ba9586b43271324310b563b263b3724251405154bab563b263b37242107285926572837563b263816351635382b3725062865286326532613251322130) = box12112_21_gram553_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251405154ba9586b43271324310b563b263b3724251405154bab563b263b37242107285926572837563b263816351635382b3725062865286326532613251322130 box12112_21_gram553_run0_eq (box12112_21_gram553_run32_eq)

def box12112_21_gram553 : Tree 12 := .close 57 0x319881966194917474b2b432743264327431423143104296926543b2b37291729362b432643142314031431043b264514251405154ba9586b43271324310b563b263b3724251405154bab563b263b37242107285926572837563b263816351635382b3725062865286326532613251322130
private theorem box12112_21_gram553_checked : box12112_21_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram553_run (by decide +kernel)

private def box12112_21_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram552_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram554_run0 : Option (Grid 12) := box12112_21_gram554_run0Rows.map Grid.ofRows
private theorem box12112_21_gram554_run0_eq : (box12112_21_gram552_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram554_run0 := by decide +kernel

private theorem box12112_21_gram554_run : box12112_21_gram552_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram554_run0 :=
  box12112_21_gram554_run0_eq

def box12112_21_gram554 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram554_checked : box12112_21_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram554_run (by decide +kernel)

def box12112_21_gram552 : Tree 12 := .split 12 0xb263b372b263b372b263b37272857563b263768350828632 2 3 (36249428774579) box12112_21_gram553 box12112_21_gram554
private theorem box12112_21_gram552_checked : box12112_21_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram552_run box12112_21_gram552_left_eq box12112_21_gram552_right_eq box12112_21_gram553_checked box12112_21_gram554_checked

def box12112_21_gram550 : Tree 12 := .split 1 0x5163 2 8 (-173557726379322) box12112_21_gram551 box12112_21_gram552
private theorem box12112_21_gram550_checked : box12112_21_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram549_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram550_run box12112_21_gram550_left_eq box12112_21_gram550_right_eq box12112_21_gram551_checked box12112_21_gram552_checked

private def box12112_21_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram549_right.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_21_gram555_run0 : Option (Grid 12) := box12112_21_gram555_run0Rows.map Grid.ofRows
private theorem box12112_21_gram555_run0_eq : (box12112_21_gram549_right.bind (run row12112Orientation.signs 1 0x5163)) = box12112_21_gram555_run0 := by decide +kernel

private theorem box12112_21_gram555_run : box12112_21_gram549_right.bind (run row12112Orientation.signs 1 0x5163) = box12112_21_gram555_run0 :=
  box12112_21_gram555_run0_eq

private def box12112_21_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram555_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram555_left : Option (Grid 12) := box12112_21_gram555_leftRows.map Grid.ofRows
private theorem box12112_21_gram555_left_eq : splitChild? row12112Orientation.signs box12112_21_gram555_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram555_left := by decide +kernel

private def box12112_21_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram555_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram555_right : Option (Grid 12) := box12112_21_gram555_rightRows.map Grid.ofRows
private theorem box12112_21_gram555_right_eq : splitChild? row12112Orientation.signs box12112_21_gram555_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram555_right := by decide +kernel

private def box12112_21_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram555_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram556_run0 : Option (Grid 12) := box12112_21_gram556_run0Rows.map Grid.ofRows
private theorem box12112_21_gram556_run0_eq : (box12112_21_gram555_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram556_run0 := by decide +kernel

private theorem box12112_21_gram556_run : box12112_21_gram555_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram556_run0 :=
  box12112_21_gram556_run0_eq

def box12112_21_gram556 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram556_checked : box12112_21_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram555_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram556_run (by decide +kernel)

private def box12112_21_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram555_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_21_gram557_run0 : Option (Grid 12) := box12112_21_gram557_run0Rows.map Grid.ofRows
private theorem box12112_21_gram557_run0_eq : (box12112_21_gram555_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632)) = box12112_21_gram557_run0 := by decide +kernel

private theorem box12112_21_gram557_run : box12112_21_gram555_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632) = box12112_21_gram557_run0 :=
  box12112_21_gram557_run0_eq

private def box12112_21_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram557_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram557_left : Option (Grid 12) := box12112_21_gram557_leftRows.map Grid.ofRows
private theorem box12112_21_gram557_left_eq : splitChild? row12112Orientation.signs box12112_21_gram557_run0 0 0 2 3 (36249428774579) false = box12112_21_gram557_left := by decide +kernel

private def box12112_21_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram557_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram557_right : Option (Grid 12) := box12112_21_gram557_rightRows.map Grid.ofRows
private theorem box12112_21_gram557_right_eq : splitChild? row12112Orientation.signs box12112_21_gram557_run0 0 0 2 3 (36249428774579) true = box12112_21_gram557_right := by decide +kernel

private def box12112_21_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram557_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b37264514251405154ba9586a8b5b8327532b4324251431054ba72858673b563b263b3724051421054ba7283b5637563b26351635382b372506276326532613251322130))).map Grid.toRows)
private def box12112_21_gram558_run0 : Option (Grid 12) := box12112_21_gram558_run0Rows.map Grid.ofRows
private theorem box12112_21_gram558_run0_eq : (box12112_21_gram557_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b37264514251405154ba9586a8b5b8327532b4324251431054ba72858673b563b263b3724051421054ba7283b5637563b26351635382b372506276326532613251322130)) = box12112_21_gram558_run0 := by decide +kernel

private def box12112_21_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram558_run0.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b3726451))).map Grid.toRows)
private def box12112_21_gram558_run32 : Option (Grid 12) := box12112_21_gram558_run32Rows.map Grid.ofRows
private theorem box12112_21_gram558_run32_eq : (box12112_21_gram558_run0.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b3726451)) = box12112_21_gram558_run32 := by decide +kernel

private theorem box12112_21_gram558_run : box12112_21_gram557_left.bind (run row12112Orientation.signs 57 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b37264514251405154ba9586a8b5b8327532b4324251431054ba72858673b563b263b3724051421054ba7283b5637563b26351635382b372506276326532613251322130) = box12112_21_gram558_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b37264514251405154ba9586a8b5b8327532b4324251431054ba72858673b563b263b3724051421054ba7283b5637563b26351635382b372506276326532613251322130 box12112_21_gram558_run0_eq (box12112_21_gram558_run32_eq)

def box12112_21_gram558 : Tree 12 := .close 57 0xb1a4a154b432b1324231431054ba42969265b1a443b2b372a172b43271326431423140314310a2857285b26343b2b37264514251405154ba9586a8b5b8327532b4324251431054ba72858673b563b263b3724051421054ba7283b5637563b26351635382b372506276326532613251322130
private theorem box12112_21_gram558_checked : box12112_21_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram557_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram558_run (by decide +kernel)

private def box12112_21_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram557_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram559_run0 : Option (Grid 12) := box12112_21_gram559_run0Rows.map Grid.ofRows
private theorem box12112_21_gram559_run0_eq : (box12112_21_gram557_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram559_run0 := by decide +kernel

private theorem box12112_21_gram559_run : box12112_21_gram557_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram559_run0 :=
  box12112_21_gram559_run0_eq

def box12112_21_gram559 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram559_checked : box12112_21_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram559_run (by decide +kernel)

def box12112_21_gram557 : Tree 12 := .split 12 0xb263b372b263b372b263b37272857563b263768350828632 2 3 (36249428774579) box12112_21_gram558 box12112_21_gram559
private theorem box12112_21_gram557_checked : box12112_21_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram555_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram557_run box12112_21_gram557_left_eq box12112_21_gram557_right_eq box12112_21_gram558_checked box12112_21_gram559_checked

def box12112_21_gram555 : Tree 12 := .split 1 0x5163 2 8 (-173557726379322) box12112_21_gram556 box12112_21_gram557
private theorem box12112_21_gram555_checked : box12112_21_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram549_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram555_run box12112_21_gram555_left_eq box12112_21_gram555_right_eq box12112_21_gram556_checked box12112_21_gram557_checked

def box12112_21_gram549 : Tree 12 := .split 4 0x5162653261322130 3 6 (29869923550216) box12112_21_gram550 box12112_21_gram555
private theorem box12112_21_gram549_checked : box12112_21_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram548_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram549_run box12112_21_gram549_left_eq box12112_21_gram549_right_eq box12112_21_gram550_checked box12112_21_gram555_checked

private def box12112_21_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram548_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram560_run0 : Option (Grid 12) := box12112_21_gram560_run0Rows.map Grid.ofRows
private theorem box12112_21_gram560_run0_eq : (box12112_21_gram548_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram560_run0 := by decide +kernel

private theorem box12112_21_gram560_run : box12112_21_gram548_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram560_run0 :=
  box12112_21_gram560_run0_eq

def box12112_21_gram560 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram560_checked : box12112_21_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram548_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram560_run (by decide +kernel)

def box12112_21_gram548 : Tree 12 := .split 0 0x0 2 3 (47548255356798) box12112_21_gram549 box12112_21_gram560
private theorem box12112_21_gram548_checked : box12112_21_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram546_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram548_run box12112_21_gram548_left_eq box12112_21_gram548_right_eq box12112_21_gram549_checked box12112_21_gram560_checked

def box12112_21_gram546 : Tree 12 := .split 0 0x0 2 8 (-184989043624473) box12112_21_gram547 box12112_21_gram548
private theorem box12112_21_gram546_checked : box12112_21_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram546_run box12112_21_gram546_left_eq box12112_21_gram546_right_eq box12112_21_gram547_checked box12112_21_gram548_checked

private theorem box12112_21_gram561_run : box12112_21_gram545_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram545_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram545_right

private def box12112_21_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram545_right 0 0 2 8 (-184989043624473) false).map Grid.toRows)
private def box12112_21_gram561_left : Option (Grid 12) := box12112_21_gram561_leftRows.map Grid.ofRows
private theorem box12112_21_gram561_left_eq : splitChild? row12112Orientation.signs box12112_21_gram545_right 0 0 2 8 (-184989043624473) false = box12112_21_gram561_left := by decide +kernel

private def box12112_21_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram545_right 0 0 2 8 (-184989043624473) true).map Grid.toRows)
private def box12112_21_gram561_right : Option (Grid 12) := box12112_21_gram561_rightRows.map Grid.ofRows
private theorem box12112_21_gram561_right_eq : splitChild? row12112Orientation.signs box12112_21_gram545_right 0 0 2 8 (-184989043624473) true = box12112_21_gram561_right := by decide +kernel

private def box12112_21_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram561_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram562_run0 : Option (Grid 12) := box12112_21_gram562_run0Rows.map Grid.ofRows
private theorem box12112_21_gram562_run0_eq : (box12112_21_gram561_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram562_run0 := by decide +kernel

private theorem box12112_21_gram562_run : box12112_21_gram561_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram562_run0 :=
  box12112_21_gram562_run0_eq

def box12112_21_gram562 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram562_checked : box12112_21_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram562_run (by decide +kernel)

private theorem box12112_21_gram563_run : box12112_21_gram561_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram561_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram561_right

private def box12112_21_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram561_right 0 0 2 3 (47361710445763) false).map Grid.toRows)
private def box12112_21_gram563_left : Option (Grid 12) := box12112_21_gram563_leftRows.map Grid.ofRows
private theorem box12112_21_gram563_left_eq : splitChild? row12112Orientation.signs box12112_21_gram561_right 0 0 2 3 (47361710445763) false = box12112_21_gram563_left := by decide +kernel

private def box12112_21_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram561_right 0 0 2 3 (47361710445763) true).map Grid.toRows)
private def box12112_21_gram563_right : Option (Grid 12) := box12112_21_gram563_rightRows.map Grid.ofRows
private theorem box12112_21_gram563_right_eq : splitChild? row12112Orientation.signs box12112_21_gram561_right 0 0 2 3 (47361710445763) true = box12112_21_gram563_right := by decide +kernel

private def box12112_21_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram563_left.bind (run row12112Orientation.signs 6 0xb17372835162653261322130))).map Grid.toRows)
private def box12112_21_gram564_run0 : Option (Grid 12) := box12112_21_gram564_run0Rows.map Grid.ofRows
private theorem box12112_21_gram564_run0_eq : (box12112_21_gram563_left.bind (run row12112Orientation.signs 6 0xb17372835162653261322130)) = box12112_21_gram564_run0 := by decide +kernel

private theorem box12112_21_gram564_run : box12112_21_gram563_left.bind (run row12112Orientation.signs 6 0xb17372835162653261322130) = box12112_21_gram564_run0 :=
  box12112_21_gram564_run0_eq

private def box12112_21_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram564_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram564_left : Option (Grid 12) := box12112_21_gram564_leftRows.map Grid.ofRows
private theorem box12112_21_gram564_left_eq : splitChild? row12112Orientation.signs box12112_21_gram564_run0 0 0 3 6 (53600824158824) false = box12112_21_gram564_left := by decide +kernel

private def box12112_21_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram564_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram564_right : Option (Grid 12) := box12112_21_gram564_rightRows.map Grid.ofRows
private theorem box12112_21_gram564_right_eq : splitChild? row12112Orientation.signs box12112_21_gram564_run0 0 0 3 6 (53600824158824) true = box12112_21_gram564_right := by decide +kernel

private def box12112_21_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram564_left.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_21_gram565_run0 : Option (Grid 12) := box12112_21_gram565_run0Rows.map Grid.ofRows
private theorem box12112_21_gram565_run0_eq : (box12112_21_gram564_left.bind (run row12112Orientation.signs 1 0x5163)) = box12112_21_gram565_run0 := by decide +kernel

private theorem box12112_21_gram565_run : box12112_21_gram564_left.bind (run row12112Orientation.signs 1 0x5163) = box12112_21_gram565_run0 :=
  box12112_21_gram565_run0_eq

private def box12112_21_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram565_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram565_left : Option (Grid 12) := box12112_21_gram565_leftRows.map Grid.ofRows
private theorem box12112_21_gram565_left_eq : splitChild? row12112Orientation.signs box12112_21_gram565_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram565_left := by decide +kernel

private def box12112_21_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram565_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram565_right : Option (Grid 12) := box12112_21_gram565_rightRows.map Grid.ofRows
private theorem box12112_21_gram565_right_eq : splitChild? row12112Orientation.signs box12112_21_gram565_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram565_right := by decide +kernel

private def box12112_21_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram565_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram566_run0 : Option (Grid 12) := box12112_21_gram566_run0Rows.map Grid.ofRows
private theorem box12112_21_gram566_run0_eq : (box12112_21_gram565_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram566_run0 := by decide +kernel

private theorem box12112_21_gram566_run : box12112_21_gram565_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram566_run0 :=
  box12112_21_gram566_run0_eq

def box12112_21_gram566 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram566_checked : box12112_21_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram566_run (by decide +kernel)

private def box12112_21_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram565_right.bind (run row12112Orientation.signs 9 0xb263b372b263b37272857563b26376325082))).map Grid.toRows)
private def box12112_21_gram567_run0 : Option (Grid 12) := box12112_21_gram567_run0Rows.map Grid.ofRows
private theorem box12112_21_gram567_run0_eq : (box12112_21_gram565_right.bind (run row12112Orientation.signs 9 0xb263b372b263b37272857563b26376325082)) = box12112_21_gram567_run0 := by decide +kernel

private theorem box12112_21_gram567_run : box12112_21_gram565_right.bind (run row12112Orientation.signs 9 0xb263b372b263b37272857563b26376325082) = box12112_21_gram567_run0 :=
  box12112_21_gram567_run0_eq

private def box12112_21_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram567_run0 0 0 2 3 (36156156319061) false).map Grid.toRows)
private def box12112_21_gram567_left : Option (Grid 12) := box12112_21_gram567_leftRows.map Grid.ofRows
private theorem box12112_21_gram567_left_eq : splitChild? row12112Orientation.signs box12112_21_gram567_run0 0 0 2 3 (36156156319061) false = box12112_21_gram567_left := by decide +kernel

private def box12112_21_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram567_run0 0 0 2 3 (36156156319061) true).map Grid.toRows)
private def box12112_21_gram567_right : Option (Grid 12) := box12112_21_gram567_rightRows.map Grid.ofRows
private theorem box12112_21_gram567_right_eq : splitChild? row12112Orientation.signs box12112_21_gram567_run0 0 0 2 3 (36156156319061) true = box12112_21_gram567_right := by decide +kernel

private def box12112_21_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram567_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251405154ba7285b5637563b26376b2b372b4324310b263b37242514051421054ba728592657283b5637563b2635163506376b295825382b3726532613251322130))).map Grid.toRows)
private def box12112_21_gram568_run0 : Option (Grid 12) := box12112_21_gram568_run0Rows.map Grid.ofRows
private theorem box12112_21_gram568_run0_eq : (box12112_21_gram567_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251405154ba7285b5637563b26376b2b372b4324310b263b37242514051421054ba728592657283b5637563b2635163506376b295825382b3726532613251322130)) = box12112_21_gram568_run0 := by decide +kernel

private def box12112_21_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram568_run0.bind (run row12112Orientation.signs 19 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251))).map Grid.toRows)
private def box12112_21_gram568_run32 : Option (Grid 12) := box12112_21_gram568_run32Rows.map Grid.ofRows
private theorem box12112_21_gram568_run32_eq : (box12112_21_gram568_run0.bind (run row12112Orientation.signs 19 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251)) = box12112_21_gram568_run32 := by decide +kernel

private theorem box12112_21_gram568_run : box12112_21_gram567_left.bind (run row12112Orientation.signs 51 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251405154ba7285b5637563b26376b2b372b4324310b263b37242514051421054ba728592657283b5637563b2635163506376b295825382b3726532613251322130) = box12112_21_gram568_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251405154ba7285b5637563b26376b2b372b4324310b263b37242514051421054ba728592657283b5637563b2635163506376b295825382b3726532613251322130 box12112_21_gram568_run0_eq (box12112_21_gram568_run32_eq)

def box12112_21_gram568 : Tree 12 := .close 51 0xb1a4a154b432b132431054ba4296b4326431423140314310b563b26343b2b372b43264514251405154ba7285b5637563b26376b2b372b4324310b263b37242514051421054ba728592657283b5637563b2635163506376b295825382b3726532613251322130
private theorem box12112_21_gram568_checked : box12112_21_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram568_run (by decide +kernel)

private def box12112_21_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram567_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram569_run0 : Option (Grid 12) := box12112_21_gram569_run0Rows.map Grid.ofRows
private theorem box12112_21_gram569_run0_eq : (box12112_21_gram567_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram569_run0 := by decide +kernel

private theorem box12112_21_gram569_run : box12112_21_gram567_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram569_run0 :=
  box12112_21_gram569_run0_eq

def box12112_21_gram569 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram569_checked : box12112_21_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram569_run (by decide +kernel)

def box12112_21_gram567 : Tree 12 := .split 9 0xb263b372b263b37272857563b26376325082 2 3 (36156156319061) box12112_21_gram568 box12112_21_gram569
private theorem box12112_21_gram567_checked : box12112_21_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram567_run box12112_21_gram567_left_eq box12112_21_gram567_right_eq box12112_21_gram568_checked box12112_21_gram569_checked

def box12112_21_gram565 : Tree 12 := .split 1 0x5163 2 8 (-173557726379322) box12112_21_gram566 box12112_21_gram567
private theorem box12112_21_gram565_checked : box12112_21_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram565_run box12112_21_gram565_left_eq box12112_21_gram565_right_eq box12112_21_gram566_checked box12112_21_gram567_checked

private def box12112_21_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram564_right.bind (run row12112Orientation.signs 2 0x51636532))).map Grid.toRows)
private def box12112_21_gram570_run0 : Option (Grid 12) := box12112_21_gram570_run0Rows.map Grid.ofRows
private theorem box12112_21_gram570_run0_eq : (box12112_21_gram564_right.bind (run row12112Orientation.signs 2 0x51636532)) = box12112_21_gram570_run0 := by decide +kernel

private theorem box12112_21_gram570_run : box12112_21_gram564_right.bind (run row12112Orientation.signs 2 0x51636532) = box12112_21_gram570_run0 :=
  box12112_21_gram570_run0_eq

private def box12112_21_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram570_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram570_left : Option (Grid 12) := box12112_21_gram570_leftRows.map Grid.ofRows
private theorem box12112_21_gram570_left_eq : splitChild? row12112Orientation.signs box12112_21_gram570_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram570_left := by decide +kernel

private def box12112_21_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram570_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram570_right : Option (Grid 12) := box12112_21_gram570_rightRows.map Grid.ofRows
private theorem box12112_21_gram570_right_eq : splitChild? row12112Orientation.signs box12112_21_gram570_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram570_right := by decide +kernel

private def box12112_21_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram570_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram571_run0 : Option (Grid 12) := box12112_21_gram571_run0Rows.map Grid.ofRows
private theorem box12112_21_gram571_run0_eq : (box12112_21_gram570_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram571_run0 := by decide +kernel

private theorem box12112_21_gram571_run : box12112_21_gram570_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram571_run0 :=
  box12112_21_gram571_run0_eq

def box12112_21_gram571 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram571_checked : box12112_21_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram570_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram571_run (by decide +kernel)

private def box12112_21_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram570_right.bind (run row12112Orientation.signs 31 0xa8b57285b5637563b26376b2b372b362b832b263b372b263b372b36272857563b26376b2b37272857563b26376b2b372b263b37272857563b26350827632))).map Grid.toRows)
private def box12112_21_gram572_run0 : Option (Grid 12) := box12112_21_gram572_run0Rows.map Grid.ofRows
private theorem box12112_21_gram572_run0_eq : (box12112_21_gram570_right.bind (run row12112Orientation.signs 31 0xa8b57285b5637563b26376b2b372b362b832b263b372b263b372b36272857563b26376b2b37272857563b26376b2b372b263b37272857563b26350827632)) = box12112_21_gram572_run0 := by decide +kernel

private theorem box12112_21_gram572_run : box12112_21_gram570_right.bind (run row12112Orientation.signs 31 0xa8b57285b5637563b26376b2b372b362b832b263b372b263b372b36272857563b26376b2b37272857563b26376b2b372b263b37272857563b26350827632) = box12112_21_gram572_run0 :=
  box12112_21_gram572_run0_eq

private def box12112_21_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram572_run0 0 0 2 3 (36156156319061) false).map Grid.toRows)
private def box12112_21_gram572_left : Option (Grid 12) := box12112_21_gram572_leftRows.map Grid.ofRows
private theorem box12112_21_gram572_left_eq : splitChild? row12112Orientation.signs box12112_21_gram572_run0 0 0 2 3 (36156156319061) false = box12112_21_gram572_left := by decide +kernel

private def box12112_21_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram572_run0 0 0 2 3 (36156156319061) true).map Grid.toRows)
private def box12112_21_gram572_right : Option (Grid 12) := box12112_21_gram572_rightRows.map Grid.ofRows
private theorem box12112_21_gram572_right_eq : splitChild? row12112Orientation.signs box12112_21_gram572_run0 0 0 2 3 (36156156319061) true = box12112_21_gram572_right := by decide +kernel

private def box12112_21_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram572_left.bind (run row12112Orientation.signs 32 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873b5637563b26376b2a3b2b372b362a352a1526532405154baa2b8a3b6a8b5a28572857283b873b5637563b2635163506376b25382b372b3626532613251322130))).map Grid.toRows)
private def box12112_21_gram573_run0 : Option (Grid 12) := box12112_21_gram573_run0Rows.map Grid.ofRows
private theorem box12112_21_gram573_run0_eq : (box12112_21_gram572_left.bind (run row12112Orientation.signs 32 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873b5637563b26376b2a3b2b372b362a352a1526532405154baa2b8a3b6a8b5a28572857283b873b5637563b2635163506376b25382b372b3626532613251322130)) = box12112_21_gram573_run0 := by decide +kernel

private def box12112_21_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram573_run0.bind (run row12112Orientation.signs 27 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873))).map Grid.toRows)
private def box12112_21_gram573_run32 : Option (Grid 12) := box12112_21_gram573_run32Rows.map Grid.ofRows
private theorem box12112_21_gram573_run32_eq : (box12112_21_gram573_run0.bind (run row12112Orientation.signs 27 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873)) = box12112_21_gram573_run32 := by decide +kernel

private theorem box12112_21_gram573_run : box12112_21_gram572_left.bind (run row12112Orientation.signs 59 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873b5637563b26376b2a3b2b372b362a352a1526532405154baa2b8a3b6a8b5a28572857283b873b5637563b2635163506376b25382b372b3626532613251322130) = box12112_21_gram573_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873b5637563b26376b2a3b2b372b362a352a1526532405154baa2b8a3b6a8b5a28572857283b873b5637563b2635163506376b25382b372b3626532613251322130 box12112_21_gram573_run0_eq (box12112_21_gram573_run32_eq)

def box12112_21_gram573 : Tree 12 := .close 59 0x43b2b372b342b43243514251325154ba51bab563b263b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5a2857285b873b5637563b26376b2a3b2b372b362a352a1526532405154baa2b8a3b6a8b5a28572857283b873b5637563b2635163506376b25382b372b3626532613251322130
private theorem box12112_21_gram573_checked : box12112_21_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram573_run (by decide +kernel)

private def box12112_21_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram572_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram574_run0 : Option (Grid 12) := box12112_21_gram574_run0Rows.map Grid.ofRows
private theorem box12112_21_gram574_run0_eq : (box12112_21_gram572_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram574_run0 := by decide +kernel

private theorem box12112_21_gram574_run : box12112_21_gram572_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram574_run0 :=
  box12112_21_gram574_run0_eq

def box12112_21_gram574 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram574_checked : box12112_21_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram574_run (by decide +kernel)

def box12112_21_gram572 : Tree 12 := .split 31 0xa8b57285b5637563b26376b2b372b362b832b263b372b263b372b36272857563b26376b2b37272857563b26376b2b372b263b37272857563b26350827632 2 3 (36156156319061) box12112_21_gram573 box12112_21_gram574
private theorem box12112_21_gram572_checked : box12112_21_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram572_run box12112_21_gram572_left_eq box12112_21_gram572_right_eq box12112_21_gram573_checked box12112_21_gram574_checked

def box12112_21_gram570 : Tree 12 := .split 2 0x51636532 2 8 (-173557726379322) box12112_21_gram571 box12112_21_gram572
private theorem box12112_21_gram570_checked : box12112_21_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram570_run box12112_21_gram570_left_eq box12112_21_gram570_right_eq box12112_21_gram571_checked box12112_21_gram572_checked

def box12112_21_gram564 : Tree 12 := .split 6 0xb17372835162653261322130 3 6 (53600824158824) box12112_21_gram565 box12112_21_gram570
private theorem box12112_21_gram564_checked : box12112_21_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram563_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram564_run box12112_21_gram564_left_eq box12112_21_gram564_right_eq box12112_21_gram565_checked box12112_21_gram570_checked

private def box12112_21_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram563_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram575_run0 : Option (Grid 12) := box12112_21_gram575_run0Rows.map Grid.ofRows
private theorem box12112_21_gram575_run0_eq : (box12112_21_gram563_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram575_run0 := by decide +kernel

private theorem box12112_21_gram575_run : box12112_21_gram563_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram575_run0 :=
  box12112_21_gram575_run0_eq

def box12112_21_gram575 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram575_checked : box12112_21_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram563_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram575_run (by decide +kernel)

def box12112_21_gram563 : Tree 12 := .split 0 0x0 2 3 (47361710445763) box12112_21_gram564 box12112_21_gram575
private theorem box12112_21_gram563_checked : box12112_21_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram563_run box12112_21_gram563_left_eq box12112_21_gram563_right_eq box12112_21_gram564_checked box12112_21_gram575_checked

def box12112_21_gram561 : Tree 12 := .split 0 0x0 2 8 (-184989043624473) box12112_21_gram562 box12112_21_gram563
private theorem box12112_21_gram561_checked : box12112_21_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram545_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram561_run box12112_21_gram561_left_eq box12112_21_gram561_right_eq box12112_21_gram562_checked box12112_21_gram563_checked

def box12112_21_gram545 : Tree 12 := .split 0 0x0 3 6 (41735373854520) box12112_21_gram546 box12112_21_gram561
theorem box12112_21_gram545_checked : box12112_21_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram545_run box12112_21_gram545_left_eq box12112_21_gram545_right_eq box12112_21_gram546_checked box12112_21_gram561_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
