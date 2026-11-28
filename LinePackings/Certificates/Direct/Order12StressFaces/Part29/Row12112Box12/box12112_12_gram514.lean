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
private theorem box12112_12_gram514_run : box12112_12_gram513_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram513_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram513_left

private def box12112_12_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram513_left 0 0 3 6 (62262754689195) false).map Grid.toRows)
private def box12112_12_gram514_left : Option (Grid 12) := box12112_12_gram514_leftRows.map Grid.ofRows
private theorem box12112_12_gram514_left_eq : splitChild? row12112Orientation.signs box12112_12_gram513_left 0 0 3 6 (62262754689195) false = box12112_12_gram514_left := by decide +kernel

private def box12112_12_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram513_left 0 0 3 6 (62262754689195) true).map Grid.toRows)
private def box12112_12_gram514_right : Option (Grid 12) := box12112_12_gram514_rightRows.map Grid.ofRows
private theorem box12112_12_gram514_right_eq : splitChild? row12112Orientation.signs box12112_12_gram513_left 0 0 3 6 (62262754689195) true = box12112_12_gram514_right := by decide +kernel

private def box12112_12_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram514_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_12_gram515_run0 : Option (Grid 12) := box12112_12_gram515_run0Rows.map Grid.ofRows
private theorem box12112_12_gram515_run0_eq : (box12112_12_gram514_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_12_gram515_run0 := by decide +kernel

private theorem box12112_12_gram515_run : box12112_12_gram514_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_12_gram515_run0 :=
  box12112_12_gram515_run0_eq

private def box12112_12_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram515_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram515_left : Option (Grid 12) := box12112_12_gram515_leftRows.map Grid.ofRows
private theorem box12112_12_gram515_left_eq : splitChild? row12112Orientation.signs box12112_12_gram515_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram515_left := by decide +kernel

private def box12112_12_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram515_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram515_right : Option (Grid 12) := box12112_12_gram515_rightRows.map Grid.ofRows
private theorem box12112_12_gram515_right_eq : splitChild? row12112Orientation.signs box12112_12_gram515_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram515_right := by decide +kernel

private theorem box12112_12_gram516_run : box12112_12_gram515_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram515_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram515_left

private def box12112_12_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram515_left 0 0 2 3 (52858052711565) false).map Grid.toRows)
private def box12112_12_gram516_left : Option (Grid 12) := box12112_12_gram516_leftRows.map Grid.ofRows
private theorem box12112_12_gram516_left_eq : splitChild? row12112Orientation.signs box12112_12_gram515_left 0 0 2 3 (52858052711565) false = box12112_12_gram516_left := by decide +kernel

private def box12112_12_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram515_left 0 0 2 3 (52858052711565) true).map Grid.toRows)
private def box12112_12_gram516_right : Option (Grid 12) := box12112_12_gram516_rightRows.map Grid.ofRows
private theorem box12112_12_gram516_right_eq : splitChild? row12112Orientation.signs box12112_12_gram515_left 0 0 2 3 (52858052711565) true = box12112_12_gram516_right := by decide +kernel

private def box12112_12_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram516_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_12_gram517_run0 : Option (Grid 12) := box12112_12_gram517_run0Rows.map Grid.ofRows
private theorem box12112_12_gram517_run0_eq : (box12112_12_gram516_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_12_gram517_run0 := by decide +kernel

private theorem box12112_12_gram517_run : box12112_12_gram516_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_12_gram517_run0 :=
  box12112_12_gram517_run0_eq

private def box12112_12_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram517_run0 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram517_left : Option (Grid 12) := box12112_12_gram517_leftRows.map Grid.ofRows
private theorem box12112_12_gram517_left_eq : splitChild? row12112Orientation.signs box12112_12_gram517_run0 0 0 3 6 (38275011048465) false = box12112_12_gram517_left := by decide +kernel

private def box12112_12_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram517_run0 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram517_right : Option (Grid 12) := box12112_12_gram517_rightRows.map Grid.ofRows
private theorem box12112_12_gram517_right_eq : splitChild? row12112Orientation.signs box12112_12_gram517_run0 0 0 3 6 (38275011048465) true = box12112_12_gram517_right := by decide +kernel

private def box12112_12_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram517_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_12_gram518_run0 : Option (Grid 12) := box12112_12_gram518_run0Rows.map Grid.ofRows
private theorem box12112_12_gram518_run0_eq : (box12112_12_gram517_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_12_gram518_run0 := by decide +kernel

private theorem box12112_12_gram518_run : box12112_12_gram517_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_12_gram518_run0 :=
  box12112_12_gram518_run0_eq

def box12112_12_gram518 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_12_gram518_checked : box12112_12_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram517_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram518_run (by decide +kernel)

private def box12112_12_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram517_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_12_gram519_run0 : Option (Grid 12) := box12112_12_gram519_run0Rows.map Grid.ofRows
private theorem box12112_12_gram519_run0_eq : (box12112_12_gram517_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_12_gram519_run0 := by decide +kernel

private theorem box12112_12_gram519_run : box12112_12_gram517_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_12_gram519_run0 :=
  box12112_12_gram519_run0_eq

def box12112_12_gram519 : Tree 12 := .close 3 0x865286326532
private theorem box12112_12_gram519_checked : box12112_12_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram517_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram519_run (by decide +kernel)

def box12112_12_gram517 : Tree 12 := .split 2 0x86526532 3 6 (38275011048465) box12112_12_gram518 box12112_12_gram519
private theorem box12112_12_gram517_checked : box12112_12_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram516_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram517_run box12112_12_gram517_left_eq box12112_12_gram517_right_eq box12112_12_gram518_checked box12112_12_gram519_checked

private theorem box12112_12_gram520_run : box12112_12_gram516_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram516_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram516_right

private def box12112_12_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram516_right 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram520_left : Option (Grid 12) := box12112_12_gram520_leftRows.map Grid.ofRows
private theorem box12112_12_gram520_left_eq : splitChild? row12112Orientation.signs box12112_12_gram516_right 0 0 3 6 (38275011048465) false = box12112_12_gram520_left := by decide +kernel

private def box12112_12_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram516_right 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram520_right : Option (Grid 12) := box12112_12_gram520_rightRows.map Grid.ofRows
private theorem box12112_12_gram520_right_eq : splitChild? row12112Orientation.signs box12112_12_gram516_right 0 0 3 6 (38275011048465) true = box12112_12_gram520_right := by decide +kernel

private def box12112_12_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram520_left.bind (run row12112Orientation.signs 4 0x5120b26350636032))).map Grid.toRows)
private def box12112_12_gram521_run0 : Option (Grid 12) := box12112_12_gram521_run0Rows.map Grid.ofRows
private theorem box12112_12_gram521_run0_eq : (box12112_12_gram520_left.bind (run row12112Orientation.signs 4 0x5120b26350636032)) = box12112_12_gram521_run0 := by decide +kernel

private theorem box12112_12_gram521_run : box12112_12_gram520_left.bind (run row12112Orientation.signs 4 0x5120b26350636032) = box12112_12_gram521_run0 :=
  box12112_12_gram521_run0_eq

private def box12112_12_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram521_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram521_left : Option (Grid 12) := box12112_12_gram521_leftRows.map Grid.ofRows
private theorem box12112_12_gram521_left_eq : splitChild? row12112Orientation.signs box12112_12_gram521_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram521_left := by decide +kernel

private def box12112_12_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram521_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram521_right : Option (Grid 12) := box12112_12_gram521_rightRows.map Grid.ofRows
private theorem box12112_12_gram521_right_eq : splitChild? row12112Orientation.signs box12112_12_gram521_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram521_right := by decide +kernel

private theorem box12112_12_gram522_run : box12112_12_gram521_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram521_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram521_left

private def box12112_12_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram521_left 0 0 2 3 (69255025024358) false).map Grid.toRows)
private def box12112_12_gram522_left : Option (Grid 12) := box12112_12_gram522_leftRows.map Grid.ofRows
private theorem box12112_12_gram522_left_eq : splitChild? row12112Orientation.signs box12112_12_gram521_left 0 0 2 3 (69255025024358) false = box12112_12_gram522_left := by decide +kernel

private def box12112_12_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram521_left 0 0 2 3 (69255025024358) true).map Grid.toRows)
private def box12112_12_gram522_right : Option (Grid 12) := box12112_12_gram522_rightRows.map Grid.ofRows
private theorem box12112_12_gram522_right_eq : splitChild? row12112Orientation.signs box12112_12_gram521_left 0 0 2 3 (69255025024358) true = box12112_12_gram522_right := by decide +kernel

private def box12112_12_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram522_left.bind (run row12112Orientation.signs 28 0x32b6b386b873b273b321b387b1a5b863b563b263b372b172653251325386b2767683728372638632653276835382b1628652653261322130))).map Grid.toRows)
private def box12112_12_gram523_run0 : Option (Grid 12) := box12112_12_gram523_run0Rows.map Grid.ofRows
private theorem box12112_12_gram523_run0_eq : (box12112_12_gram522_left.bind (run row12112Orientation.signs 28 0x32b6b386b873b273b321b387b1a5b863b563b263b372b172653251325386b2767683728372638632653276835382b1628652653261322130)) = box12112_12_gram523_run0 := by decide +kernel

private theorem box12112_12_gram523_run : box12112_12_gram522_left.bind (run row12112Orientation.signs 28 0x32b6b386b873b273b321b387b1a5b863b563b263b372b172653251325386b2767683728372638632653276835382b1628652653261322130) = box12112_12_gram523_run0 :=
  box12112_12_gram523_run0_eq

def box12112_12_gram523 : Tree 12 := .close 28 0x32b6b386b873b273b321b387b1a5b863b563b263b372b172653251325386b2767683728372638632653276835382b1628652653261322130
private theorem box12112_12_gram523_checked : box12112_12_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram522_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram523_run (by decide +kernel)

private def box12112_12_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram522_right.bind (run row12112Orientation.signs 8 0x92717283b16286526132513272302130))).map Grid.toRows)
private def box12112_12_gram524_run0 : Option (Grid 12) := box12112_12_gram524_run0Rows.map Grid.ofRows
private theorem box12112_12_gram524_run0_eq : (box12112_12_gram522_right.bind (run row12112Orientation.signs 8 0x92717283b16286526132513272302130)) = box12112_12_gram524_run0 := by decide +kernel

private theorem box12112_12_gram524_run : box12112_12_gram522_right.bind (run row12112Orientation.signs 8 0x92717283b16286526132513272302130) = box12112_12_gram524_run0 :=
  box12112_12_gram524_run0_eq

private def box12112_12_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram524_run0 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram524_left : Option (Grid 12) := box12112_12_gram524_leftRows.map Grid.ofRows
private theorem box12112_12_gram524_left_eq : splitChild? row12112Orientation.signs box12112_12_gram524_run0 0 0 3 6 (26281139228100) false = box12112_12_gram524_left := by decide +kernel

private def box12112_12_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram524_run0 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram524_right : Option (Grid 12) := box12112_12_gram524_rightRows.map Grid.ofRows
private theorem box12112_12_gram524_right_eq : splitChild? row12112Orientation.signs box12112_12_gram524_run0 0 0 3 6 (26281139228100) true = box12112_12_gram524_right := by decide +kernel

private def box12112_12_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram524_left.bind (run row12112Orientation.signs 10 0x7263869090717063768391639362906261326032))).map Grid.toRows)
private def box12112_12_gram525_run0 : Option (Grid 12) := box12112_12_gram525_run0Rows.map Grid.ofRows
private theorem box12112_12_gram525_run0_eq : (box12112_12_gram524_left.bind (run row12112Orientation.signs 10 0x7263869090717063768391639362906261326032)) = box12112_12_gram525_run0 := by decide +kernel

private theorem box12112_12_gram525_run : box12112_12_gram524_left.bind (run row12112Orientation.signs 10 0x7263869090717063768391639362906261326032) = box12112_12_gram525_run0 :=
  box12112_12_gram525_run0_eq

private def box12112_12_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram525_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram525_left : Option (Grid 12) := box12112_12_gram525_leftRows.map Grid.ofRows
private theorem box12112_12_gram525_left_eq : splitChild? row12112Orientation.signs box12112_12_gram525_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram525_left := by decide +kernel

private def box12112_12_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram525_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram525_right : Option (Grid 12) := box12112_12_gram525_rightRows.map Grid.ofRows
private theorem box12112_12_gram525_right_eq : splitChild? row12112Orientation.signs box12112_12_gram525_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram525_right := by decide +kernel

private def box12112_12_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram525_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132a1947283b26372639182518265328132b37676838163538281528632))).map Grid.toRows)
private def box12112_12_gram526_run0 : Option (Grid 12) := box12112_12_gram526_run0Rows.map Grid.ofRows
private theorem box12112_12_gram526_run0_eq : (box12112_12_gram525_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132a1947283b26372639182518265328132b37676838163538281528632)) = box12112_12_gram526_run0 := by decide +kernel

private theorem box12112_12_gram526_run : box12112_12_gram525_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132a1947283b26372639182518265328132b37676838163538281528632) = box12112_12_gram526_run0 :=
  box12112_12_gram526_run0_eq

def box12112_12_gram526 : Tree 12 := .close 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132a1947283b26372639182518265328132b37676838163538281528632
private theorem box12112_12_gram526_checked : box12112_12_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram526_run (by decide +kernel)

private def box12112_12_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram525_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372a19472837183658253829182518286328132))).map Grid.toRows)
private def box12112_12_gram527_run0 : Option (Grid 12) := box12112_12_gram527_run0Rows.map Grid.ofRows
private theorem box12112_12_gram527_run0_eq : (box12112_12_gram525_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372a19472837183658253829182518286328132)) = box12112_12_gram527_run0 := by decide +kernel

private theorem box12112_12_gram527_run : box12112_12_gram525_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372a19472837183658253829182518286328132) = box12112_12_gram527_run0 :=
  box12112_12_gram527_run0_eq

def box12112_12_gram527 : Tree 12 := .close 14 0x21b7b1a5b563b263b372a19472837183658253829182518286328132
private theorem box12112_12_gram527_checked : box12112_12_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram527_run (by decide +kernel)

def box12112_12_gram525 : Tree 12 := .split 10 0x7263869090717063768391639362906261326032 2 8 (-101493843031803) box12112_12_gram526 box12112_12_gram527
private theorem box12112_12_gram525_checked : box12112_12_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram525_run box12112_12_gram525_left_eq box12112_12_gram525_right_eq box12112_12_gram526_checked box12112_12_gram527_checked

private def box12112_12_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram524_right.bind (run row12112Orientation.signs 4 0x7263768386526532))).map Grid.toRows)
private def box12112_12_gram528_run0 : Option (Grid 12) := box12112_12_gram528_run0Rows.map Grid.ofRows
private theorem box12112_12_gram528_run0_eq : (box12112_12_gram524_right.bind (run row12112Orientation.signs 4 0x7263768386526532)) = box12112_12_gram528_run0 := by decide +kernel

private theorem box12112_12_gram528_run : box12112_12_gram524_right.bind (run row12112Orientation.signs 4 0x7263768386526532) = box12112_12_gram528_run0 :=
  box12112_12_gram528_run0_eq

private def box12112_12_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram528_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram528_left : Option (Grid 12) := box12112_12_gram528_leftRows.map Grid.ofRows
private theorem box12112_12_gram528_left_eq : splitChild? row12112Orientation.signs box12112_12_gram528_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram528_left := by decide +kernel

private def box12112_12_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram528_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram528_right : Option (Grid 12) := box12112_12_gram528_rightRows.map Grid.ofRows
private theorem box12112_12_gram528_right_eq : splitChild? row12112Orientation.signs box12112_12_gram528_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram528_right := by decide +kernel

private def box12112_12_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram528_left.bind (run row12112Orientation.signs 25 0x321021b7b1a5b563b263b372b263b3727132b276a19476837283918251828632813272858652815265325132752172835382))).map Grid.toRows)
private def box12112_12_gram529_run0 : Option (Grid 12) := box12112_12_gram529_run0Rows.map Grid.ofRows
private theorem box12112_12_gram529_run0_eq : (box12112_12_gram528_left.bind (run row12112Orientation.signs 25 0x321021b7b1a5b563b263b372b263b3727132b276a19476837283918251828632813272858652815265325132752172835382)) = box12112_12_gram529_run0 := by decide +kernel

private theorem box12112_12_gram529_run : box12112_12_gram528_left.bind (run row12112Orientation.signs 25 0x321021b7b1a5b563b263b372b263b3727132b276a19476837283918251828632813272858652815265325132752172835382) = box12112_12_gram529_run0 :=
  box12112_12_gram529_run0_eq

def box12112_12_gram529 : Tree 12 := .close 25 0x321021b7b1a5b563b263b372b263b3727132b276a19476837283918251828632813272858652815265325132752172835382
private theorem box12112_12_gram529_checked : box12112_12_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram528_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram529_run (by decide +kernel)

private def box12112_12_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram528_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b17265325386b276a19476837283718365829182518286328132))).map Grid.toRows)
private def box12112_12_gram530_run0 : Option (Grid 12) := box12112_12_gram530_run0Rows.map Grid.ofRows
private theorem box12112_12_gram530_run0_eq : (box12112_12_gram528_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b17265325386b276a19476837283718365829182518286328132)) = box12112_12_gram530_run0 := by decide +kernel

private theorem box12112_12_gram530_run : box12112_12_gram528_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b17265325386b276a19476837283718365829182518286328132) = box12112_12_gram530_run0 :=
  box12112_12_gram530_run0_eq

def box12112_12_gram530 : Tree 12 := .close 16 0xb1a5b563b372b17265325386b276a19476837283718365829182518286328132
private theorem box12112_12_gram530_checked : box12112_12_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram530_run (by decide +kernel)

def box12112_12_gram528 : Tree 12 := .split 4 0x7263768386526532 2 8 (-101493843031803) box12112_12_gram529 box12112_12_gram530
private theorem box12112_12_gram528_checked : box12112_12_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram528_run box12112_12_gram528_left_eq box12112_12_gram528_right_eq box12112_12_gram529_checked box12112_12_gram530_checked

def box12112_12_gram524 : Tree 12 := .split 8 0x92717283b16286526132513272302130 3 6 (26281139228100) box12112_12_gram525 box12112_12_gram528
private theorem box12112_12_gram524_checked : box12112_12_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram522_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram524_run box12112_12_gram524_left_eq box12112_12_gram524_right_eq box12112_12_gram525_checked box12112_12_gram528_checked

def box12112_12_gram522 : Tree 12 := .split 0 0x0 2 3 (69255025024358) box12112_12_gram523 box12112_12_gram524
private theorem box12112_12_gram522_checked : box12112_12_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram521_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram522_run box12112_12_gram522_left_eq box12112_12_gram522_right_eq box12112_12_gram523_checked box12112_12_gram524_checked

private def box12112_12_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram521_right.bind (run row12112Orientation.signs 11 0x81949182846181636182813261322130328686328652))).map Grid.toRows)
private def box12112_12_gram531_run0 : Option (Grid 12) := box12112_12_gram531_run0Rows.map Grid.ofRows
private theorem box12112_12_gram531_run0_eq : (box12112_12_gram521_right.bind (run row12112Orientation.signs 11 0x81949182846181636182813261322130328686328652)) = box12112_12_gram531_run0 := by decide +kernel

private theorem box12112_12_gram531_run : box12112_12_gram521_right.bind (run row12112Orientation.signs 11 0x81949182846181636182813261322130328686328652) = box12112_12_gram531_run0 :=
  box12112_12_gram531_run0_eq

def box12112_12_gram531 : Tree 12 := .close 11 0x81949182846181636182813261322130328686328652
private theorem box12112_12_gram531_checked : box12112_12_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram531_run (by decide +kernel)

def box12112_12_gram521 : Tree 12 := .split 4 0x5120b26350636032 2 8 (-89861023753828) box12112_12_gram522 box12112_12_gram531
private theorem box12112_12_gram521_checked : box12112_12_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram521_run box12112_12_gram521_left_eq box12112_12_gram521_right_eq box12112_12_gram522_checked box12112_12_gram531_checked

private def box12112_12_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram520_right.bind (run row12112Orientation.signs 8 0x7563726351207683b263506365326032))).map Grid.toRows)
private def box12112_12_gram532_run0 : Option (Grid 12) := box12112_12_gram532_run0Rows.map Grid.ofRows
private theorem box12112_12_gram532_run0_eq : (box12112_12_gram520_right.bind (run row12112Orientation.signs 8 0x7563726351207683b263506365326032)) = box12112_12_gram532_run0 := by decide +kernel

private theorem box12112_12_gram532_run : box12112_12_gram520_right.bind (run row12112Orientation.signs 8 0x7563726351207683b263506365326032) = box12112_12_gram532_run0 :=
  box12112_12_gram532_run0_eq

private def box12112_12_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram532_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram532_left : Option (Grid 12) := box12112_12_gram532_leftRows.map Grid.ofRows
private theorem box12112_12_gram532_left_eq : splitChild? row12112Orientation.signs box12112_12_gram532_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram532_left := by decide +kernel

private def box12112_12_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram532_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram532_right : Option (Grid 12) := box12112_12_gram532_rightRows.map Grid.ofRows
private theorem box12112_12_gram532_right_eq : splitChild? row12112Orientation.signs box12112_12_gram532_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram532_right := by decide +kernel

private def box12112_12_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram532_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram533_run0 : Option (Grid 12) := box12112_12_gram533_run0Rows.map Grid.ofRows
private theorem box12112_12_gram533_run0_eq : (box12112_12_gram532_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram533_run0 := by decide +kernel

private theorem box12112_12_gram533_run : box12112_12_gram532_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram533_run0 :=
  box12112_12_gram533_run0_eq

private def box12112_12_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram533_run0 0 0 2 3 (69255025024358) false).map Grid.toRows)
private def box12112_12_gram533_left : Option (Grid 12) := box12112_12_gram533_leftRows.map Grid.ofRows
private theorem box12112_12_gram533_left_eq : splitChild? row12112Orientation.signs box12112_12_gram533_run0 0 0 2 3 (69255025024358) false = box12112_12_gram533_left := by decide +kernel

private def box12112_12_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram533_run0 0 0 2 3 (69255025024358) true).map Grid.toRows)
private def box12112_12_gram533_right : Option (Grid 12) := box12112_12_gram533_rightRows.map Grid.ofRows
private theorem box12112_12_gram533_right_eq : splitChild? row12112Orientation.signs box12112_12_gram533_run0 0 0 2 3 (69255025024358) true = box12112_12_gram533_right := by decide +kernel

private def box12112_12_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram533_left.bind (run row12112Orientation.signs 30 0x21b7b1a5a1947183b563b263726381635182b372b1729162653281326132513276839283728391638163638253829362b16286526532613292712130))).map Grid.toRows)
private def box12112_12_gram534_run0 : Option (Grid 12) := box12112_12_gram534_run0Rows.map Grid.ofRows
private theorem box12112_12_gram534_run0_eq : (box12112_12_gram533_left.bind (run row12112Orientation.signs 30 0x21b7b1a5a1947183b563b263726381635182b372b1729162653281326132513276839283728391638163638253829362b16286526532613292712130)) = box12112_12_gram534_run0 := by decide +kernel

private theorem box12112_12_gram534_run : box12112_12_gram533_left.bind (run row12112Orientation.signs 30 0x21b7b1a5a1947183b563b263726381635182b372b1729162653281326132513276839283728391638163638253829362b16286526532613292712130) = box12112_12_gram534_run0 :=
  box12112_12_gram534_run0_eq

def box12112_12_gram534 : Tree 12 := .close 30 0x21b7b1a5a1947183b563b263726381635182b372b1729162653281326132513276839283728391638163638253829362b16286526532613292712130
private theorem box12112_12_gram534_checked : box12112_12_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram533_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram534_run (by decide +kernel)

private def box12112_12_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram533_right.bind (run row12112Orientation.signs 7 0x91639362b1628652613292712130))).map Grid.toRows)
private def box12112_12_gram535_run0 : Option (Grid 12) := box12112_12_gram535_run0Rows.map Grid.ofRows
private theorem box12112_12_gram535_run0_eq : (box12112_12_gram533_right.bind (run row12112Orientation.signs 7 0x91639362b1628652613292712130)) = box12112_12_gram535_run0 := by decide +kernel

private theorem box12112_12_gram535_run : box12112_12_gram533_right.bind (run row12112Orientation.signs 7 0x91639362b1628652613292712130) = box12112_12_gram535_run0 :=
  box12112_12_gram535_run0_eq

private def box12112_12_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram535_run0 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram535_left : Option (Grid 12) := box12112_12_gram535_leftRows.map Grid.ofRows
private theorem box12112_12_gram535_left_eq : splitChild? row12112Orientation.signs box12112_12_gram535_run0 0 0 3 6 (50268882868830) false = box12112_12_gram535_left := by decide +kernel

private def box12112_12_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram535_run0 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram535_right : Option (Grid 12) := box12112_12_gram535_rightRows.map Grid.ofRows
private theorem box12112_12_gram535_right_eq : splitChild? row12112Orientation.signs box12112_12_gram535_run0 0 0 3 6 (50268882868830) true = box12112_12_gram535_right := by decide +kernel

private def box12112_12_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram535_left.bind (run row12112Orientation.signs 3 0x768365326132))).map Grid.toRows)
private def box12112_12_gram536_run0 : Option (Grid 12) := box12112_12_gram536_run0Rows.map Grid.ofRows
private theorem box12112_12_gram536_run0_eq : (box12112_12_gram535_left.bind (run row12112Orientation.signs 3 0x768365326132)) = box12112_12_gram536_run0 := by decide +kernel

private theorem box12112_12_gram536_run : box12112_12_gram535_left.bind (run row12112Orientation.signs 3 0x768365326132) = box12112_12_gram536_run0 :=
  box12112_12_gram536_run0_eq

private def box12112_12_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram536_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram536_left : Option (Grid 12) := box12112_12_gram536_leftRows.map Grid.ofRows
private theorem box12112_12_gram536_left_eq : splitChild? row12112Orientation.signs box12112_12_gram536_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram536_left := by decide +kernel

private def box12112_12_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram536_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram536_right : Option (Grid 12) := box12112_12_gram536_rightRows.map Grid.ofRows
private theorem box12112_12_gram536_right_eq : splitChild? row12112Orientation.signs box12112_12_gram536_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram536_right := by decide +kernel

private def box12112_12_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram536_left.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372a194b26391825182b37281327132728381525132728575635382))).map Grid.toRows)
private def box12112_12_gram537_run0 : Option (Grid 12) := box12112_12_gram537_run0Rows.map Grid.ofRows
private theorem box12112_12_gram537_run0_eq : (box12112_12_gram536_left.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372a194b26391825182b37281327132728381525132728575635382)) = box12112_12_gram537_run0 := by decide +kernel

private theorem box12112_12_gram537_run : box12112_12_gram536_left.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372a194b26391825182b37281327132728381525132728575635382) = box12112_12_gram537_run0 :=
  box12112_12_gram537_run0_eq

def box12112_12_gram537 : Tree 12 := .close 18 0x21b7b1a5b563b263b372a194b26391825182b37281327132728381525132728575635382
private theorem box12112_12_gram537_checked : box12112_12_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram536_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram537_run (by decide +kernel)

private def box12112_12_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram536_right.bind (run row12112Orientation.signs 12 0x619491846483439143818461938684656582918286328132))).map Grid.toRows)
private def box12112_12_gram538_run0 : Option (Grid 12) := box12112_12_gram538_run0Rows.map Grid.ofRows
private theorem box12112_12_gram538_run0_eq : (box12112_12_gram536_right.bind (run row12112Orientation.signs 12 0x619491846483439143818461938684656582918286328132)) = box12112_12_gram538_run0 := by decide +kernel

private theorem box12112_12_gram538_run : box12112_12_gram536_right.bind (run row12112Orientation.signs 12 0x619491846483439143818461938684656582918286328132) = box12112_12_gram538_run0 :=
  box12112_12_gram538_run0_eq

def box12112_12_gram538 : Tree 12 := .close 12 0x619491846483439143818461938684656582918286328132
private theorem box12112_12_gram538_checked : box12112_12_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram538_run (by decide +kernel)

def box12112_12_gram536 : Tree 12 := .split 3 0x768365326132 2 8 (-101493843031803) box12112_12_gram537 box12112_12_gram538
private theorem box12112_12_gram536_checked : box12112_12_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram536_run box12112_12_gram536_left_eq box12112_12_gram536_right_eq box12112_12_gram537_checked box12112_12_gram538_checked

private def box12112_12_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram535_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285756372637063a1947683b263816391628652653261326032))).map Grid.toRows)
private def box12112_12_gram539_run0 : Option (Grid 12) := box12112_12_gram539_run0Rows.map Grid.ofRows
private theorem box12112_12_gram539_run0_eq : (box12112_12_gram535_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285756372637063a1947683b263816391628652653261326032)) = box12112_12_gram539_run0 := by decide +kernel

private theorem box12112_12_gram539_run : box12112_12_gram535_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285756372637063a1947683b263816391628652653261326032) = box12112_12_gram539_run0 :=
  box12112_12_gram539_run0_eq

private def box12112_12_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram539_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram539_left : Option (Grid 12) := box12112_12_gram539_leftRows.map Grid.ofRows
private theorem box12112_12_gram539_left_eq : splitChild? row12112Orientation.signs box12112_12_gram539_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram539_left := by decide +kernel

private def box12112_12_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram539_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram539_right : Option (Grid 12) := box12112_12_gram539_rightRows.map Grid.ofRows
private theorem box12112_12_gram539_right_eq : splitChild? row12112Orientation.signs box12112_12_gram539_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram539_right := by decide +kernel

private def box12112_12_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram539_left.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_12_gram540_run0 : Option (Grid 12) := box12112_12_gram540_run0Rows.map Grid.ofRows
private theorem box12112_12_gram540_run0_eq : (box12112_12_gram539_left.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372)) = box12112_12_gram540_run0 := by decide +kernel

private theorem box12112_12_gram540_run : box12112_12_gram539_left.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372) = box12112_12_gram540_run0 :=
  box12112_12_gram540_run0_eq

def box12112_12_gram540 : Tree 12 := .close 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372
private theorem box12112_12_gram540_checked : box12112_12_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram539_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram540_run (by decide +kernel)

private def box12112_12_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram539_right.bind (run row12112Orientation.signs 18 0x71b6b176b1a5768371836183b563816365826382538261825182b372b172863281327280))).map Grid.toRows)
private def box12112_12_gram541_run0 : Option (Grid 12) := box12112_12_gram541_run0Rows.map Grid.ofRows
private theorem box12112_12_gram541_run0_eq : (box12112_12_gram539_right.bind (run row12112Orientation.signs 18 0x71b6b176b1a5768371836183b563816365826382538261825182b372b172863281327280)) = box12112_12_gram541_run0 := by decide +kernel

private theorem box12112_12_gram541_run : box12112_12_gram539_right.bind (run row12112Orientation.signs 18 0x71b6b176b1a5768371836183b563816365826382538261825182b372b172863281327280) = box12112_12_gram541_run0 :=
  box12112_12_gram541_run0_eq

def box12112_12_gram541 : Tree 12 := .close 18 0x71b6b176b1a5768371836183b563816365826382538261825182b372b172863281327280
private theorem box12112_12_gram541_checked : box12112_12_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram541_run (by decide +kernel)

def box12112_12_gram539 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b3727285756372637063a1947683b263816391628652653261326032 2 8 (-101493843031803) box12112_12_gram540 box12112_12_gram541
private theorem box12112_12_gram539_checked : box12112_12_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram535_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram539_run box12112_12_gram539_left_eq box12112_12_gram539_right_eq box12112_12_gram540_checked box12112_12_gram541_checked

def box12112_12_gram535 : Tree 12 := .split 7 0x91639362b1628652613292712130 3 6 (50268882868830) box12112_12_gram536 box12112_12_gram539
private theorem box12112_12_gram535_checked : box12112_12_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram533_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram535_run box12112_12_gram535_left_eq box12112_12_gram535_right_eq box12112_12_gram536_checked box12112_12_gram539_checked

def box12112_12_gram533 : Tree 12 := .split 1 0x7285 2 3 (69255025024358) box12112_12_gram534 box12112_12_gram535
private theorem box12112_12_gram533_checked : box12112_12_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram532_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram533_run box12112_12_gram533_left_eq box12112_12_gram533_right_eq box12112_12_gram534_checked box12112_12_gram535_checked

private def box12112_12_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram532_right.bind (run row12112Orientation.signs 2 0x83628652))).map Grid.toRows)
private def box12112_12_gram542_run0 : Option (Grid 12) := box12112_12_gram542_run0Rows.map Grid.ofRows
private theorem box12112_12_gram542_run0_eq : (box12112_12_gram532_right.bind (run row12112Orientation.signs 2 0x83628652)) = box12112_12_gram542_run0 := by decide +kernel

private theorem box12112_12_gram542_run : box12112_12_gram532_right.bind (run row12112Orientation.signs 2 0x83628652) = box12112_12_gram542_run0 :=
  box12112_12_gram542_run0_eq

def box12112_12_gram542 : Tree 12 := .close 2 0x83628652
private theorem box12112_12_gram542_checked : box12112_12_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram542_run (by decide +kernel)

def box12112_12_gram532 : Tree 12 := .split 8 0x7563726351207683b263506365326032 2 8 (-89861023753828) box12112_12_gram533 box12112_12_gram542
private theorem box12112_12_gram532_checked : box12112_12_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram520_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram532_run box12112_12_gram532_left_eq box12112_12_gram532_right_eq box12112_12_gram533_checked box12112_12_gram542_checked

def box12112_12_gram520 : Tree 12 := .split 0 0x0 3 6 (38275011048465) box12112_12_gram521 box12112_12_gram532
private theorem box12112_12_gram520_checked : box12112_12_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram516_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram520_run box12112_12_gram520_left_eq box12112_12_gram520_right_eq box12112_12_gram521_checked box12112_12_gram532_checked

def box12112_12_gram516 : Tree 12 := .split 0 0x0 2 3 (52858052711565) box12112_12_gram517 box12112_12_gram520
private theorem box12112_12_gram516_checked : box12112_12_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram516_run box12112_12_gram516_left_eq box12112_12_gram516_right_eq box12112_12_gram517_checked box12112_12_gram520_checked

private def box12112_12_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram515_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_12_gram543_run0 : Option (Grid 12) := box12112_12_gram543_run0Rows.map Grid.ofRows
private theorem box12112_12_gram543_run0_eq : (box12112_12_gram515_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_12_gram543_run0 := by decide +kernel

private theorem box12112_12_gram543_run : box12112_12_gram515_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_12_gram543_run0 :=
  box12112_12_gram543_run0_eq

def box12112_12_gram543 : Tree 12 := .close 3 0x836286528632
private theorem box12112_12_gram543_checked : box12112_12_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram515_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram543_run (by decide +kernel)

def box12112_12_gram515 : Tree 12 := .split 3 0x613065326032 2 8 (-66595385197878) box12112_12_gram516 box12112_12_gram543
private theorem box12112_12_gram515_checked : box12112_12_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram515_run box12112_12_gram515_left_eq box12112_12_gram515_right_eq box12112_12_gram516_checked box12112_12_gram543_checked

private def box12112_12_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram514_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_12_gram544_run0 : Option (Grid 12) := box12112_12_gram544_run0Rows.map Grid.ofRows
private theorem box12112_12_gram544_run0_eq : (box12112_12_gram514_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_12_gram544_run0 := by decide +kernel

private theorem box12112_12_gram544_run : box12112_12_gram514_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_12_gram544_run0 :=
  box12112_12_gram544_run0_eq

private def box12112_12_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram544_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram544_left : Option (Grid 12) := box12112_12_gram544_leftRows.map Grid.ofRows
private theorem box12112_12_gram544_left_eq : splitChild? row12112Orientation.signs box12112_12_gram544_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram544_left := by decide +kernel

private def box12112_12_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram544_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram544_right : Option (Grid 12) := box12112_12_gram544_rightRows.map Grid.ofRows
private theorem box12112_12_gram544_right_eq : splitChild? row12112Orientation.signs box12112_12_gram544_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram544_right := by decide +kernel

private def box12112_12_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram544_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_12_gram545_run0 : Option (Grid 12) := box12112_12_gram545_run0Rows.map Grid.ofRows
private theorem box12112_12_gram545_run0_eq : (box12112_12_gram544_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_12_gram545_run0 := by decide +kernel

private theorem box12112_12_gram545_run : box12112_12_gram544_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_12_gram545_run0 :=
  box12112_12_gram545_run0_eq

private def box12112_12_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram545_run0 0 0 2 3 (52858052711565) false).map Grid.toRows)
private def box12112_12_gram545_left : Option (Grid 12) := box12112_12_gram545_leftRows.map Grid.ofRows
private theorem box12112_12_gram545_left_eq : splitChild? row12112Orientation.signs box12112_12_gram545_run0 0 0 2 3 (52858052711565) false = box12112_12_gram545_left := by decide +kernel

private def box12112_12_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram545_run0 0 0 2 3 (52858052711565) true).map Grid.toRows)
private def box12112_12_gram545_right : Option (Grid 12) := box12112_12_gram545_rightRows.map Grid.ofRows
private theorem box12112_12_gram545_right_eq : splitChild? row12112Orientation.signs box12112_12_gram545_run0 0 0 2 3 (52858052711565) true = box12112_12_gram545_right := by decide +kernel

private def box12112_12_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram545_left.bind (run row12112Orientation.signs 12 0x32b6b273b37272837263b362728582657563b26386326532))).map Grid.toRows)
private def box12112_12_gram546_run0 : Option (Grid 12) := box12112_12_gram546_run0Rows.map Grid.ofRows
private theorem box12112_12_gram546_run0_eq : (box12112_12_gram545_left.bind (run row12112Orientation.signs 12 0x32b6b273b37272837263b362728582657563b26386326532)) = box12112_12_gram546_run0 := by decide +kernel

private theorem box12112_12_gram546_run : box12112_12_gram545_left.bind (run row12112Orientation.signs 12 0x32b6b273b37272837263b362728582657563b26386326532) = box12112_12_gram546_run0 :=
  box12112_12_gram546_run0_eq

def box12112_12_gram546 : Tree 12 := .close 12 0x32b6b273b37272837263b362728582657563b26386326532
private theorem box12112_12_gram546_checked : box12112_12_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram546_run (by decide +kernel)

private def box12112_12_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram545_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_12_gram547_run0 : Option (Grid 12) := box12112_12_gram547_run0Rows.map Grid.ofRows
private theorem box12112_12_gram547_run0_eq : (box12112_12_gram545_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_12_gram547_run0 := by decide +kernel

private theorem box12112_12_gram547_run : box12112_12_gram545_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_12_gram547_run0 :=
  box12112_12_gram547_run0_eq

private def box12112_12_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram547_run0 0 0 3 6 (86250498329925) false).map Grid.toRows)
private def box12112_12_gram547_left : Option (Grid 12) := box12112_12_gram547_leftRows.map Grid.ofRows
private theorem box12112_12_gram547_left_eq : splitChild? row12112Orientation.signs box12112_12_gram547_run0 0 0 3 6 (86250498329925) false = box12112_12_gram547_left := by decide +kernel

private def box12112_12_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram547_run0 0 0 3 6 (86250498329925) true).map Grid.toRows)
private def box12112_12_gram547_right : Option (Grid 12) := box12112_12_gram547_rightRows.map Grid.ofRows
private theorem box12112_12_gram547_right_eq : splitChild? row12112Orientation.signs box12112_12_gram547_run0 0 0 3 6 (86250498329925) true = box12112_12_gram547_right := by decide +kernel

private def box12112_12_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram547_left.bind (run row12112Orientation.signs 4 0x5120768350636532))).map Grid.toRows)
private def box12112_12_gram548_run0 : Option (Grid 12) := box12112_12_gram548_run0Rows.map Grid.ofRows
private theorem box12112_12_gram548_run0_eq : (box12112_12_gram547_left.bind (run row12112Orientation.signs 4 0x5120768350636532)) = box12112_12_gram548_run0 := by decide +kernel

private theorem box12112_12_gram548_run : box12112_12_gram547_left.bind (run row12112Orientation.signs 4 0x5120768350636532) = box12112_12_gram548_run0 :=
  box12112_12_gram548_run0_eq

private def box12112_12_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram548_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram548_left : Option (Grid 12) := box12112_12_gram548_leftRows.map Grid.ofRows
private theorem box12112_12_gram548_left_eq : splitChild? row12112Orientation.signs box12112_12_gram548_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram548_left := by decide +kernel

private def box12112_12_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram548_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram548_right : Option (Grid 12) := box12112_12_gram548_rightRows.map Grid.ofRows
private theorem box12112_12_gram548_right_eq : splitChild? row12112Orientation.signs box12112_12_gram548_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram548_right := by decide +kernel

private theorem box12112_12_gram549_run : box12112_12_gram548_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram548_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram548_left

private def box12112_12_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram548_left 0 0 2 3 (69255025024358) false).map Grid.toRows)
private def box12112_12_gram549_left : Option (Grid 12) := box12112_12_gram549_leftRows.map Grid.ofRows
private theorem box12112_12_gram549_left_eq : splitChild? row12112Orientation.signs box12112_12_gram548_left 0 0 2 3 (69255025024358) false = box12112_12_gram549_left := by decide +kernel

private def box12112_12_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram548_left 0 0 2 3 (69255025024358) true).map Grid.toRows)
private def box12112_12_gram549_right : Option (Grid 12) := box12112_12_gram549_rightRows.map Grid.ofRows
private theorem box12112_12_gram549_right_eq : splitChild? row12112Orientation.signs box12112_12_gram548_left 0 0 2 3 (69255025024358) true = box12112_12_gram549_right := by decide +kernel

private def box12112_12_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram549_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_12_gram550_run0 : Option (Grid 12) := box12112_12_gram550_run0Rows.map Grid.ofRows
private theorem box12112_12_gram550_run0_eq : (box12112_12_gram549_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_12_gram550_run0 := by decide +kernel

private theorem box12112_12_gram550_run : box12112_12_gram549_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_12_gram550_run0 :=
  box12112_12_gram550_run0_eq

def box12112_12_gram550 : Tree 12 := .close 3 0x865286326532
private theorem box12112_12_gram550_checked : box12112_12_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram550_run (by decide +kernel)

private def box12112_12_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram549_right.bind (run row12112Orientation.signs 10 0x9271b1604210728575637263b063613251322130))).map Grid.toRows)
private def box12112_12_gram551_run0 : Option (Grid 12) := box12112_12_gram551_run0Rows.map Grid.ofRows
private theorem box12112_12_gram551_run0_eq : (box12112_12_gram549_right.bind (run row12112Orientation.signs 10 0x9271b1604210728575637263b063613251322130)) = box12112_12_gram551_run0 := by decide +kernel

private theorem box12112_12_gram551_run : box12112_12_gram549_right.bind (run row12112Orientation.signs 10 0x9271b1604210728575637263b063613251322130) = box12112_12_gram551_run0 :=
  box12112_12_gram551_run0_eq

private def box12112_12_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram551_run0 0 0 3 6 (74256626509560) false).map Grid.toRows)
private def box12112_12_gram551_left : Option (Grid 12) := box12112_12_gram551_leftRows.map Grid.ofRows
private theorem box12112_12_gram551_left_eq : splitChild? row12112Orientation.signs box12112_12_gram551_run0 0 0 3 6 (74256626509560) false = box12112_12_gram551_left := by decide +kernel

private def box12112_12_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram551_run0 0 0 3 6 (74256626509560) true).map Grid.toRows)
private def box12112_12_gram551_right : Option (Grid 12) := box12112_12_gram551_rightRows.map Grid.ofRows
private theorem box12112_12_gram551_right_eq : splitChild? row12112Orientation.signs box12112_12_gram551_run0 0 0 3 6 (74256626509560) true = box12112_12_gram551_right := by decide +kernel

private def box12112_12_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram551_left.bind (run row12112Orientation.signs 32 0xb194b983b873b863b4535482b372b17284628632643242b1b32164304210b1a58673b563b263b372b17276327132439140317283b263b37293624391927172857563b26372639362a19476839162653261326032))).map Grid.toRows)
private def box12112_12_gram552_run0 : Option (Grid 12) := box12112_12_gram552_run0Rows.map Grid.ofRows
private theorem box12112_12_gram552_run0_eq : (box12112_12_gram551_left.bind (run row12112Orientation.signs 32 0xb194b983b873b863b4535482b372b17284628632643242b1b32164304210b1a58673b563b263b372b17276327132439140317283b263b37293624391927172857563b26372639362a19476839162653261326032)) = box12112_12_gram552_run0 := by decide +kernel

private def box12112_12_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram552_run0.bind (run row12112Orientation.signs 10 0xb194b983b873b863b4535482b372b17284628632))).map Grid.toRows)
private def box12112_12_gram552_run32 : Option (Grid 12) := box12112_12_gram552_run32Rows.map Grid.ofRows
private theorem box12112_12_gram552_run32_eq : (box12112_12_gram552_run0.bind (run row12112Orientation.signs 10 0xb194b983b873b863b4535482b372b17284628632)) = box12112_12_gram552_run32 := by decide +kernel

private theorem box12112_12_gram552_run : box12112_12_gram551_left.bind (run row12112Orientation.signs 42 0xb194b983b873b863b4535482b372b17284628632643242b1b32164304210b1a58673b563b263b372b17276327132439140317283b263b37293624391927172857563b26372639362a19476839162653261326032) = box12112_12_gram552_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb194b983b873b863b4535482b372b17284628632643242b1b32164304210b1a58673b563b263b372b17276327132439140317283b263b37293624391927172857563b26372639362a19476839162653261326032 box12112_12_gram552_run0_eq (box12112_12_gram552_run32_eq)

def box12112_12_gram552 : Tree 12 := .close 42 0xb194b983b873b863b4535482b372b17284628632643242b1b32164304210b1a58673b563b263b372b17276327132439140317283b263b37293624391927172857563b26372639362a19476839162653261326032
private theorem box12112_12_gram552_checked : box12112_12_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram551_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram552_run (by decide +kernel)

private def box12112_12_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram551_right.bind (run row12112Orientation.signs 32 0xb5a3b563b372a352a2b1b321a321a2b7a3b6b1a5b563b263b372b1727132a341a72143217283b2637263b3724391a2517285a19476837563b2639362916265326132))).map Grid.toRows)
private def box12112_12_gram553_run0 : Option (Grid 12) := box12112_12_gram553_run0Rows.map Grid.ofRows
private theorem box12112_12_gram553_run0_eq : (box12112_12_gram551_right.bind (run row12112Orientation.signs 32 0xb5a3b563b372a352a2b1b321a321a2b7a3b6b1a5b563b263b372b1727132a341a72143217283b2637263b3724391a2517285a19476837563b2639362916265326132)) = box12112_12_gram553_run0 := by decide +kernel

private def box12112_12_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram553_run0.bind (run row12112Orientation.signs 1 0xb5a3))).map Grid.toRows)
private def box12112_12_gram553_run32 : Option (Grid 12) := box12112_12_gram553_run32Rows.map Grid.ofRows
private theorem box12112_12_gram553_run32_eq : (box12112_12_gram553_run0.bind (run row12112Orientation.signs 1 0xb5a3)) = box12112_12_gram553_run32 := by decide +kernel

private theorem box12112_12_gram553_run : box12112_12_gram551_right.bind (run row12112Orientation.signs 33 0xb5a3b563b372a352a2b1b321a321a2b7a3b6b1a5b563b263b372b1727132a341a72143217283b2637263b3724391a2517285a19476837563b2639362916265326132) = box12112_12_gram553_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb5a3b563b372a352a2b1b321a321a2b7a3b6b1a5b563b263b372b1727132a341a72143217283b2637263b3724391a2517285a19476837563b2639362916265326132 box12112_12_gram553_run0_eq (box12112_12_gram553_run32_eq)

def box12112_12_gram553 : Tree 12 := .close 33 0xb5a3b563b372a352a2b1b321a321a2b7a3b6b1a5b563b263b372b1727132a341a72143217283b2637263b3724391a2517285a19476837563b2639362916265326132
private theorem box12112_12_gram553_checked : box12112_12_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram551_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram553_run (by decide +kernel)

def box12112_12_gram551 : Tree 12 := .split 10 0x9271b1604210728575637263b063613251322130 3 6 (74256626509560) box12112_12_gram552 box12112_12_gram553
private theorem box12112_12_gram551_checked : box12112_12_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram549_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram551_run box12112_12_gram551_left_eq box12112_12_gram551_right_eq box12112_12_gram552_checked box12112_12_gram553_checked

def box12112_12_gram549 : Tree 12 := .split 0 0x0 2 3 (69255025024358) box12112_12_gram550 box12112_12_gram551
private theorem box12112_12_gram549_checked : box12112_12_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram548_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram549_run box12112_12_gram549_left_eq box12112_12_gram549_right_eq box12112_12_gram550_checked box12112_12_gram551_checked

private def box12112_12_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram548_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_12_gram554_run0 : Option (Grid 12) := box12112_12_gram554_run0Rows.map Grid.ofRows
private theorem box12112_12_gram554_run0_eq : (box12112_12_gram548_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_12_gram554_run0 := by decide +kernel

private theorem box12112_12_gram554_run : box12112_12_gram548_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_12_gram554_run0 :=
  box12112_12_gram554_run0_eq

def box12112_12_gram554 : Tree 12 := .close 2 0x86528632
private theorem box12112_12_gram554_checked : box12112_12_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram548_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram554_run (by decide +kernel)

def box12112_12_gram548 : Tree 12 := .split 4 0x5120768350636532 2 8 (-89861023753828) box12112_12_gram549 box12112_12_gram554
private theorem box12112_12_gram548_checked : box12112_12_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram547_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram548_run box12112_12_gram548_left_eq box12112_12_gram548_right_eq box12112_12_gram549_checked box12112_12_gram554_checked

private def box12112_12_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram547_right.bind (run row12112Orientation.signs 15 0xb387b873b263b362b387b873b263b362b3877683b863b263865265326032))).map Grid.toRows)
private def box12112_12_gram555_run0 : Option (Grid 12) := box12112_12_gram555_run0Rows.map Grid.ofRows
private theorem box12112_12_gram555_run0_eq : (box12112_12_gram547_right.bind (run row12112Orientation.signs 15 0xb387b873b263b362b387b873b263b362b3877683b863b263865265326032)) = box12112_12_gram555_run0 := by decide +kernel

private theorem box12112_12_gram555_run : box12112_12_gram547_right.bind (run row12112Orientation.signs 15 0xb387b873b263b362b387b873b263b362b3877683b863b263865265326032) = box12112_12_gram555_run0 :=
  box12112_12_gram555_run0_eq

private def box12112_12_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram555_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram555_left : Option (Grid 12) := box12112_12_gram555_leftRows.map Grid.ofRows
private theorem box12112_12_gram555_left_eq : splitChild? row12112Orientation.signs box12112_12_gram555_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram555_left := by decide +kernel

private def box12112_12_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram555_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram555_right : Option (Grid 12) := box12112_12_gram555_rightRows.map Grid.ofRows
private theorem box12112_12_gram555_right_eq : splitChild? row12112Orientation.signs box12112_12_gram555_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram555_right := by decide +kernel

private def box12112_12_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram555_left.bind (run row12112Orientation.signs 4 0xb263b387b873b362))).map Grid.toRows)
private def box12112_12_gram556_run0 : Option (Grid 12) := box12112_12_gram556_run0Rows.map Grid.ofRows
private theorem box12112_12_gram556_run0_eq : (box12112_12_gram555_left.bind (run row12112Orientation.signs 4 0xb263b387b873b362)) = box12112_12_gram556_run0 := by decide +kernel

private theorem box12112_12_gram556_run : box12112_12_gram555_left.bind (run row12112Orientation.signs 4 0xb263b387b873b362) = box12112_12_gram556_run0 :=
  box12112_12_gram556_run0_eq

private def box12112_12_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram556_run0 0 0 2 3 (69255025024358) false).map Grid.toRows)
private def box12112_12_gram556_left : Option (Grid 12) := box12112_12_gram556_leftRows.map Grid.ofRows
private theorem box12112_12_gram556_left_eq : splitChild? row12112Orientation.signs box12112_12_gram556_run0 0 0 2 3 (69255025024358) false = box12112_12_gram556_left := by decide +kernel

private def box12112_12_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram556_run0 0 0 2 3 (69255025024358) true).map Grid.toRows)
private def box12112_12_gram556_right : Option (Grid 12) := box12112_12_gram556_rightRows.map Grid.ofRows
private theorem box12112_12_gram556_right_eq : splitChild? row12112Orientation.signs box12112_12_gram556_run0 0 0 2 3 (69255025024358) true = box12112_12_gram556_right := by decide +kernel

private def box12112_12_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram556_left.bind (run row12112Orientation.signs 4 0x8062863280326032))).map Grid.toRows)
private def box12112_12_gram557_run0 : Option (Grid 12) := box12112_12_gram557_run0Rows.map Grid.ofRows
private theorem box12112_12_gram557_run0_eq : (box12112_12_gram556_left.bind (run row12112Orientation.signs 4 0x8062863280326032)) = box12112_12_gram557_run0 := by decide +kernel

private theorem box12112_12_gram557_run : box12112_12_gram556_left.bind (run row12112Orientation.signs 4 0x8062863280326032) = box12112_12_gram557_run0 :=
  box12112_12_gram557_run0_eq

def box12112_12_gram557 : Tree 12 := .close 4 0x8062863280326032
private theorem box12112_12_gram557_checked : box12112_12_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram557_run (by decide +kernel)

private def box12112_12_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram556_right.bind (run row12112Orientation.signs 14 0x32b6b273b372b3627283b263b372b36272857563b2637263b3626532))).map Grid.toRows)
private def box12112_12_gram558_run0 : Option (Grid 12) := box12112_12_gram558_run0Rows.map Grid.ofRows
private theorem box12112_12_gram558_run0_eq : (box12112_12_gram556_right.bind (run row12112Orientation.signs 14 0x32b6b273b372b3627283b263b372b36272857563b2637263b3626532)) = box12112_12_gram558_run0 := by decide +kernel

private theorem box12112_12_gram558_run : box12112_12_gram556_right.bind (run row12112Orientation.signs 14 0x32b6b273b372b3627283b263b372b36272857563b2637263b3626532) = box12112_12_gram558_run0 :=
  box12112_12_gram558_run0_eq

def box12112_12_gram558 : Tree 12 := .close 14 0x32b6b273b372b3627283b263b372b36272857563b2637263b3626532
private theorem box12112_12_gram558_checked : box12112_12_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram558_run (by decide +kernel)

def box12112_12_gram556 : Tree 12 := .split 4 0xb263b387b873b362 2 3 (69255025024358) box12112_12_gram557 box12112_12_gram558
private theorem box12112_12_gram556_checked : box12112_12_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram555_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram556_run box12112_12_gram556_left_eq box12112_12_gram556_right_eq box12112_12_gram557_checked box12112_12_gram558_checked

private def box12112_12_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram555_right.bind (run row12112Orientation.signs 3 0x806286328620))).map Grid.toRows)
private def box12112_12_gram559_run0 : Option (Grid 12) := box12112_12_gram559_run0Rows.map Grid.ofRows
private theorem box12112_12_gram559_run0_eq : (box12112_12_gram555_right.bind (run row12112Orientation.signs 3 0x806286328620)) = box12112_12_gram559_run0 := by decide +kernel

private theorem box12112_12_gram559_run : box12112_12_gram555_right.bind (run row12112Orientation.signs 3 0x806286328620) = box12112_12_gram559_run0 :=
  box12112_12_gram559_run0_eq

def box12112_12_gram559 : Tree 12 := .close 3 0x806286328620
private theorem box12112_12_gram559_checked : box12112_12_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram555_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram559_run (by decide +kernel)

def box12112_12_gram555 : Tree 12 := .split 15 0xb387b873b263b362b387b873b263b362b3877683b863b263865265326032 2 8 (-89861023753828) box12112_12_gram556 box12112_12_gram559
private theorem box12112_12_gram555_checked : box12112_12_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram555_run box12112_12_gram555_left_eq box12112_12_gram555_right_eq box12112_12_gram556_checked box12112_12_gram559_checked

def box12112_12_gram547 : Tree 12 := .split 1 0x6032 3 6 (86250498329925) box12112_12_gram548 box12112_12_gram555
private theorem box12112_12_gram547_checked : box12112_12_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram545_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram547_run box12112_12_gram547_left_eq box12112_12_gram547_right_eq box12112_12_gram548_checked box12112_12_gram555_checked

def box12112_12_gram545 : Tree 12 := .split 1 0x6582 2 3 (52858052711565) box12112_12_gram546 box12112_12_gram547
private theorem box12112_12_gram545_checked : box12112_12_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram545_run box12112_12_gram545_left_eq box12112_12_gram545_right_eq box12112_12_gram546_checked box12112_12_gram547_checked

private def box12112_12_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram544_right.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_12_gram560_run0 : Option (Grid 12) := box12112_12_gram560_run0Rows.map Grid.ofRows
private theorem box12112_12_gram560_run0_eq : (box12112_12_gram544_right.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_12_gram560_run0 := by decide +kernel

private theorem box12112_12_gram560_run : box12112_12_gram544_right.bind (run row12112Orientation.signs 2 0x72856582) = box12112_12_gram560_run0 :=
  box12112_12_gram560_run0_eq

private def box12112_12_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram560_run0 0 0 2 3 (52858052711565) false).map Grid.toRows)
private def box12112_12_gram560_left : Option (Grid 12) := box12112_12_gram560_leftRows.map Grid.ofRows
private theorem box12112_12_gram560_left_eq : splitChild? row12112Orientation.signs box12112_12_gram560_run0 0 0 2 3 (52858052711565) false = box12112_12_gram560_left := by decide +kernel

private def box12112_12_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram560_run0 0 0 2 3 (52858052711565) true).map Grid.toRows)
private def box12112_12_gram560_right : Option (Grid 12) := box12112_12_gram560_rightRows.map Grid.ofRows
private theorem box12112_12_gram560_right_eq : splitChild? row12112Orientation.signs box12112_12_gram560_run0 0 0 2 3 (52858052711565) true = box12112_12_gram560_right := by decide +kernel

private def box12112_12_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram560_left.bind (run row12112Orientation.signs 3 0x728372636352))).map Grid.toRows)
private def box12112_12_gram561_run0 : Option (Grid 12) := box12112_12_gram561_run0Rows.map Grid.ofRows
private theorem box12112_12_gram561_run0_eq : (box12112_12_gram560_left.bind (run row12112Orientation.signs 3 0x728372636352)) = box12112_12_gram561_run0 := by decide +kernel

private theorem box12112_12_gram561_run : box12112_12_gram560_left.bind (run row12112Orientation.signs 3 0x728372636352) = box12112_12_gram561_run0 :=
  box12112_12_gram561_run0_eq

def box12112_12_gram561 : Tree 12 := .close 3 0x728372636352
private theorem box12112_12_gram561_checked : box12112_12_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram560_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram561_run (by decide +kernel)

private def box12112_12_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram560_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_12_gram562_run0 : Option (Grid 12) := box12112_12_gram562_run0Rows.map Grid.ofRows
private theorem box12112_12_gram562_run0_eq : (box12112_12_gram560_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_12_gram562_run0 := by decide +kernel

private theorem box12112_12_gram562_run : box12112_12_gram560_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_12_gram562_run0 :=
  box12112_12_gram562_run0_eq

def box12112_12_gram562 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_12_gram562_checked : box12112_12_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram560_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram562_run (by decide +kernel)

def box12112_12_gram560 : Tree 12 := .split 2 0x72856582 2 3 (52858052711565) box12112_12_gram561 box12112_12_gram562
private theorem box12112_12_gram560_checked : box12112_12_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram544_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram560_run box12112_12_gram560_left_eq box12112_12_gram560_right_eq box12112_12_gram561_checked box12112_12_gram562_checked

def box12112_12_gram544 : Tree 12 := .split 2 0x61308673 2 8 (-66595385197878) box12112_12_gram545 box12112_12_gram560
private theorem box12112_12_gram544_checked : box12112_12_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram514_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram544_run box12112_12_gram544_left_eq box12112_12_gram544_right_eq box12112_12_gram545_checked box12112_12_gram560_checked

def box12112_12_gram514 : Tree 12 := .split 0 0x0 3 6 (62262754689195) box12112_12_gram515 box12112_12_gram544
theorem box12112_12_gram514_checked : box12112_12_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram514_run box12112_12_gram514_left_eq box12112_12_gram514_right_eq box12112_12_gram515_checked box12112_12_gram544_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
