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
private theorem box12112_19_gram511_run : box12112_19_gram510_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram510_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram510_left

private def box12112_19_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram510_left 0 0 3 6 (40959856402035) false).map Grid.toRows)
private def box12112_19_gram511_left : Option (Grid 12) := box12112_19_gram511_leftRows.map Grid.ofRows
private theorem box12112_19_gram511_left_eq : splitChild? row12112Orientation.signs box12112_19_gram510_left 0 0 3 6 (40959856402035) false = box12112_19_gram511_left := by decide +kernel

private def box12112_19_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram510_left 0 0 3 6 (40959856402035) true).map Grid.toRows)
private def box12112_19_gram511_right : Option (Grid 12) := box12112_19_gram511_rightRows.map Grid.ofRows
private theorem box12112_19_gram511_right_eq : splitChild? row12112Orientation.signs box12112_19_gram510_left 0 0 3 6 (40959856402035) true = box12112_19_gram511_right := by decide +kernel

private theorem box12112_19_gram512_run : box12112_19_gram511_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram511_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram511_left

private def box12112_19_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram511_left 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram512_left : Option (Grid 12) := box12112_19_gram512_leftRows.map Grid.ofRows
private theorem box12112_19_gram512_left_eq : splitChild? row12112Orientation.signs box12112_19_gram511_left 0 0 2 3 (47601019977216) false = box12112_19_gram512_left := by decide +kernel

private def box12112_19_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram511_left 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram512_right : Option (Grid 12) := box12112_19_gram512_rightRows.map Grid.ofRows
private theorem box12112_19_gram512_right_eq : splitChild? row12112Orientation.signs box12112_19_gram511_left 0 0 2 3 (47601019977216) true = box12112_19_gram512_right := by decide +kernel

private def box12112_19_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram512_left.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_19_gram513_run0 : Option (Grid 12) := box12112_19_gram513_run0Rows.map Grid.ofRows
private theorem box12112_19_gram513_run0_eq : (box12112_19_gram512_left.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_19_gram513_run0 := by decide +kernel

private theorem box12112_19_gram513_run : box12112_19_gram512_left.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_19_gram513_run0 :=
  box12112_19_gram513_run0_eq

private def box12112_19_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram513_run0 0 0 2 8 (-184529626984457) false).map Grid.toRows)
private def box12112_19_gram513_left : Option (Grid 12) := box12112_19_gram513_leftRows.map Grid.ofRows
private theorem box12112_19_gram513_left_eq : splitChild? row12112Orientation.signs box12112_19_gram513_run0 0 0 2 8 (-184529626984457) false = box12112_19_gram513_left := by decide +kernel

private def box12112_19_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram513_run0 0 0 2 8 (-184529626984457) true).map Grid.toRows)
private def box12112_19_gram513_right : Option (Grid 12) := box12112_19_gram513_rightRows.map Grid.ofRows
private theorem box12112_19_gram513_right_eq : splitChild? row12112Orientation.signs box12112_19_gram513_run0 0 0 2 8 (-184529626984457) true = box12112_19_gram513_right := by decide +kernel

private def box12112_19_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram513_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram514_run0 : Option (Grid 12) := box12112_19_gram514_run0Rows.map Grid.ofRows
private theorem box12112_19_gram514_run0_eq : (box12112_19_gram513_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram514_run0 := by decide +kernel

private theorem box12112_19_gram514_run : box12112_19_gram513_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram514_run0 :=
  box12112_19_gram514_run0_eq

def box12112_19_gram514 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram514_checked : box12112_19_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram513_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram514_run (by decide +kernel)

private def box12112_19_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram513_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_19_gram515_run0 : Option (Grid 12) := box12112_19_gram515_run0Rows.map Grid.ofRows
private theorem box12112_19_gram515_run0_eq : (box12112_19_gram513_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_19_gram515_run0 := by decide +kernel

private theorem box12112_19_gram515_run : box12112_19_gram513_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_19_gram515_run0 :=
  box12112_19_gram515_run0_eq

private def box12112_19_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram515_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram515_left : Option (Grid 12) := box12112_19_gram515_leftRows.map Grid.ofRows
private theorem box12112_19_gram515_left_eq : splitChild? row12112Orientation.signs box12112_19_gram515_run0 0 0 3 6 (29065400273049) false = box12112_19_gram515_left := by decide +kernel

private def box12112_19_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram515_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram515_right : Option (Grid 12) := box12112_19_gram515_rightRows.map Grid.ofRows
private theorem box12112_19_gram515_right_eq : splitChild? row12112Orientation.signs box12112_19_gram515_run0 0 0 3 6 (29065400273049) true = box12112_19_gram515_right := by decide +kernel

private def box12112_19_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram515_left.bind (run row12112Orientation.signs 4 0x7285756376835163))).map Grid.toRows)
private def box12112_19_gram516_run0 : Option (Grid 12) := box12112_19_gram516_run0Rows.map Grid.ofRows
private theorem box12112_19_gram516_run0_eq : (box12112_19_gram515_left.bind (run row12112Orientation.signs 4 0x7285756376835163)) = box12112_19_gram516_run0 := by decide +kernel

private theorem box12112_19_gram516_run : box12112_19_gram515_left.bind (run row12112Orientation.signs 4 0x7285756376835163) = box12112_19_gram516_run0 :=
  box12112_19_gram516_run0_eq

private def box12112_19_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram516_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram516_left : Option (Grid 12) := box12112_19_gram516_leftRows.map Grid.ofRows
private theorem box12112_19_gram516_left_eq : splitChild? row12112Orientation.signs box12112_19_gram516_run0 0 0 2 3 (35731170198992) false = box12112_19_gram516_left := by decide +kernel

private def box12112_19_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram516_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram516_right : Option (Grid 12) := box12112_19_gram516_rightRows.map Grid.ofRows
private theorem box12112_19_gram516_right_eq : splitChild? row12112Orientation.signs box12112_19_gram516_run0 0 0 2 3 (35731170198992) true = box12112_19_gram516_right := by decide +kernel

private def box12112_19_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram516_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b37272857563b263763242107283516350626532613251322130))).map Grid.toRows)
private def box12112_19_gram517_run0 : Option (Grid 12) := box12112_19_gram517_run0Rows.map Grid.ofRows
private theorem box12112_19_gram517_run0_eq : (box12112_19_gram516_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b37272857563b263763242107283516350626532613251322130)) = box12112_19_gram517_run0 := by decide +kernel

private theorem box12112_19_gram517_run : box12112_19_gram516_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b37272857563b263763242107283516350626532613251322130) = box12112_19_gram517_run0 :=
  box12112_19_gram517_run0_eq

private def box12112_19_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram517_run0 0 0 2 8 (-173053319372765) false).map Grid.toRows)
private def box12112_19_gram517_left : Option (Grid 12) := box12112_19_gram517_leftRows.map Grid.ofRows
private theorem box12112_19_gram517_left_eq : splitChild? row12112Orientation.signs box12112_19_gram517_run0 0 0 2 8 (-173053319372765) false = box12112_19_gram517_left := by decide +kernel

private def box12112_19_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram517_run0 0 0 2 8 (-173053319372765) true).map Grid.toRows)
private def box12112_19_gram517_right : Option (Grid 12) := box12112_19_gram517_rightRows.map Grid.ofRows
private theorem box12112_19_gram517_right_eq : splitChild? row12112Orientation.signs box12112_19_gram517_run0 0 0 2 8 (-173053319372765) true = box12112_19_gram517_right := by decide +kernel

private def box12112_19_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram517_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram518_run0 : Option (Grid 12) := box12112_19_gram518_run0Rows.map Grid.ofRows
private theorem box12112_19_gram518_run0_eq : (box12112_19_gram517_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram518_run0 := by decide +kernel

private theorem box12112_19_gram518_run : box12112_19_gram517_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram518_run0 :=
  box12112_19_gram518_run0_eq

def box12112_19_gram518 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram518_checked : box12112_19_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram517_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram518_run (by decide +kernel)

private def box12112_19_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram517_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563b26343b2b372b43242514051431054bab563b263b372b43242514051431054ba7285b563b263b3727532405154ba7285b563b263b37275327285b2635082b372))).map Grid.toRows)
private def box12112_19_gram519_run0 : Option (Grid 12) := box12112_19_gram519_run0Rows.map Grid.ofRows
private theorem box12112_19_gram519_run0_eq : (box12112_19_gram517_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563b26343b2b372b43242514051431054bab563b263b372b43242514051431054ba7285b563b263b3727532405154ba7285b563b263b37275327285b2635082b372)) = box12112_19_gram519_run0 := by decide +kernel

private def box12112_19_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram519_run0.bind (run row12112Orientation.signs 15 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563))).map Grid.toRows)
private def box12112_19_gram519_run32 : Option (Grid 12) := box12112_19_gram519_run32Rows.map Grid.ofRows
private theorem box12112_19_gram519_run32_eq : (box12112_19_gram519_run0.bind (run row12112Orientation.signs 15 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563)) = box12112_19_gram519_run32 := by decide +kernel

private theorem box12112_19_gram519_run : box12112_19_gram517_right.bind (run row12112Orientation.signs 47 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563b26343b2b372b43242514051431054bab563b263b372b43242514051431054ba7285b563b263b3727532405154ba7285b563b263b37275327285b2635082b372) = box12112_19_gram519_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563b26343b2b372b43242514051431054bab563b263b372b43242514051431054ba7285b563b263b3727532405154ba7285b563b263b37275327285b2635082b372 box12112_19_gram519_run0_eq (box12112_19_gram519_run32_eq)

def box12112_19_gram519 : Tree 12 := .close 47 0xb1a4a154b432b132431054bab1a4a154b372b43242314031431054bab563b26343b2b372b43242514051431054bab563b263b372b43242514051431054ba7285b563b263b3727532405154ba7285b563b263b37275327285b2635082b372
private theorem box12112_19_gram519_checked : box12112_19_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram517_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram519_run (by decide +kernel)

def box12112_19_gram517 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b37272857563b263763242107283516350626532613251322130 2 8 (-173053319372765) box12112_19_gram518 box12112_19_gram519
private theorem box12112_19_gram517_checked : box12112_19_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram516_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram517_run box12112_19_gram517_left_eq box12112_19_gram517_right_eq box12112_19_gram518_checked box12112_19_gram519_checked

private def box12112_19_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram516_right.bind (run row12112Orientation.signs 13 0x3061619881969183865353829362863281326132603292712130))).map Grid.toRows)
private def box12112_19_gram520_run0 : Option (Grid 12) := box12112_19_gram520_run0Rows.map Grid.ofRows
private theorem box12112_19_gram520_run0_eq : (box12112_19_gram516_right.bind (run row12112Orientation.signs 13 0x3061619881969183865353829362863281326132603292712130)) = box12112_19_gram520_run0 := by decide +kernel

private theorem box12112_19_gram520_run : box12112_19_gram516_right.bind (run row12112Orientation.signs 13 0x3061619881969183865353829362863281326132603292712130) = box12112_19_gram520_run0 :=
  box12112_19_gram520_run0_eq

def box12112_19_gram520 : Tree 12 := .close 13 0x3061619881969183865353829362863281326132603292712130
private theorem box12112_19_gram520_checked : box12112_19_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram520_run (by decide +kernel)

def box12112_19_gram516 : Tree 12 := .split 4 0x7285756376835163 2 3 (35731170198992) box12112_19_gram517 box12112_19_gram520
private theorem box12112_19_gram516_checked : box12112_19_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram516_run box12112_19_gram516_left_eq box12112_19_gram516_right_eq box12112_19_gram517_checked box12112_19_gram520_checked

private def box12112_19_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram515_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b263b387b1657683b863b5635163))).map Grid.toRows)
private def box12112_19_gram521_run0 : Option (Grid 12) := box12112_19_gram521_run0Rows.map Grid.ofRows
private theorem box12112_19_gram521_run0_eq : (box12112_19_gram515_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b263b387b1657683b863b5635163)) = box12112_19_gram521_run0 := by decide +kernel

private theorem box12112_19_gram521_run : box12112_19_gram515_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b263b387b1657683b863b5635163) = box12112_19_gram521_run0 :=
  box12112_19_gram521_run0_eq

private def box12112_19_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram521_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram521_left : Option (Grid 12) := box12112_19_gram521_leftRows.map Grid.ofRows
private theorem box12112_19_gram521_left_eq : splitChild? row12112Orientation.signs box12112_19_gram521_run0 0 0 2 3 (35731170198992) false = box12112_19_gram521_left := by decide +kernel

private def box12112_19_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram521_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram521_right : Option (Grid 12) := box12112_19_gram521_rightRows.map Grid.ofRows
private theorem box12112_19_gram521_right_eq : splitChild? row12112Orientation.signs box12112_19_gram521_run0 0 0 2 3 (35731170198992) true = box12112_19_gram521_right := by decide +kernel

private def box12112_19_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram521_left.bind (run row12112Orientation.signs 17 0xb263b3727285b263b37275324210728572837563b263516350626532613251322130))).map Grid.toRows)
private def box12112_19_gram522_run0 : Option (Grid 12) := box12112_19_gram522_run0Rows.map Grid.ofRows
private theorem box12112_19_gram522_run0_eq : (box12112_19_gram521_left.bind (run row12112Orientation.signs 17 0xb263b3727285b263b37275324210728572837563b263516350626532613251322130)) = box12112_19_gram522_run0 := by decide +kernel

private theorem box12112_19_gram522_run : box12112_19_gram521_left.bind (run row12112Orientation.signs 17 0xb263b3727285b263b37275324210728572837563b263516350626532613251322130) = box12112_19_gram522_run0 :=
  box12112_19_gram522_run0_eq

private def box12112_19_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram522_run0 0 0 2 8 (-173053319372765) false).map Grid.toRows)
private def box12112_19_gram522_left : Option (Grid 12) := box12112_19_gram522_leftRows.map Grid.ofRows
private theorem box12112_19_gram522_left_eq : splitChild? row12112Orientation.signs box12112_19_gram522_run0 0 0 2 8 (-173053319372765) false = box12112_19_gram522_left := by decide +kernel

private def box12112_19_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram522_run0 0 0 2 8 (-173053319372765) true).map Grid.toRows)
private def box12112_19_gram522_right : Option (Grid 12) := box12112_19_gram522_rightRows.map Grid.ofRows
private theorem box12112_19_gram522_right_eq : splitChild? row12112Orientation.signs box12112_19_gram522_run0 0 0 2 8 (-173053319372765) true = box12112_19_gram522_right := by decide +kernel

private def box12112_19_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram522_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram523_run0 : Option (Grid 12) := box12112_19_gram523_run0Rows.map Grid.ofRows
private theorem box12112_19_gram523_run0_eq : (box12112_19_gram522_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram523_run0 := by decide +kernel

private theorem box12112_19_gram523_run : box12112_19_gram522_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram523_run0 :=
  box12112_19_gram523_run0_eq

def box12112_19_gram523 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram523_checked : box12112_19_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram522_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram523_run (by decide +kernel)

private def box12112_19_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram522_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72859265b563b2639582b3727532b43242514051431054bab563b263b372405154ba72859265b563b2635082b372))).map Grid.toRows)
private def box12112_19_gram524_run0 : Option (Grid 12) := box12112_19_gram524_run0Rows.map Grid.ofRows
private theorem box12112_19_gram524_run0_eq : (box12112_19_gram522_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72859265b563b2639582b3727532b43242514051431054bab563b263b372405154ba72859265b563b2635082b372)) = box12112_19_gram524_run0 := by decide +kernel

private def box12112_19_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram524_run0.bind (run row12112Orientation.signs 16 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b432423140314310))).map Grid.toRows)
private def box12112_19_gram524_run32 : Option (Grid 12) := box12112_19_gram524_run32Rows.map Grid.ofRows
private theorem box12112_19_gram524_run32_eq : (box12112_19_gram524_run0.bind (run row12112Orientation.signs 16 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b432423140314310)) = box12112_19_gram524_run32 := by decide +kernel

private theorem box12112_19_gram524_run : box12112_19_gram522_right.bind (run row12112Orientation.signs 48 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72859265b563b2639582b3727532b43242514051431054bab563b263b372405154ba72859265b563b2635082b372) = box12112_19_gram524_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72859265b563b2639582b3727532b43242514051431054bab563b263b372405154ba72859265b563b2635082b372 box12112_19_gram524_run0_eq (box12112_19_gram524_run32_eq)

def box12112_19_gram524 : Tree 12 := .close 48 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72859265b563b2639582b3727532b43242514051431054bab563b263b372405154ba72859265b563b2635082b372
private theorem box12112_19_gram524_checked : box12112_19_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram522_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram524_run (by decide +kernel)

def box12112_19_gram522 : Tree 12 := .split 17 0xb263b3727285b263b37275324210728572837563b263516350626532613251322130 2 8 (-173053319372765) box12112_19_gram523 box12112_19_gram524
private theorem box12112_19_gram522_checked : box12112_19_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram521_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram522_run box12112_19_gram522_left_eq box12112_19_gram522_right_eq box12112_19_gram523_checked box12112_19_gram524_checked

private def box12112_19_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram521_right.bind (run row12112Orientation.signs 32 0x21b7b1a5728571838273b563b2635163b3727532653251326198819653867285a194758372839183b26386535382b372936286326532b1328132613292712130))).map Grid.toRows)
private def box12112_19_gram525_run0 : Option (Grid 12) := box12112_19_gram525_run0Rows.map Grid.ofRows
private theorem box12112_19_gram525_run0_eq : (box12112_19_gram521_right.bind (run row12112Orientation.signs 32 0x21b7b1a5728571838273b563b2635163b3727532653251326198819653867285a194758372839183b26386535382b372936286326532b1328132613292712130)) = box12112_19_gram525_run0 := by decide +kernel

private theorem box12112_19_gram525_run : box12112_19_gram521_right.bind (run row12112Orientation.signs 32 0x21b7b1a5728571838273b563b2635163b3727532653251326198819653867285a194758372839183b26386535382b372936286326532b1328132613292712130) = box12112_19_gram525_run0 :=
  box12112_19_gram525_run0_eq

def box12112_19_gram525 : Tree 12 := .close 32 0x21b7b1a5728571838273b563b2635163b3727532653251326198819653867285a194758372839183b26386535382b372936286326532b1328132613292712130
private theorem box12112_19_gram525_checked : box12112_19_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram525_run (by decide +kernel)

def box12112_19_gram521 : Tree 12 := .split 15 0xb263b372b263b372b263b37272857563b263b387b1657683b863b5635163 2 3 (35731170198992) box12112_19_gram522 box12112_19_gram525
private theorem box12112_19_gram521_checked : box12112_19_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram521_run box12112_19_gram521_left_eq box12112_19_gram521_right_eq box12112_19_gram522_checked box12112_19_gram525_checked

def box12112_19_gram515 : Tree 12 := .split 1 0x8632 3 6 (29065400273049) box12112_19_gram516 box12112_19_gram521
private theorem box12112_19_gram515_checked : box12112_19_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram515_run box12112_19_gram515_left_eq box12112_19_gram515_right_eq box12112_19_gram516_checked box12112_19_gram521_checked

def box12112_19_gram513 : Tree 12 := .split 4 0x5162653261322130 2 8 (-184529626984457) box12112_19_gram514 box12112_19_gram515
private theorem box12112_19_gram513_checked : box12112_19_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram513_run box12112_19_gram513_left_eq box12112_19_gram513_right_eq box12112_19_gram514_checked box12112_19_gram515_checked

private def box12112_19_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram512_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram526_run0 : Option (Grid 12) := box12112_19_gram526_run0Rows.map Grid.ofRows
private theorem box12112_19_gram526_run0_eq : (box12112_19_gram512_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram526_run0 := by decide +kernel

private theorem box12112_19_gram526_run : box12112_19_gram512_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram526_run0 :=
  box12112_19_gram526_run0_eq

def box12112_19_gram526 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram526_checked : box12112_19_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram526_run (by decide +kernel)

def box12112_19_gram512 : Tree 12 := .split 0 0x0 2 3 (47601019977216) box12112_19_gram513 box12112_19_gram526
private theorem box12112_19_gram512_checked : box12112_19_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram512_run box12112_19_gram512_left_eq box12112_19_gram512_right_eq box12112_19_gram513_checked box12112_19_gram526_checked

private theorem box12112_19_gram527_run : box12112_19_gram511_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram511_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram511_right

private def box12112_19_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram511_right 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram527_left : Option (Grid 12) := box12112_19_gram527_leftRows.map Grid.ofRows
private theorem box12112_19_gram527_left_eq : splitChild? row12112Orientation.signs box12112_19_gram511_right 0 0 2 3 (47601019977216) false = box12112_19_gram527_left := by decide +kernel

private def box12112_19_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram511_right 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram527_right : Option (Grid 12) := box12112_19_gram527_rightRows.map Grid.ofRows
private theorem box12112_19_gram527_right_eq : splitChild? row12112Orientation.signs box12112_19_gram511_right 0 0 2 3 (47601019977216) true = box12112_19_gram527_right := by decide +kernel

private def box12112_19_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram527_left.bind (run row12112Orientation.signs 5 0x72835162653261322130))).map Grid.toRows)
private def box12112_19_gram528_run0 : Option (Grid 12) := box12112_19_gram528_run0Rows.map Grid.ofRows
private theorem box12112_19_gram528_run0_eq : (box12112_19_gram527_left.bind (run row12112Orientation.signs 5 0x72835162653261322130)) = box12112_19_gram528_run0 := by decide +kernel

private theorem box12112_19_gram528_run : box12112_19_gram527_left.bind (run row12112Orientation.signs 5 0x72835162653261322130) = box12112_19_gram528_run0 :=
  box12112_19_gram528_run0_eq

private def box12112_19_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram528_run0 0 0 2 8 (-184529626984457) false).map Grid.toRows)
private def box12112_19_gram528_left : Option (Grid 12) := box12112_19_gram528_leftRows.map Grid.ofRows
private theorem box12112_19_gram528_left_eq : splitChild? row12112Orientation.signs box12112_19_gram528_run0 0 0 2 8 (-184529626984457) false = box12112_19_gram528_left := by decide +kernel

private def box12112_19_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram528_run0 0 0 2 8 (-184529626984457) true).map Grid.toRows)
private def box12112_19_gram528_right : Option (Grid 12) := box12112_19_gram528_rightRows.map Grid.ofRows
private theorem box12112_19_gram528_right_eq : splitChild? row12112Orientation.signs box12112_19_gram528_run0 0 0 2 8 (-184529626984457) true = box12112_19_gram528_right := by decide +kernel

private def box12112_19_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram528_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram529_run0 : Option (Grid 12) := box12112_19_gram529_run0Rows.map Grid.ofRows
private theorem box12112_19_gram529_run0_eq : (box12112_19_gram528_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram529_run0 := by decide +kernel

private theorem box12112_19_gram529_run : box12112_19_gram528_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram529_run0 :=
  box12112_19_gram529_run0_eq

def box12112_19_gram529 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram529_checked : box12112_19_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram528_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram529_run (by decide +kernel)

private def box12112_19_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram528_right.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_19_gram530_run0 : Option (Grid 12) := box12112_19_gram530_run0Rows.map Grid.ofRows
private theorem box12112_19_gram530_run0_eq : (box12112_19_gram528_right.bind (run row12112Orientation.signs 1 0xb173)) = box12112_19_gram530_run0 := by decide +kernel

private theorem box12112_19_gram530_run : box12112_19_gram528_right.bind (run row12112Orientation.signs 1 0xb173) = box12112_19_gram530_run0 :=
  box12112_19_gram530_run0_eq

private def box12112_19_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram530_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram530_left : Option (Grid 12) := box12112_19_gram530_leftRows.map Grid.ofRows
private theorem box12112_19_gram530_left_eq : splitChild? row12112Orientation.signs box12112_19_gram530_run0 0 0 3 6 (52854312531021) false = box12112_19_gram530_left := by decide +kernel

private def box12112_19_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram530_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram530_right : Option (Grid 12) := box12112_19_gram530_rightRows.map Grid.ofRows
private theorem box12112_19_gram530_right_eq : splitChild? row12112Orientation.signs box12112_19_gram530_run0 0 0 3 6 (52854312531021) true = box12112_19_gram530_right := by decide +kernel

private def box12112_19_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram530_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b37272857563b2637683516386326532))).map Grid.toRows)
private def box12112_19_gram531_run0 : Option (Grid 12) := box12112_19_gram531_run0Rows.map Grid.ofRows
private theorem box12112_19_gram531_run0_eq : (box12112_19_gram530_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b37272857563b2637683516386326532)) = box12112_19_gram531_run0 := by decide +kernel

private theorem box12112_19_gram531_run : box12112_19_gram530_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b37272857563b2637683516386326532) = box12112_19_gram531_run0 :=
  box12112_19_gram531_run0_eq

private def box12112_19_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram531_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram531_left : Option (Grid 12) := box12112_19_gram531_leftRows.map Grid.ofRows
private theorem box12112_19_gram531_left_eq : splitChild? row12112Orientation.signs box12112_19_gram531_run0 0 0 2 3 (35731170198992) false = box12112_19_gram531_left := by decide +kernel

private def box12112_19_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram531_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram531_right : Option (Grid 12) := box12112_19_gram531_rightRows.map Grid.ofRows
private theorem box12112_19_gram531_right_eq : splitChild? row12112Orientation.signs box12112_19_gram531_run0 0 0 2 3 (35731170198992) true = box12112_19_gram531_right := by decide +kernel

private def box12112_19_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram531_left.bind (run row12112Orientation.signs 14 0xb263b3724210728572837563b26351635063b3726532613251322130))).map Grid.toRows)
private def box12112_19_gram532_run0 : Option (Grid 12) := box12112_19_gram532_run0Rows.map Grid.ofRows
private theorem box12112_19_gram532_run0_eq : (box12112_19_gram531_left.bind (run row12112Orientation.signs 14 0xb263b3724210728572837563b26351635063b3726532613251322130)) = box12112_19_gram532_run0 := by decide +kernel

private theorem box12112_19_gram532_run : box12112_19_gram531_left.bind (run row12112Orientation.signs 14 0xb263b3724210728572837563b26351635063b3726532613251322130) = box12112_19_gram532_run0 :=
  box12112_19_gram532_run0_eq

private def box12112_19_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram532_run0 0 0 2 8 (-173053319372765) false).map Grid.toRows)
private def box12112_19_gram532_left : Option (Grid 12) := box12112_19_gram532_leftRows.map Grid.ofRows
private theorem box12112_19_gram532_left_eq : splitChild? row12112Orientation.signs box12112_19_gram532_run0 0 0 2 8 (-173053319372765) false = box12112_19_gram532_left := by decide +kernel

private def box12112_19_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram532_run0 0 0 2 8 (-173053319372765) true).map Grid.toRows)
private def box12112_19_gram532_right : Option (Grid 12) := box12112_19_gram532_rightRows.map Grid.ofRows
private theorem box12112_19_gram532_right_eq : splitChild? row12112Orientation.signs box12112_19_gram532_run0 0 0 2 8 (-173053319372765) true = box12112_19_gram532_right := by decide +kernel

private def box12112_19_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram532_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram533_run0 : Option (Grid 12) := box12112_19_gram533_run0Rows.map Grid.ofRows
private theorem box12112_19_gram533_run0_eq : (box12112_19_gram532_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram533_run0 := by decide +kernel

private theorem box12112_19_gram533_run : box12112_19_gram532_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram533_run0 :=
  box12112_19_gram533_run0_eq

def box12112_19_gram533 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram533_checked : box12112_19_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram532_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram533_run (by decide +kernel)

private def box12112_19_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram532_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432431054bab432b13242314031431043b2b372b4324251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b5637563b26376b25082b372))).map Grid.toRows)
private def box12112_19_gram534_run0 : Option (Grid 12) := box12112_19_gram534_run0Rows.map Grid.ofRows
private theorem box12112_19_gram534_run0_eq : (box12112_19_gram532_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432431054bab432b13242314031431043b2b372b4324251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b5637563b26376b25082b372)) = box12112_19_gram534_run0 := by decide +kernel

private def box12112_19_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram534_run0.bind (run row12112Orientation.signs 3 0xb1a4a154b432))).map Grid.toRows)
private def box12112_19_gram534_run32 : Option (Grid 12) := box12112_19_gram534_run32Rows.map Grid.ofRows
private theorem box12112_19_gram534_run32_eq : (box12112_19_gram534_run0.bind (run row12112Orientation.signs 3 0xb1a4a154b432)) = box12112_19_gram534_run32 := by decide +kernel

private theorem box12112_19_gram534_run : box12112_19_gram532_right.bind (run row12112Orientation.signs 35 0xb1a4a154b432431054bab432b13242314031431043b2b372b4324251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b5637563b26376b25082b372) = box12112_19_gram534_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a154b432431054bab432b13242314031431043b2b372b4324251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b5637563b26376b25082b372 box12112_19_gram534_run0_eq (box12112_19_gram534_run32_eq)

def box12112_19_gram534 : Tree 12 := .close 35 0xb1a4a154b432431054bab432b13242314031431043b2b372b4324251405154bab563b263b372b4324251431054bab563b263b372405154ba7285b5637563b26376b25082b372
private theorem box12112_19_gram534_checked : box12112_19_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram534_run (by decide +kernel)

def box12112_19_gram532 : Tree 12 := .split 14 0xb263b3724210728572837563b26351635063b3726532613251322130 2 8 (-173053319372765) box12112_19_gram533 box12112_19_gram534
private theorem box12112_19_gram532_checked : box12112_19_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram532_run box12112_19_gram532_left_eq box12112_19_gram532_right_eq box12112_19_gram533_checked box12112_19_gram534_checked

private def box12112_19_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram531_right.bind (run row12112Orientation.signs 32 0xb1a5b563b372b172a15265325132a2b1b3215386b1a57285a1947583728391837183b563b26351638653b3825382b3729362815286326532b13281326132513292712130))).map Grid.toRows)
private def box12112_19_gram535_run0 : Option (Grid 12) := box12112_19_gram535_run0Rows.map Grid.ofRows
private theorem box12112_19_gram535_run0_eq : (box12112_19_gram531_right.bind (run row12112Orientation.signs 32 0xb1a5b563b372b172a15265325132a2b1b3215386b1a57285a1947583728391837183b563b26351638653b3825382b3729362815286326532b13281326132513292712130)) = box12112_19_gram535_run0 := by decide +kernel

private def box12112_19_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram535_run0.bind (run row12112Orientation.signs 2 0xb1a5b563))).map Grid.toRows)
private def box12112_19_gram535_run32 : Option (Grid 12) := box12112_19_gram535_run32Rows.map Grid.ofRows
private theorem box12112_19_gram535_run32_eq : (box12112_19_gram535_run0.bind (run row12112Orientation.signs 2 0xb1a5b563)) = box12112_19_gram535_run32 := by decide +kernel

private theorem box12112_19_gram535_run : box12112_19_gram531_right.bind (run row12112Orientation.signs 34 0xb1a5b563b372b172a15265325132a2b1b3215386b1a57285a1947583728391837183b563b26351638653b3825382b3729362815286326532b13281326132513292712130) = box12112_19_gram535_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5b563b372b172a15265325132a2b1b3215386b1a57285a1947583728391837183b563b26351638653b3825382b3729362815286326532b13281326132513292712130 box12112_19_gram535_run0_eq (box12112_19_gram535_run32_eq)

def box12112_19_gram535 : Tree 12 := .close 34 0xb1a5b563b372b172a15265325132a2b1b3215386b1a57285a1947583728391837183b563b26351638653b3825382b3729362815286326532b13281326132513292712130
private theorem box12112_19_gram535_checked : box12112_19_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram535_run (by decide +kernel)

def box12112_19_gram531 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b37272857563b2637683516386326532 2 3 (35731170198992) box12112_19_gram532 box12112_19_gram535
private theorem box12112_19_gram531_checked : box12112_19_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram531_run box12112_19_gram531_left_eq box12112_19_gram531_right_eq box12112_19_gram532_checked box12112_19_gram535_checked

private def box12112_19_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram530_right.bind (run row12112Orientation.signs 29 0x72857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b263b372b263b372763272857563b263516376326532))).map Grid.toRows)
private def box12112_19_gram536_run0 : Option (Grid 12) := box12112_19_gram536_run0Rows.map Grid.ofRows
private theorem box12112_19_gram536_run0_eq : (box12112_19_gram530_right.bind (run row12112Orientation.signs 29 0x72857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b263b372b263b372763272857563b263516376326532)) = box12112_19_gram536_run0 := by decide +kernel

private theorem box12112_19_gram536_run : box12112_19_gram530_right.bind (run row12112Orientation.signs 29 0x72857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b263b372b263b372763272857563b263516376326532) = box12112_19_gram536_run0 :=
  box12112_19_gram536_run0_eq

private def box12112_19_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram536_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram536_left : Option (Grid 12) := box12112_19_gram536_leftRows.map Grid.ofRows
private theorem box12112_19_gram536_left_eq : splitChild? row12112Orientation.signs box12112_19_gram536_run0 0 0 2 3 (35731170198992) false = box12112_19_gram536_left := by decide +kernel

private def box12112_19_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram536_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram536_right : Option (Grid 12) := box12112_19_gram536_rightRows.map Grid.ofRows
private theorem box12112_19_gram536_right_eq : splitChild? row12112Orientation.signs box12112_19_gram536_run0 0 0 2 3 (35731170198992) true = box12112_19_gram536_right := by decide +kernel

private def box12112_19_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram536_left.bind (run row12112Orientation.signs 32 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b3627132a2b8a8b57285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b3627283b26351635063b372b3626532613251322130))).map Grid.toRows)
private def box12112_19_gram537_run0 : Option (Grid 12) := box12112_19_gram537_run0Rows.map Grid.ofRows
private theorem box12112_19_gram537_run0_eq : (box12112_19_gram536_left.bind (run row12112Orientation.signs 32 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b3627132a2b8a8b57285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b3627283b26351635063b372b3626532613251322130)) = box12112_19_gram537_run0 := by decide +kernel

private def box12112_19_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram537_run0.bind (run row12112Orientation.signs 29 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b362))).map Grid.toRows)
private def box12112_19_gram537_run32 : Option (Grid 12) := box12112_19_gram537_run32Rows.map Grid.ofRows
private theorem box12112_19_gram537_run32_eq : (box12112_19_gram537_run0.bind (run row12112Orientation.signs 29 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b362)) = box12112_19_gram537_run32 := by decide +kernel

private theorem box12112_19_gram537_run : box12112_19_gram536_left.bind (run row12112Orientation.signs 61 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b3627132a2b8a8b57285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b3627283b26351635063b372b3626532613251322130) = box12112_19_gram537_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b3627132a2b8a8b57285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b3627283b26351635063b372b3626532613251322130 box12112_19_gram537_run0_eq (box12112_19_gram537_run32_eq)

private def box12112_19_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram537_run32 0 0 2 8 (-173053319372765) false).map Grid.toRows)
private def box12112_19_gram537_left : Option (Grid 12) := box12112_19_gram537_leftRows.map Grid.ofRows
private theorem box12112_19_gram537_left_eq : splitChild? row12112Orientation.signs box12112_19_gram537_run32 0 0 2 8 (-173053319372765) false = box12112_19_gram537_left := by decide +kernel

private def box12112_19_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram537_run32 0 0 2 8 (-173053319372765) true).map Grid.toRows)
private def box12112_19_gram537_right : Option (Grid 12) := box12112_19_gram537_rightRows.map Grid.ofRows
private theorem box12112_19_gram537_right_eq : splitChild? row12112Orientation.signs box12112_19_gram537_run32 0 0 2 8 (-173053319372765) true = box12112_19_gram537_right := by decide +kernel

private def box12112_19_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram537_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram538_run0 : Option (Grid 12) := box12112_19_gram538_run0Rows.map Grid.ofRows
private theorem box12112_19_gram538_run0_eq : (box12112_19_gram537_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram538_run0 := by decide +kernel

private theorem box12112_19_gram538_run : box12112_19_gram537_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram538_run0 :=
  box12112_19_gram538_run0_eq

def box12112_19_gram538 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram538_checked : box12112_19_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram538_run (by decide +kernel)

private def box12112_19_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram537_right.bind (run row12112Orientation.signs 32 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5728572b3b873b5637563b26376b2a3b2b372a352405154baa2b8a3b7a8b5a2857285b873b5637563b26376b25082b372b362a721))).map Grid.toRows)
private def box12112_19_gram539_run0 : Option (Grid 12) := box12112_19_gram539_run0Rows.map Grid.ofRows
private theorem box12112_19_gram539_run0_eq : (box12112_19_gram537_right.bind (run row12112Orientation.signs 32 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5728572b3b873b5637563b26376b2a3b2b372a352405154baa2b8a3b7a8b5a2857285b873b5637563b26376b25082b372b362a721)) = box12112_19_gram539_run0 := by decide +kernel

private def box12112_19_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram539_run0.bind (run row12112Orientation.signs 20 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251))).map Grid.toRows)
private def box12112_19_gram539_run32 : Option (Grid 12) := box12112_19_gram539_run32Rows.map Grid.ofRows
private theorem box12112_19_gram539_run32_eq : (box12112_19_gram539_run0.bind (run row12112Orientation.signs 20 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251)) = box12112_19_gram539_run32 := by decide +kernel

private theorem box12112_19_gram539_run : box12112_19_gram537_right.bind (run row12112Orientation.signs 52 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5728572b3b873b5637563b26376b2a3b2b372a352405154baa2b8a3b7a8b5a2857285b873b5637563b26376b25082b372b362a721) = box12112_19_gram539_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5728572b3b873b5637563b26376b2a3b2b372a352405154baa2b8a3b7a8b5a2857285b873b5637563b26376b25082b372b362a721 box12112_19_gram539_run0_eq (box12112_19_gram539_run32_eq)

def box12112_19_gram539 : Tree 12 := .close 52 0xb372b34243514251325154ba51ba42a57285b5637563b26376b2b372b362b532b432b132a1324251431054baa3b8a2b8a8b542a5728572b3b873b5637563b26376b2a3b2b372a352405154baa2b8a3b7a8b5a2857285b873b5637563b26376b25082b372b362a721
private theorem box12112_19_gram539_checked : box12112_19_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram537_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram539_run (by decide +kernel)

def box12112_19_gram537 : Tree 12 := .split 61 0xa8b5a2857285b873b5637563b26376b2b372b36272857563b26376b2b372b362a15272857563b26376b2b372b36272857563b26376b2b372b3627132a2b8a8b57285b873b5637563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b3627283b26351635063b372b3626532613251322130 2 8 (-173053319372765) box12112_19_gram538 box12112_19_gram539
private theorem box12112_19_gram537_checked : box12112_19_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram537_run box12112_19_gram537_left_eq box12112_19_gram537_right_eq box12112_19_gram538_checked box12112_19_gram539_checked

private def box12112_19_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram536_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b372b1729362a15265325132a2b19271b3215386b1a57285a1947583728391837183b563b263516386535382b372b3629362815286326532b13281326132513292712130))).map Grid.toRows)
private def box12112_19_gram540_run0 : Option (Grid 12) := box12112_19_gram540_run0Rows.map Grid.ofRows
private theorem box12112_19_gram540_run0_eq : (box12112_19_gram536_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b372b1729362a15265325132a2b19271b3215386b1a57285a1947583728391837183b563b263516386535382b372b3629362815286326532b13281326132513292712130)) = box12112_19_gram540_run0 := by decide +kernel

private def box12112_19_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram540_run0.bind (run row12112Orientation.signs 6 0xb1a5a1949183b563b372b172))).map Grid.toRows)
private def box12112_19_gram540_run32 : Option (Grid 12) := box12112_19_gram540_run32Rows.map Grid.ofRows
private theorem box12112_19_gram540_run32_eq : (box12112_19_gram540_run0.bind (run row12112Orientation.signs 6 0xb1a5a1949183b563b372b172)) = box12112_19_gram540_run32 := by decide +kernel

private theorem box12112_19_gram540_run : box12112_19_gram536_right.bind (run row12112Orientation.signs 38 0xb1a5a1949183b563b372b1729362a15265325132a2b19271b3215386b1a57285a1947583728391837183b563b263516386535382b372b3629362815286326532b13281326132513292712130) = box12112_19_gram540_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a5a1949183b563b372b1729362a15265325132a2b19271b3215386b1a57285a1947583728391837183b563b263516386535382b372b3629362815286326532b13281326132513292712130 box12112_19_gram540_run0_eq (box12112_19_gram540_run32_eq)

def box12112_19_gram540 : Tree 12 := .close 38 0xb1a5a1949183b563b372b1729362a15265325132a2b19271b3215386b1a57285a1947583728391837183b563b263516386535382b372b3629362815286326532b13281326132513292712130
private theorem box12112_19_gram540_checked : box12112_19_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram540_run (by decide +kernel)

def box12112_19_gram536 : Tree 12 := .split 29 0x72857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b263b372b263b372763272857563b263516376326532 2 3 (35731170198992) box12112_19_gram537 box12112_19_gram540
private theorem box12112_19_gram536_checked : box12112_19_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram536_run box12112_19_gram536_left_eq box12112_19_gram536_right_eq box12112_19_gram537_checked box12112_19_gram540_checked

def box12112_19_gram530 : Tree 12 := .split 1 0xb173 3 6 (52854312531021) box12112_19_gram531 box12112_19_gram536
private theorem box12112_19_gram530_checked : box12112_19_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram528_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram530_run box12112_19_gram530_left_eq box12112_19_gram530_right_eq box12112_19_gram531_checked box12112_19_gram536_checked

def box12112_19_gram528 : Tree 12 := .split 5 0x72835162653261322130 2 8 (-184529626984457) box12112_19_gram529 box12112_19_gram530
private theorem box12112_19_gram528_checked : box12112_19_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram528_run box12112_19_gram528_left_eq box12112_19_gram528_right_eq box12112_19_gram529_checked box12112_19_gram530_checked

private def box12112_19_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram527_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram541_run0 : Option (Grid 12) := box12112_19_gram541_run0Rows.map Grid.ofRows
private theorem box12112_19_gram541_run0_eq : (box12112_19_gram527_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram541_run0 := by decide +kernel

private theorem box12112_19_gram541_run : box12112_19_gram527_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram541_run0 :=
  box12112_19_gram541_run0_eq

def box12112_19_gram541 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram541_checked : box12112_19_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram541_run (by decide +kernel)

def box12112_19_gram527 : Tree 12 := .split 0 0x0 2 3 (47601019977216) box12112_19_gram528 box12112_19_gram541
private theorem box12112_19_gram527_checked : box12112_19_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram511_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram527_run box12112_19_gram527_left_eq box12112_19_gram527_right_eq box12112_19_gram528_checked box12112_19_gram541_checked

def box12112_19_gram511 : Tree 12 := .split 0 0x0 3 6 (40959856402035) box12112_19_gram512 box12112_19_gram527
theorem box12112_19_gram511_checked : box12112_19_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram511_run box12112_19_gram511_left_eq box12112_19_gram511_right_eq box12112_19_gram512_checked box12112_19_gram527_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
