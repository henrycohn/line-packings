module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_18_gram475_run : box12112_18_gram474_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram474_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram474_left

private def box12112_18_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram474_left 0 0 2 3 (47626772998085) false).map Grid.toRows)
private def box12112_18_gram475_left : Option (Grid 12) := box12112_18_gram475_leftRows.map Grid.ofRows
private theorem box12112_18_gram475_left_eq : splitChild? row12112Orientation.signs box12112_18_gram474_left 0 0 2 3 (47626772998085) false = box12112_18_gram475_left := by decide +kernel

private def box12112_18_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram474_left 0 0 2 3 (47626772998085) true).map Grid.toRows)
private def box12112_18_gram475_right : Option (Grid 12) := box12112_18_gram475_rightRows.map Grid.ofRows
private theorem box12112_18_gram475_right_eq : splitChild? row12112Orientation.signs box12112_18_gram474_left 0 0 2 3 (47626772998085) true = box12112_18_gram475_right := by decide +kernel

private def box12112_18_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram475_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_18_gram476_run0 : Option (Grid 12) := box12112_18_gram476_run0Rows.map Grid.ofRows
private theorem box12112_18_gram476_run0_eq : (box12112_18_gram475_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_18_gram476_run0 := by decide +kernel

private theorem box12112_18_gram476_run : box12112_18_gram475_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_18_gram476_run0 :=
  box12112_18_gram476_run0_eq

private def box12112_18_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram476_run0 0 0 3 6 (40573503311110) false).map Grid.toRows)
private def box12112_18_gram476_left : Option (Grid 12) := box12112_18_gram476_leftRows.map Grid.ofRows
private theorem box12112_18_gram476_left_eq : splitChild? row12112Orientation.signs box12112_18_gram476_run0 0 0 3 6 (40573503311110) false = box12112_18_gram476_left := by decide +kernel

private def box12112_18_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram476_run0 0 0 3 6 (40573503311110) true).map Grid.toRows)
private def box12112_18_gram476_right : Option (Grid 12) := box12112_18_gram476_rightRows.map Grid.ofRows
private theorem box12112_18_gram476_right_eq : splitChild? row12112Orientation.signs box12112_18_gram476_run0 0 0 3 6 (40573503311110) true = box12112_18_gram476_right := by decide +kernel

private def box12112_18_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram476_left.bind (run row12112Orientation.signs 6 0x756351635162763265326132))).map Grid.toRows)
private def box12112_18_gram477_run0 : Option (Grid 12) := box12112_18_gram477_run0Rows.map Grid.ofRows
private theorem box12112_18_gram477_run0_eq : (box12112_18_gram476_left.bind (run row12112Orientation.signs 6 0x756351635162763265326132)) = box12112_18_gram477_run0 := by decide +kernel

private theorem box12112_18_gram477_run : box12112_18_gram476_left.bind (run row12112Orientation.signs 6 0x756351635162763265326132) = box12112_18_gram477_run0 :=
  box12112_18_gram477_run0_eq

private def box12112_18_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram477_run0 0 0 2 8 (-184300009580317) false).map Grid.toRows)
private def box12112_18_gram477_left : Option (Grid 12) := box12112_18_gram477_leftRows.map Grid.ofRows
private theorem box12112_18_gram477_left_eq : splitChild? row12112Orientation.signs box12112_18_gram477_run0 0 0 2 8 (-184300009580317) false = box12112_18_gram477_left := by decide +kernel

private def box12112_18_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram477_run0 0 0 2 8 (-184300009580317) true).map Grid.toRows)
private def box12112_18_gram477_right : Option (Grid 12) := box12112_18_gram477_rightRows.map Grid.ofRows
private theorem box12112_18_gram477_right_eq : splitChild? row12112Orientation.signs box12112_18_gram477_run0 0 0 2 8 (-184300009580317) true = box12112_18_gram477_right := by decide +kernel

private def box12112_18_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram477_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram478_run0 : Option (Grid 12) := box12112_18_gram478_run0Rows.map Grid.ofRows
private theorem box12112_18_gram478_run0_eq : (box12112_18_gram477_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram478_run0 := by decide +kernel

private theorem box12112_18_gram478_run : box12112_18_gram477_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram478_run0 :=
  box12112_18_gram478_run0_eq

def box12112_18_gram478 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram478_checked : box12112_18_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram477_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram478_run (by decide +kernel)

private def box12112_18_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram477_right.bind (run row12112Orientation.signs 2 0xb2637285))).map Grid.toRows)
private def box12112_18_gram479_run0 : Option (Grid 12) := box12112_18_gram479_run0Rows.map Grid.ofRows
private theorem box12112_18_gram479_run0_eq : (box12112_18_gram477_right.bind (run row12112Orientation.signs 2 0xb2637285)) = box12112_18_gram479_run0 := by decide +kernel

private theorem box12112_18_gram479_run : box12112_18_gram477_right.bind (run row12112Orientation.signs 2 0xb2637285) = box12112_18_gram479_run0 :=
  box12112_18_gram479_run0_eq

private def box12112_18_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram479_run0 0 0 2 3 (35472089929999) false).map Grid.toRows)
private def box12112_18_gram479_left : Option (Grid 12) := box12112_18_gram479_leftRows.map Grid.ofRows
private theorem box12112_18_gram479_left_eq : splitChild? row12112Orientation.signs box12112_18_gram479_run0 0 0 2 3 (35472089929999) false = box12112_18_gram479_left := by decide +kernel

private def box12112_18_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram479_run0 0 0 2 3 (35472089929999) true).map Grid.toRows)
private def box12112_18_gram479_right : Option (Grid 12) := box12112_18_gram479_rightRows.map Grid.ofRows
private theorem box12112_18_gram479_right_eq : splitChild? row12112Orientation.signs box12112_18_gram479_run0 0 0 2 3 (35472089929999) true = box12112_18_gram479_right := by decide +kernel

private def box12112_18_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram479_left.bind (run row12112Orientation.signs 7 0x753242107285b165753251322130))).map Grid.toRows)
private def box12112_18_gram480_run0 : Option (Grid 12) := box12112_18_gram480_run0Rows.map Grid.ofRows
private theorem box12112_18_gram480_run0_eq : (box12112_18_gram479_left.bind (run row12112Orientation.signs 7 0x753242107285b165753251322130)) = box12112_18_gram480_run0 := by decide +kernel

private theorem box12112_18_gram480_run : box12112_18_gram479_left.bind (run row12112Orientation.signs 7 0x753242107285b165753251322130) = box12112_18_gram480_run0 :=
  box12112_18_gram480_run0_eq

private def box12112_18_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram480_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram480_left : Option (Grid 12) := box12112_18_gram480_leftRows.map Grid.ofRows
private theorem box12112_18_gram480_left_eq : splitChild? row12112Orientation.signs box12112_18_gram480_run0 0 0 3 6 (28664644672305) false = box12112_18_gram480_left := by decide +kernel

private def box12112_18_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram480_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram480_right : Option (Grid 12) := box12112_18_gram480_rightRows.map Grid.ofRows
private theorem box12112_18_gram480_right_eq : splitChild? row12112Orientation.signs box12112_18_gram480_run0 0 0 3 6 (28664644672305) true = box12112_18_gram480_right := by decide +kernel

private def box12112_18_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram480_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2635163506265326132))).map Grid.toRows)
private def box12112_18_gram481_run0 : Option (Grid 12) := box12112_18_gram481_run0Rows.map Grid.ofRows
private theorem box12112_18_gram481_run0_eq : (box12112_18_gram480_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2635163506265326132)) = box12112_18_gram481_run0 := by decide +kernel

private theorem box12112_18_gram481_run : box12112_18_gram480_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2635163506265326132) = box12112_18_gram481_run0 :=
  box12112_18_gram481_run0_eq

private def box12112_18_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram481_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram481_left : Option (Grid 12) := box12112_18_gram481_leftRows.map Grid.ofRows
private theorem box12112_18_gram481_left_eq : splitChild? row12112Orientation.signs box12112_18_gram481_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram481_left := by decide +kernel

private def box12112_18_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram481_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram481_right : Option (Grid 12) := box12112_18_gram481_rightRows.map Grid.ofRows
private theorem box12112_18_gram481_right_eq : splitChild? row12112Orientation.signs box12112_18_gram481_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram481_right := by decide +kernel

private def box12112_18_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram481_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram482_run0 : Option (Grid 12) := box12112_18_gram482_run0Rows.map Grid.ofRows
private theorem box12112_18_gram482_run0_eq : (box12112_18_gram481_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram482_run0 := by decide +kernel

private theorem box12112_18_gram482_run : box12112_18_gram481_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram482_run0 :=
  box12112_18_gram482_run0_eq

def box12112_18_gram482 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram482_checked : box12112_18_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram482_run (by decide +kernel)

private def box12112_18_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram481_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054bab43242514051431054bab563b263b372405154ba72859265b563b263b372753272855082))).map Grid.toRows)
private def box12112_18_gram483_run0 : Option (Grid 12) := box12112_18_gram483_run0Rows.map Grid.ofRows
private theorem box12112_18_gram483_run0_eq : (box12112_18_gram481_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054bab43242514051431054bab563b263b372405154ba72859265b563b263b372753272855082)) = box12112_18_gram483_run0 := by decide +kernel

private def box12112_18_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram483_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b432b132431054ba))).map Grid.toRows)
private def box12112_18_gram483_run32 : Option (Grid 12) := box12112_18_gram483_run32Rows.map Grid.ofRows
private theorem box12112_18_gram483_run32_eq : (box12112_18_gram483_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b432b132431054ba)) = box12112_18_gram483_run32 := by decide +kernel

private theorem box12112_18_gram483_run : box12112_18_gram481_right.bind (run row12112Orientation.signs 38 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054bab43242514051431054bab563b263b372405154ba72859265b563b263b372753272855082) = box12112_18_gram483_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054bab43242514051431054bab563b263b372405154ba72859265b563b263b372753272855082 box12112_18_gram483_run0_eq (box12112_18_gram483_run32_eq)

def box12112_18_gram483 : Tree 12 := .close 38 0xb1a4a154b432b132431054ba42966453b43242314031431054ba43b2b372b43242514051431054bab43242514051431054bab563b263b372405154ba72859265b563b263b372753272855082
private theorem box12112_18_gram483_checked : box12112_18_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram483_run (by decide +kernel)

def box12112_18_gram481 : Tree 12 := .split 11 0xb263b372b263b372b263b372b2635163506265326132 2 8 (-172801252243288) box12112_18_gram482 box12112_18_gram483
private theorem box12112_18_gram481_checked : box12112_18_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram481_run box12112_18_gram481_left_eq box12112_18_gram481_right_eq box12112_18_gram482_checked box12112_18_gram483_checked

private def box12112_18_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram480_right.bind (run row12112Orientation.signs 18 0x54bab563b372b263b372b263b372b263b372b263b372b263b372b2635163506265326132))).map Grid.toRows)
private def box12112_18_gram484_run0 : Option (Grid 12) := box12112_18_gram484_run0Rows.map Grid.ofRows
private theorem box12112_18_gram484_run0_eq : (box12112_18_gram480_right.bind (run row12112Orientation.signs 18 0x54bab563b372b263b372b263b372b263b372b263b372b263b372b2635163506265326132)) = box12112_18_gram484_run0 := by decide +kernel

private theorem box12112_18_gram484_run : box12112_18_gram480_right.bind (run row12112Orientation.signs 18 0x54bab563b372b263b372b263b372b263b372b263b372b263b372b2635163506265326132) = box12112_18_gram484_run0 :=
  box12112_18_gram484_run0_eq

private def box12112_18_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram484_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram484_left : Option (Grid 12) := box12112_18_gram484_leftRows.map Grid.ofRows
private theorem box12112_18_gram484_left_eq : splitChild? row12112Orientation.signs box12112_18_gram484_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram484_left := by decide +kernel

private def box12112_18_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram484_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram484_right : Option (Grid 12) := box12112_18_gram484_rightRows.map Grid.ofRows
private theorem box12112_18_gram484_right_eq : splitChild? row12112Orientation.signs box12112_18_gram484_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram484_right := by decide +kernel

private def box12112_18_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram484_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram485_run0 : Option (Grid 12) := box12112_18_gram485_run0Rows.map Grid.ofRows
private theorem box12112_18_gram485_run0_eq : (box12112_18_gram484_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram485_run0 := by decide +kernel

private theorem box12112_18_gram485_run : box12112_18_gram484_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram485_run0 :=
  box12112_18_gram485_run0_eq

def box12112_18_gram485 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram485_checked : box12112_18_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram484_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram485_run (by decide +kernel)

private def box12112_18_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram484_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b263645343b2b372b43242314031431054ba7285926543b29582b3727532b43242514051431054bab563b263b372b43242514051431054bab563b263b372405172855082))).map Grid.toRows)
private def box12112_18_gram486_run0 : Option (Grid 12) := box12112_18_gram486_run0Rows.map Grid.ofRows
private theorem box12112_18_gram486_run0_eq : (box12112_18_gram484_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b263645343b2b372b43242314031431054ba7285926543b29582b3727532b43242514051431054bab563b263b372b43242514051431054bab563b263b372405172855082)) = box12112_18_gram486_run0 := by decide +kernel

private def box12112_18_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram486_run0.bind (run row12112Orientation.signs 10 0xb1a4a154b432b1324231431054ba4296b2636453))).map Grid.toRows)
private def box12112_18_gram486_run32 : Option (Grid 12) := box12112_18_gram486_run32Rows.map Grid.ofRows
private theorem box12112_18_gram486_run32_eq : (box12112_18_gram486_run0.bind (run row12112Orientation.signs 10 0xb1a4a154b432b1324231431054ba4296b2636453)) = box12112_18_gram486_run32 := by decide +kernel

private theorem box12112_18_gram486_run : box12112_18_gram484_right.bind (run row12112Orientation.signs 42 0xb1a4a154b432b1324231431054ba4296b263645343b2b372b43242314031431054ba7285926543b29582b3727532b43242514051431054bab563b263b372b43242514051431054bab563b263b372405172855082) = box12112_18_gram486_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4a154b432b1324231431054ba4296b263645343b2b372b43242314031431054ba7285926543b29582b3727532b43242514051431054bab563b263b372b43242514051431054bab563b263b372405172855082 box12112_18_gram486_run0_eq (box12112_18_gram486_run32_eq)

def box12112_18_gram486 : Tree 12 := .close 42 0xb1a4a154b432b1324231431054ba4296b263645343b2b372b43242314031431054ba7285926543b29582b3727532b43242514051431054bab563b263b372b43242514051431054bab563b263b372405172855082
private theorem box12112_18_gram486_checked : box12112_18_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram484_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram486_run (by decide +kernel)

def box12112_18_gram484 : Tree 12 := .split 18 0x54bab563b372b263b372b263b372b263b372b263b372b263b372b2635163506265326132 2 8 (-172801252243288) box12112_18_gram485 box12112_18_gram486
private theorem box12112_18_gram484_checked : box12112_18_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram484_run box12112_18_gram484_left_eq box12112_18_gram484_right_eq box12112_18_gram485_checked box12112_18_gram486_checked

def box12112_18_gram480 : Tree 12 := .split 7 0x753242107285b165753251322130 3 6 (28664644672305) box12112_18_gram481 box12112_18_gram484
private theorem box12112_18_gram480_checked : box12112_18_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram480_run box12112_18_gram480_left_eq box12112_18_gram480_right_eq box12112_18_gram481_checked box12112_18_gram484_checked

private def box12112_18_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram479_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b172a172a941a721728591838273b263b372a1729362753251329271a251a721b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130))).map Grid.toRows)
private def box12112_18_gram487_run0 : Option (Grid 12) := box12112_18_gram487_run0Rows.map Grid.ofRows
private theorem box12112_18_gram487_run0_eq : (box12112_18_gram479_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b172a172a941a721728591838273b263b372a1729362753251329271a251a721b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130)) = box12112_18_gram487_run0 := by decide +kernel

private def box12112_18_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram487_run0.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183))).map Grid.toRows)
private def box12112_18_gram487_run32 : Option (Grid 12) := box12112_18_gram487_run32Rows.map Grid.ofRows
private theorem box12112_18_gram487_run32_eq : (box12112_18_gram487_run0.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183)) = box12112_18_gram487_run32 := by decide +kernel

private theorem box12112_18_gram487_run : box12112_18_gram479_right.bind (run row12112Orientation.signs 44 0x51baa1b7b1a5a194b563b372b172a172a941a721728591838273b263b372a1729362753251329271a251a721b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130) = box12112_18_gram487_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b7b1a5a194b563b372b172a172a941a721728591838273b263b372a1729362753251329271a251a721b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130 box12112_18_gram487_run0_eq (box12112_18_gram487_run32_eq)

def box12112_18_gram487 : Tree 12 := .close 44 0x51baa1b7b1a5a194b563b372b172a172a941a721728591838273b263b372a1729362753251329271a251a721b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130
private theorem box12112_18_gram487_checked : box12112_18_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram487_run (by decide +kernel)

def box12112_18_gram479 : Tree 12 := .split 2 0xb2637285 2 3 (35472089929999) box12112_18_gram480 box12112_18_gram487
private theorem box12112_18_gram479_checked : box12112_18_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram477_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram479_run box12112_18_gram479_left_eq box12112_18_gram479_right_eq box12112_18_gram480_checked box12112_18_gram487_checked

def box12112_18_gram477 : Tree 12 := .split 6 0x756351635162763265326132 2 8 (-184300009580317) box12112_18_gram478 box12112_18_gram479
private theorem box12112_18_gram477_checked : box12112_18_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram477_run box12112_18_gram477_left_eq box12112_18_gram477_right_eq box12112_18_gram478_checked box12112_18_gram479_checked

private def box12112_18_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram476_right.bind (run row12112Orientation.signs 7 0x7563768351635162863265326132))).map Grid.toRows)
private def box12112_18_gram488_run0 : Option (Grid 12) := box12112_18_gram488_run0Rows.map Grid.ofRows
private theorem box12112_18_gram488_run0_eq : (box12112_18_gram476_right.bind (run row12112Orientation.signs 7 0x7563768351635162863265326132)) = box12112_18_gram488_run0 := by decide +kernel

private theorem box12112_18_gram488_run : box12112_18_gram476_right.bind (run row12112Orientation.signs 7 0x7563768351635162863265326132) = box12112_18_gram488_run0 :=
  box12112_18_gram488_run0_eq

private def box12112_18_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram488_run0 0 0 2 8 (-184300009580317) false).map Grid.toRows)
private def box12112_18_gram488_left : Option (Grid 12) := box12112_18_gram488_leftRows.map Grid.ofRows
private theorem box12112_18_gram488_left_eq : splitChild? row12112Orientation.signs box12112_18_gram488_run0 0 0 2 8 (-184300009580317) false = box12112_18_gram488_left := by decide +kernel

private def box12112_18_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram488_run0 0 0 2 8 (-184300009580317) true).map Grid.toRows)
private def box12112_18_gram488_right : Option (Grid 12) := box12112_18_gram488_rightRows.map Grid.ofRows
private theorem box12112_18_gram488_right_eq : splitChild? row12112Orientation.signs box12112_18_gram488_run0 0 0 2 8 (-184300009580317) true = box12112_18_gram488_right := by decide +kernel

private def box12112_18_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram488_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram489_run0 : Option (Grid 12) := box12112_18_gram489_run0Rows.map Grid.ofRows
private theorem box12112_18_gram489_run0_eq : (box12112_18_gram488_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram489_run0 := by decide +kernel

private theorem box12112_18_gram489_run : box12112_18_gram488_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram489_run0 :=
  box12112_18_gram489_run0_eq

def box12112_18_gram489 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram489_checked : box12112_18_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram489_run (by decide +kernel)

private def box12112_18_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram488_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b3727285b173b263b37291727532b263b3727285b263753272857532a28572855082))).map Grid.toRows)
private def box12112_18_gram490_run0 : Option (Grid 12) := box12112_18_gram490_run0Rows.map Grid.ofRows
private theorem box12112_18_gram490_run0_eq : (box12112_18_gram488_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b3727285b173b263b37291727532b263b3727285b263753272857532a28572855082)) = box12112_18_gram490_run0 := by decide +kernel

private theorem box12112_18_gram490_run : box12112_18_gram488_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b3727285b173b263b37291727532b263b3727285b263753272857532a28572855082) = box12112_18_gram490_run0 :=
  box12112_18_gram490_run0_eq

private def box12112_18_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram490_run0 0 0 2 3 (35472089929999) false).map Grid.toRows)
private def box12112_18_gram490_left : Option (Grid 12) := box12112_18_gram490_leftRows.map Grid.ofRows
private theorem box12112_18_gram490_left_eq : splitChild? row12112Orientation.signs box12112_18_gram490_run0 0 0 2 3 (35472089929999) false = box12112_18_gram490_left := by decide +kernel

private def box12112_18_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram490_run0 0 0 2 3 (35472089929999) true).map Grid.toRows)
private def box12112_18_gram490_right : Option (Grid 12) := box12112_18_gram490_rightRows.map Grid.ofRows
private theorem box12112_18_gram490_right_eq : splitChild? row12112Orientation.signs box12112_18_gram490_run0 0 0 2 3 (35472089929999) true = box12112_18_gram490_right := by decide +kernel

private def box12112_18_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram490_left.bind (run row12112Orientation.signs 10 0x7285b263b372753242107283b263b37251322130))).map Grid.toRows)
private def box12112_18_gram491_run0 : Option (Grid 12) := box12112_18_gram491_run0Rows.map Grid.ofRows
private theorem box12112_18_gram491_run0_eq : (box12112_18_gram490_left.bind (run row12112Orientation.signs 10 0x7285b263b372753242107283b263b37251322130)) = box12112_18_gram491_run0 := by decide +kernel

private theorem box12112_18_gram491_run : box12112_18_gram490_left.bind (run row12112Orientation.signs 10 0x7285b263b372753242107283b263b37251322130) = box12112_18_gram491_run0 :=
  box12112_18_gram491_run0_eq

private def box12112_18_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram491_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram491_left : Option (Grid 12) := box12112_18_gram491_leftRows.map Grid.ofRows
private theorem box12112_18_gram491_left_eq : splitChild? row12112Orientation.signs box12112_18_gram491_run0 0 0 3 6 (52482361949914) false = box12112_18_gram491_left := by decide +kernel

private def box12112_18_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram491_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram491_right : Option (Grid 12) := box12112_18_gram491_rightRows.map Grid.ofRows
private theorem box12112_18_gram491_right_eq : splitChild? row12112Orientation.signs box12112_18_gram491_run0 0 0 3 6 (52482361949914) true = box12112_18_gram491_right := by decide +kernel

private def box12112_18_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram491_left.bind (run row12112Orientation.signs 7 0x54bab56351635063b37265326132))).map Grid.toRows)
private def box12112_18_gram492_run0 : Option (Grid 12) := box12112_18_gram492_run0Rows.map Grid.ofRows
private theorem box12112_18_gram492_run0_eq : (box12112_18_gram491_left.bind (run row12112Orientation.signs 7 0x54bab56351635063b37265326132)) = box12112_18_gram492_run0 := by decide +kernel

private theorem box12112_18_gram492_run : box12112_18_gram491_left.bind (run row12112Orientation.signs 7 0x54bab56351635063b37265326132) = box12112_18_gram492_run0 :=
  box12112_18_gram492_run0_eq

private def box12112_18_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram492_run0 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram492_left : Option (Grid 12) := box12112_18_gram492_leftRows.map Grid.ofRows
private theorem box12112_18_gram492_left_eq : splitChild? row12112Orientation.signs box12112_18_gram492_run0 0 0 2 8 (-172801252243288) false = box12112_18_gram492_left := by decide +kernel

private def box12112_18_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram492_run0 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram492_right : Option (Grid 12) := box12112_18_gram492_rightRows.map Grid.ofRows
private theorem box12112_18_gram492_right_eq : splitChild? row12112Orientation.signs box12112_18_gram492_run0 0 0 2 8 (-172801252243288) true = box12112_18_gram492_right := by decide +kernel

private def box12112_18_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram492_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram493_run0 : Option (Grid 12) := box12112_18_gram493_run0Rows.map Grid.ofRows
private theorem box12112_18_gram493_run0_eq : (box12112_18_gram492_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram493_run0 := by decide +kernel

private theorem box12112_18_gram493_run : box12112_18_gram492_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram493_run0 :=
  box12112_18_gram493_run0_eq

def box12112_18_gram493 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram493_checked : box12112_18_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram492_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram493_run (by decide +kernel)

private def box12112_18_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram492_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b43242514051431054bab372b43242514051431054ba72859265b5637563b26376b29582b3724051728592657563b26376b25082))).map Grid.toRows)
private def box12112_18_gram494_run0 : Option (Grid 12) := box12112_18_gram494_run0Rows.map Grid.ofRows
private theorem box12112_18_gram494_run0_eq : (box12112_18_gram492_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b43242514051431054bab372b43242514051431054ba72859265b5637563b26376b29582b3724051728592657563b26376b25082)) = box12112_18_gram494_run0 := by decide +kernel

private def box12112_18_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram494_run0.bind (run row12112Orientation.signs 13 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b432))).map Grid.toRows)
private def box12112_18_gram494_run32 : Option (Grid 12) := box12112_18_gram494_run32Rows.map Grid.ofRows
private theorem box12112_18_gram494_run32_eq : (box12112_18_gram494_run0.bind (run row12112Orientation.signs 13 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b432)) = box12112_18_gram494_run32 := by decide +kernel

private theorem box12112_18_gram494_run : box12112_18_gram492_right.bind (run row12112Orientation.signs 45 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b43242514051431054bab372b43242514051431054ba72859265b5637563b26376b29582b3724051728592657563b26376b25082) = box12112_18_gram494_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b43242514051431054bab372b43242514051431054ba72859265b5637563b26376b29582b3724051728592657563b26376b25082 box12112_18_gram494_run0_eq (box12112_18_gram494_run32_eq)

def box12112_18_gram494 : Tree 12 := .close 45 0xb1a4a154b432b1324231431054ba4296b563645343b2b372b43242314031431054bab26343b2b43242514051431054bab372b43242514051431054ba72859265b5637563b26376b29582b3724051728592657563b26376b25082
private theorem box12112_18_gram494_checked : box12112_18_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram492_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram494_run (by decide +kernel)

def box12112_18_gram492 : Tree 12 := .split 7 0x54bab56351635063b37265326132 2 8 (-172801252243288) box12112_18_gram493 box12112_18_gram494
private theorem box12112_18_gram492_checked : box12112_18_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram491_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram492_run box12112_18_gram492_left_eq box12112_18_gram492_right_eq box12112_18_gram493_checked box12112_18_gram494_checked

private def box12112_18_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram491_right.bind (run row12112Orientation.signs 32 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b5637563b26376b2b372b362a1527132a2b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263516376b2b372b36265326132))).map Grid.toRows)
private def box12112_18_gram495_run0 : Option (Grid 12) := box12112_18_gram495_run0Rows.map Grid.ofRows
private theorem box12112_18_gram495_run0_eq : (box12112_18_gram491_right.bind (run row12112Orientation.signs 32 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b5637563b26376b2b372b362a1527132a2b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263516376b2b372b36265326132)) = box12112_18_gram495_run0 := by decide +kernel

private def box12112_18_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram495_run0.bind (run row12112Orientation.signs 15 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b563))).map Grid.toRows)
private def box12112_18_gram495_run32 : Option (Grid 12) := box12112_18_gram495_run32Rows.map Grid.ofRows
private theorem box12112_18_gram495_run32_eq : (box12112_18_gram495_run0.bind (run row12112Orientation.signs 15 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b563)) = box12112_18_gram495_run32 := by decide +kernel

private theorem box12112_18_gram495_run : box12112_18_gram491_right.bind (run row12112Orientation.signs 47 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b5637563b26376b2b372b362a1527132a2b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263516376b2b372b36265326132) = box12112_18_gram495_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b5637563b26376b2b372b362a1527132a2b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263516376b2b372b36265326132 box12112_18_gram495_run0_eq (box12112_18_gram495_run32_eq)

private def box12112_18_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram495_run32 0 0 2 8 (-172801252243288) false).map Grid.toRows)
private def box12112_18_gram495_left : Option (Grid 12) := box12112_18_gram495_leftRows.map Grid.ofRows
private theorem box12112_18_gram495_left_eq : splitChild? row12112Orientation.signs box12112_18_gram495_run32 0 0 2 8 (-172801252243288) false = box12112_18_gram495_left := by decide +kernel

private def box12112_18_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram495_run32 0 0 2 8 (-172801252243288) true).map Grid.toRows)
private def box12112_18_gram495_right : Option (Grid 12) := box12112_18_gram495_rightRows.map Grid.ofRows
private theorem box12112_18_gram495_right_eq : splitChild? row12112Orientation.signs box12112_18_gram495_run32 0 0 2 8 (-172801252243288) true = box12112_18_gram495_right := by decide +kernel

private def box12112_18_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram495_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram496_run0 : Option (Grid 12) := box12112_18_gram496_run0Rows.map Grid.ofRows
private theorem box12112_18_gram496_run0_eq : (box12112_18_gram495_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram496_run0 := by decide +kernel

private theorem box12112_18_gram496_run : box12112_18_gram495_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram496_run0 :=
  box12112_18_gram496_run0_eq

def box12112_18_gram496 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram496_checked : box12112_18_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram496_run (by decide +kernel)

private def box12112_18_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram495_right.bind (run row12112Orientation.signs 13 0x325151bab132a132a3b8a2b8a8b5b873b563b263a3b2b3727285))).map Grid.toRows)
private def box12112_18_gram497_run0 : Option (Grid 12) := box12112_18_gram497_run0Rows.map Grid.ofRows
private theorem box12112_18_gram497_run0_eq : (box12112_18_gram495_right.bind (run row12112Orientation.signs 13 0x325151bab132a132a3b8a2b8a8b5b873b563b263a3b2b3727285)) = box12112_18_gram497_run0 := by decide +kernel

private theorem box12112_18_gram497_run : box12112_18_gram495_right.bind (run row12112Orientation.signs 13 0x325151bab132a132a3b8a2b8a8b5b873b563b263a3b2b3727285) = box12112_18_gram497_run0 :=
  box12112_18_gram497_run0_eq

def box12112_18_gram497 : Tree 12 := .close 13 0x325151bab132a132a3b8a2b8a8b5b873b563b263a3b2b3727285
private theorem box12112_18_gram497_checked : box12112_18_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram497_run (by decide +kernel)

def box12112_18_gram495 : Tree 12 := .split 47 0xa352a2b8a3b7a8b5b873b563b372b362a721a2b8a8b5a2857285b873b5637563b26376b2b372b362a1527132a2b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b263516376b2b372b36265326132 2 8 (-172801252243288) box12112_18_gram496 box12112_18_gram497
private theorem box12112_18_gram495_checked : box12112_18_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram495_run box12112_18_gram495_left_eq box12112_18_gram495_right_eq box12112_18_gram496_checked box12112_18_gram497_checked

def box12112_18_gram491 : Tree 12 := .split 10 0x7285b263b372753242107283b263b37251322130 3 6 (52482361949914) box12112_18_gram492 box12112_18_gram495
private theorem box12112_18_gram491_checked : box12112_18_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram490_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram491_run box12112_18_gram491_left_eq box12112_18_gram491_right_eq box12112_18_gram492_checked box12112_18_gram495_checked

private def box12112_18_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram490_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b372b172a1729362653251329271a251a72151207285a1947583728391837183b2635382b372936281528132513292712130))).map Grid.toRows)
private def box12112_18_gram498_run0 : Option (Grid 12) := box12112_18_gram498_run0Rows.map Grid.ofRows
private theorem box12112_18_gram498_run0_eq : (box12112_18_gram490_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b372b172a1729362653251329271a251a72151207285a1947583728391837183b2635382b372936281528132513292712130)) = box12112_18_gram498_run0 := by decide +kernel

private theorem box12112_18_gram498_run : box12112_18_gram490_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b372b172a1729362653251329271a251a72151207285a1947583728391837183b2635382b372936281528132513292712130) = box12112_18_gram498_run0 :=
  box12112_18_gram498_run0_eq

def box12112_18_gram498 : Tree 12 := .close 30 0x51bab1a5a1949183b563b372b172a1729362653251329271a251a72151207285a1947583728391837183b2635382b372936281528132513292712130
private theorem box12112_18_gram498_checked : box12112_18_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram490_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram498_run (by decide +kernel)

def box12112_18_gram490 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b3727285b173b263b37291727532b263b3727285b263753272857532a28572855082 2 3 (35472089929999) box12112_18_gram491 box12112_18_gram498
private theorem box12112_18_gram490_checked : box12112_18_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram488_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram490_run box12112_18_gram490_left_eq box12112_18_gram490_right_eq box12112_18_gram491_checked box12112_18_gram498_checked

def box12112_18_gram488 : Tree 12 := .split 7 0x7563768351635162863265326132 2 8 (-184300009580317) box12112_18_gram489 box12112_18_gram490
private theorem box12112_18_gram488_checked : box12112_18_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram488_run box12112_18_gram488_left_eq box12112_18_gram488_right_eq box12112_18_gram489_checked box12112_18_gram490_checked

def box12112_18_gram476 : Tree 12 := .split 2 0x72832130 3 6 (40573503311110) box12112_18_gram477 box12112_18_gram488
private theorem box12112_18_gram476_checked : box12112_18_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram476_run box12112_18_gram476_left_eq box12112_18_gram476_right_eq box12112_18_gram477_checked box12112_18_gram488_checked

private def box12112_18_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram475_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram499_run0 : Option (Grid 12) := box12112_18_gram499_run0Rows.map Grid.ofRows
private theorem box12112_18_gram499_run0_eq : (box12112_18_gram475_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram499_run0 := by decide +kernel

private theorem box12112_18_gram499_run : box12112_18_gram475_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram499_run0 :=
  box12112_18_gram499_run0_eq

def box12112_18_gram499 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram499_checked : box12112_18_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram499_run (by decide +kernel)

def box12112_18_gram475 : Tree 12 := .split 0 0x0 2 3 (47626772998085) box12112_18_gram476 box12112_18_gram499
theorem box12112_18_gram475_checked : box12112_18_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram475_run box12112_18_gram475_left_eq box12112_18_gram475_right_eq box12112_18_gram476_checked box12112_18_gram499_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
