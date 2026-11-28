module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram741_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_29_gram742_run0 : Option (Grid 12) := box12112_29_gram742_run0Rows.map Grid.ofRows
private theorem box12112_29_gram742_run0_eq : (box12112_29_gram741_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_29_gram742_run0 := by decide +kernel

private theorem box12112_29_gram742_run : box12112_29_gram741_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_29_gram742_run0 :=
  box12112_29_gram742_run0_eq

private def box12112_29_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram742_run0 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram742_left : Option (Grid 12) := box12112_29_gram742_leftRows.map Grid.ofRows
private theorem box12112_29_gram742_left_eq : splitChild? row12112Orientation.signs box12112_29_gram742_run0 0 0 2 3 (41425312911852) false = box12112_29_gram742_left := by decide +kernel

private def box12112_29_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram742_run0 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram742_right : Option (Grid 12) := box12112_29_gram742_rightRows.map Grid.ofRows
private theorem box12112_29_gram742_right_eq : splitChild? row12112Orientation.signs box12112_29_gram742_run0 0 0 2 3 (41425312911852) true = box12112_29_gram742_right := by decide +kernel

private def box12112_29_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram742_left.bind (run row12112Orientation.signs 3 0xb17351322130))).map Grid.toRows)
private def box12112_29_gram743_run0 : Option (Grid 12) := box12112_29_gram743_run0Rows.map Grid.ofRows
private theorem box12112_29_gram743_run0_eq : (box12112_29_gram742_left.bind (run row12112Orientation.signs 3 0xb17351322130)) = box12112_29_gram743_run0 := by decide +kernel

private theorem box12112_29_gram743_run : box12112_29_gram742_left.bind (run row12112Orientation.signs 3 0xb17351322130) = box12112_29_gram743_run0 :=
  box12112_29_gram743_run0_eq

private def box12112_29_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram743_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram743_left : Option (Grid 12) := box12112_29_gram743_leftRows.map Grid.ofRows
private theorem box12112_29_gram743_left_eq : splitChild? row12112Orientation.signs box12112_29_gram743_run0 0 0 3 6 (56621790610040) false = box12112_29_gram743_left := by decide +kernel

private def box12112_29_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram743_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram743_right : Option (Grid 12) := box12112_29_gram743_rightRows.map Grid.ofRows
private theorem box12112_29_gram743_right_eq : splitChild? row12112Orientation.signs box12112_29_gram743_run0 0 0 3 6 (56621790610040) true = box12112_29_gram743_right := by decide +kernel

private def box12112_29_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram743_left.bind (run row12112Orientation.signs 17 0xa632a3b6b263b372a632a3b6b263b372b263b372b263b37272857563b26376836532))).map Grid.toRows)
private def box12112_29_gram744_run0 : Option (Grid 12) := box12112_29_gram744_run0Rows.map Grid.ofRows
private theorem box12112_29_gram744_run0_eq : (box12112_29_gram743_left.bind (run row12112Orientation.signs 17 0xa632a3b6b263b372a632a3b6b263b372b263b372b263b37272857563b26376836532)) = box12112_29_gram744_run0 := by decide +kernel

private theorem box12112_29_gram744_run : box12112_29_gram743_left.bind (run row12112Orientation.signs 17 0xa632a3b6b263b372a632a3b6b263b372b263b372b263b37272857563b26376836532) = box12112_29_gram744_run0 :=
  box12112_29_gram744_run0_eq

private def box12112_29_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram744_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram744_left : Option (Grid 12) := box12112_29_gram744_leftRows.map Grid.ofRows
private theorem box12112_29_gram744_left_eq : splitChild? row12112Orientation.signs box12112_29_gram744_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram744_left := by decide +kernel

private def box12112_29_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram744_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram744_right : Option (Grid 12) := box12112_29_gram744_rightRows.map Grid.ofRows
private theorem box12112_29_gram744_right_eq : splitChild? row12112Orientation.signs box12112_29_gram744_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram744_right := by decide +kernel

private def box12112_29_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram744_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285753272835082))).map Grid.toRows)
private def box12112_29_gram745_run0 : Option (Grid 12) := box12112_29_gram745_run0Rows.map Grid.ofRows
private theorem box12112_29_gram745_run0_eq : (box12112_29_gram744_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285753272835082)) = box12112_29_gram745_run0 := by decide +kernel

private theorem box12112_29_gram745_run : box12112_29_gram744_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285753272835082) = box12112_29_gram745_run0 :=
  box12112_29_gram745_run0_eq

private def box12112_29_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram745_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram745_left : Option (Grid 12) := box12112_29_gram745_leftRows.map Grid.ofRows
private theorem box12112_29_gram745_left_eq : splitChild? row12112Orientation.signs box12112_29_gram745_run0 0 0 2 3 (35376218787846) false = box12112_29_gram745_left := by decide +kernel

private def box12112_29_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram745_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram745_right : Option (Grid 12) := box12112_29_gram745_rightRows.map Grid.ofRows
private theorem box12112_29_gram745_right_eq : splitChild? row12112Orientation.signs box12112_29_gram745_run0 0 0 2 3 (35376218787846) true = box12112_29_gram745_right := by decide +kernel

private def box12112_29_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram745_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b4324251431054bab563b263b3724051421054ba7283b563b2635163b372753265326132513250322130))).map Grid.toRows)
private def box12112_29_gram746_run0 : Option (Grid 12) := box12112_29_gram746_run0Rows.map Grid.ofRows
private theorem box12112_29_gram746_run0_eq : (box12112_29_gram745_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b4324251431054bab563b263b3724051421054ba7283b563b2635163b372753265326132513250322130)) = box12112_29_gram746_run0 := by decide +kernel

private def box12112_29_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram746_run0.bind (run row12112Orientation.signs 7 0xb1a4a154b432b1324231431054ba))).map Grid.toRows)
private def box12112_29_gram746_run32 : Option (Grid 12) := box12112_29_gram746_run32Rows.map Grid.ofRows
private theorem box12112_29_gram746_run32_eq : (box12112_29_gram746_run0.bind (run row12112Orientation.signs 7 0xb1a4a154b432b1324231431054ba)) = box12112_29_gram746_run32 := by decide +kernel

private theorem box12112_29_gram746_run : box12112_29_gram745_left.bind (run row12112Orientation.signs 39 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b4324251431054bab563b263b3724051421054ba7283b563b2635163b372753265326132513250322130) = box12112_29_gram746_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b4324251431054bab563b263b3724051421054ba7283b563b2635163b372753265326132513250322130 box12112_29_gram746_run0_eq (box12112_29_gram746_run32_eq)

def box12112_29_gram746 : Tree 12 := .close 39 0xb1a4a154b432b1324231431054ba43b2b372b43242314031431043b24251405154ba7285b4324251431054bab563b263b3724051421054ba7283b563b2635163b372753265326132513250322130
private theorem box12112_29_gram746_checked : box12112_29_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram745_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram746_run (by decide +kernel)

private def box12112_29_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram745_right.bind (run row12112Orientation.signs 32 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563b263b3727532b432b13242514051431054967285b263b372917275326532645140515120421054ba728575837283b563b2635382b37265327132613251322130))).map Grid.toRows)
private def box12112_29_gram747_run0 : Option (Grid 12) := box12112_29_gram747_run0Rows.map Grid.ofRows
private theorem box12112_29_gram747_run0_eq : (box12112_29_gram745_right.bind (run row12112Orientation.signs 32 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563b263b3727532b432b13242514051431054967285b263b372917275326532645140515120421054ba728575837283b563b2635382b37265327132613251322130)) = box12112_29_gram747_run0 := by decide +kernel

private def box12112_29_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram747_run0.bind (run row12112Orientation.signs 23 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563))).map Grid.toRows)
private def box12112_29_gram747_run32 : Option (Grid 12) := box12112_29_gram747_run32Rows.map Grid.ofRows
private theorem box12112_29_gram747_run32_eq : (box12112_29_gram747_run0.bind (run row12112Orientation.signs 23 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563)) = box12112_29_gram747_run32 := by decide +kernel

private theorem box12112_29_gram747_run : box12112_29_gram745_right.bind (run row12112Orientation.signs 55 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563b263b3727532b432b13242514051431054967285b263b372917275326532645140515120421054ba728575837283b563b2635382b37265327132613251322130) = box12112_29_gram747_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563b263b3727532b432b13242514051431054967285b263b372917275326532645140515120421054ba728575837283b563b2635382b37265327132613251322130 box12112_29_gram747_run0_eq (box12112_29_gram747_run32_eq)

def box12112_29_gram747 : Tree 12 := .close 55 0x6194917474b29172b43274316431423143214296b26343b2b372b432713242b1927164514251431054ba7285b563b263b3727532b432b13242514051431054967285b263b372917275326532645140515120421054ba728575837283b563b2635382b37265327132613251322130
private theorem box12112_29_gram747_checked : box12112_29_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram745_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram747_run (by decide +kernel)

def box12112_29_gram745 : Tree 12 := .split 8 0xb263b372b263b3727285753272835082 2 3 (35376218787846) box12112_29_gram746 box12112_29_gram747
private theorem box12112_29_gram745_checked : box12112_29_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram744_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram745_run box12112_29_gram745_left_eq box12112_29_gram745_right_eq box12112_29_gram746_checked box12112_29_gram747_checked

private def box12112_29_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram744_right.bind (run row12112Orientation.signs 14 0xa253a3b5b563b372b263b372b263b372a3b68673b263b37276327283))).map Grid.toRows)
private def box12112_29_gram748_run0 : Option (Grid 12) := box12112_29_gram748_run0Rows.map Grid.ofRows
private theorem box12112_29_gram748_run0_eq : (box12112_29_gram744_right.bind (run row12112Orientation.signs 14 0xa253a3b5b563b372b263b372b263b372a3b68673b263b37276327283)) = box12112_29_gram748_run0 := by decide +kernel

private theorem box12112_29_gram748_run : box12112_29_gram744_right.bind (run row12112Orientation.signs 14 0xa253a3b5b563b372b263b372b263b372a3b68673b263b37276327283) = box12112_29_gram748_run0 :=
  box12112_29_gram748_run0_eq

private def box12112_29_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram748_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram748_left : Option (Grid 12) := box12112_29_gram748_leftRows.map Grid.ofRows
private theorem box12112_29_gram748_left_eq : splitChild? row12112Orientation.signs box12112_29_gram748_run0 0 0 2 3 (35376218787846) false = box12112_29_gram748_left := by decide +kernel

private def box12112_29_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram748_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram748_right : Option (Grid 12) := box12112_29_gram748_rightRows.map Grid.ofRows
private theorem box12112_29_gram748_right_eq : splitChild? row12112Orientation.signs box12112_29_gram748_run0 0 0 2 3 (35376218787846) true = box12112_29_gram748_right := by decide +kernel

private def box12112_29_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram748_left.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372b3626532b132a132a186a8b5a3b5a3657283b863b563b26381635382b372a6328632b532613251322130))).map Grid.toRows)
private def box12112_29_gram749_run0 : Option (Grid 12) := box12112_29_gram749_run0Rows.map Grid.ofRows
private theorem box12112_29_gram749_run0_eq : (box12112_29_gram748_left.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372b3626532b132a132a186a8b5a3b5a3657283b863b563b26381635382b372a6328632b532613251322130)) = box12112_29_gram749_run0 := by decide +kernel

private theorem box12112_29_gram749_run : box12112_29_gram748_left.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372b3626532b132a132a186a8b5a3b5a3657283b863b563b26381635382b372a6328632b532613251322130) = box12112_29_gram749_run0 :=
  box12112_29_gram749_run0_eq

def box12112_29_gram749 : Tree 12 := .close 25 0x51bab1a5b563b372b3626532b132a132a186a8b5a3b5a3657283b863b563b26381635382b372a6328632b532613251322130
private theorem box12112_29_gram749_checked : box12112_29_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram748_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram749_run (by decide +kernel)

private def box12112_29_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram748_right.bind (run row12112Orientation.signs 15 0x5283532151bab1a5b563b372b532b132a132a3657283b263a15251322130))).map Grid.toRows)
private def box12112_29_gram750_run0 : Option (Grid 12) := box12112_29_gram750_run0Rows.map Grid.ofRows
private theorem box12112_29_gram750_run0_eq : (box12112_29_gram748_right.bind (run row12112Orientation.signs 15 0x5283532151bab1a5b563b372b532b132a132a3657283b263a15251322130)) = box12112_29_gram750_run0 := by decide +kernel

private theorem box12112_29_gram750_run : box12112_29_gram748_right.bind (run row12112Orientation.signs 15 0x5283532151bab1a5b563b372b532b132a132a3657283b263a15251322130) = box12112_29_gram750_run0 :=
  box12112_29_gram750_run0_eq

def box12112_29_gram750 : Tree 12 := .close 15 0x5283532151bab1a5b563b372b532b132a132a3657283b263a15251322130
private theorem box12112_29_gram750_checked : box12112_29_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram748_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram750_run (by decide +kernel)

def box12112_29_gram748 : Tree 12 := .split 14 0xa253a3b5b563b372b263b372b263b372a3b68673b263b37276327283 2 3 (35376218787846) box12112_29_gram749 box12112_29_gram750
private theorem box12112_29_gram748_checked : box12112_29_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram744_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram748_run box12112_29_gram748_left_eq box12112_29_gram748_right_eq box12112_29_gram749_checked box12112_29_gram750_checked

def box12112_29_gram744 : Tree 12 := .split 17 0xa632a3b6b263b372a632a3b6b263b372b263b372b263b37272857563b26376836532 2 8 (-153078703905424) box12112_29_gram745 box12112_29_gram748
private theorem box12112_29_gram744_checked : box12112_29_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram743_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram744_run box12112_29_gram744_left_eq box12112_29_gram744_right_eq box12112_29_gram745_checked box12112_29_gram748_checked

private def box12112_29_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram743_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b263b37272857563b2637683516365326132))).map Grid.toRows)
private def box12112_29_gram751_run0 : Option (Grid 12) := box12112_29_gram751_run0Rows.map Grid.ofRows
private theorem box12112_29_gram751_run0_eq : (box12112_29_gram743_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b263b37272857563b2637683516365326132)) = box12112_29_gram751_run0 := by decide +kernel

private theorem box12112_29_gram751_run : box12112_29_gram743_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b263b37272857563b2637683516365326132) = box12112_29_gram751_run0 :=
  box12112_29_gram751_run0_eq

private def box12112_29_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram751_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram751_left : Option (Grid 12) := box12112_29_gram751_leftRows.map Grid.ofRows
private theorem box12112_29_gram751_left_eq : splitChild? row12112Orientation.signs box12112_29_gram751_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram751_left := by decide +kernel

private def box12112_29_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram751_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram751_right : Option (Grid 12) := box12112_29_gram751_rightRows.map Grid.ofRows
private theorem box12112_29_gram751_right_eq : splitChild? row12112Orientation.signs box12112_29_gram751_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram751_right := by decide +kernel

private def box12112_29_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram751_left.bind (run row12112Orientation.signs 4 0xb263b37272855082))).map Grid.toRows)
private def box12112_29_gram752_run0 : Option (Grid 12) := box12112_29_gram752_run0Rows.map Grid.ofRows
private theorem box12112_29_gram752_run0_eq : (box12112_29_gram751_left.bind (run row12112Orientation.signs 4 0xb263b37272855082)) = box12112_29_gram752_run0 := by decide +kernel

private theorem box12112_29_gram752_run : box12112_29_gram751_left.bind (run row12112Orientation.signs 4 0xb263b37272855082) = box12112_29_gram752_run0 :=
  box12112_29_gram752_run0_eq

private def box12112_29_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram752_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram752_left : Option (Grid 12) := box12112_29_gram752_leftRows.map Grid.ofRows
private theorem box12112_29_gram752_left_eq : splitChild? row12112Orientation.signs box12112_29_gram752_run0 0 0 2 3 (35376218787846) false = box12112_29_gram752_left := by decide +kernel

private def box12112_29_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram752_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram752_right : Option (Grid 12) := box12112_29_gram752_rightRows.map Grid.ofRows
private theorem box12112_29_gram752_right_eq : splitChild? row12112Orientation.signs box12112_29_gram752_run0 0 0 2 3 (35376218787846) true = box12112_29_gram752_right := by decide +kernel

private def box12112_29_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram752_left.bind (run row12112Orientation.signs 14 0x51baa152b532b132a2b8a8b5b873b563b263b372b362653251322130))).map Grid.toRows)
private def box12112_29_gram753_run0 : Option (Grid 12) := box12112_29_gram753_run0Rows.map Grid.ofRows
private theorem box12112_29_gram753_run0_eq : (box12112_29_gram752_left.bind (run row12112Orientation.signs 14 0x51baa152b532b132a2b8a8b5b873b563b263b372b362653251322130)) = box12112_29_gram753_run0 := by decide +kernel

private theorem box12112_29_gram753_run : box12112_29_gram752_left.bind (run row12112Orientation.signs 14 0x51baa152b532b132a2b8a8b5b873b563b263b372b362653251322130) = box12112_29_gram753_run0 :=
  box12112_29_gram753_run0_eq

def box12112_29_gram753 : Tree 12 := .close 14 0x51baa152b532b132a2b8a8b5b873b563b263b372b362653251322130
private theorem box12112_29_gram753_checked : box12112_29_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram752_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram753_run (by decide +kernel)

private def box12112_29_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram752_right.bind (run row12112Orientation.signs 19 0x51bab1a5b563532151baa1526532b1325120a2b8a8b5b873b563b2635382b362653251322130))).map Grid.toRows)
private def box12112_29_gram754_run0 : Option (Grid 12) := box12112_29_gram754_run0Rows.map Grid.ofRows
private theorem box12112_29_gram754_run0_eq : (box12112_29_gram752_right.bind (run row12112Orientation.signs 19 0x51bab1a5b563532151baa1526532b1325120a2b8a8b5b873b563b2635382b362653251322130)) = box12112_29_gram754_run0 := by decide +kernel

private theorem box12112_29_gram754_run : box12112_29_gram752_right.bind (run row12112Orientation.signs 19 0x51bab1a5b563532151baa1526532b1325120a2b8a8b5b873b563b2635382b362653251322130) = box12112_29_gram754_run0 :=
  box12112_29_gram754_run0_eq

def box12112_29_gram754 : Tree 12 := .close 19 0x51bab1a5b563532151baa1526532b1325120a2b8a8b5b873b563b2635382b362653251322130
private theorem box12112_29_gram754_checked : box12112_29_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram752_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram754_run (by decide +kernel)

def box12112_29_gram752 : Tree 12 := .split 4 0xb263b37272855082 2 3 (35376218787846) box12112_29_gram753 box12112_29_gram754
private theorem box12112_29_gram752_checked : box12112_29_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram751_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram752_run box12112_29_gram752_left_eq box12112_29_gram752_right_eq box12112_29_gram753_checked box12112_29_gram754_checked

private def box12112_29_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram751_right.bind (run row12112Orientation.signs 32 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372b532b432b132a132a6b8a3b8a2b842979286a8b542a586b3b8738673b563b263b372b362a152b832a6327632b532a2b8a3b6a8b572b3b873b563b263b3727283))).map Grid.toRows)
private def box12112_29_gram755_run0 : Option (Grid 12) := box12112_29_gram755_run0Rows.map Grid.ofRows
private theorem box12112_29_gram755_run0_eq : (box12112_29_gram751_right.bind (run row12112Orientation.signs 32 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372b532b432b132a132a6b8a3b8a2b842979286a8b542a586b3b8738673b563b263b372b362a152b832a6327632b532a2b8a3b6a8b572b3b873b563b263b3727283)) = box12112_29_gram755_run0 := by decide +kernel

private def box12112_29_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram755_run0.bind (run row12112Orientation.signs 23 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372))).map Grid.toRows)
private def box12112_29_gram755_run32 : Option (Grid 12) := box12112_29_gram755_run32Rows.map Grid.ofRows
private theorem box12112_29_gram755_run32_eq : (box12112_29_gram755_run0.bind (run row12112Orientation.signs 23 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372)) = box12112_29_gram755_run32 := by decide +kernel

private theorem box12112_29_gram755_run : box12112_29_gram751_right.bind (run row12112Orientation.signs 55 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372b532b432b132a132a6b8a3b8a2b842979286a8b542a586b3b8738673b563b263b372b362a152b832a6327632b532a2b8a3b6a8b572b3b873b563b263b3727283) = box12112_29_gram755_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372b532b432b132a132a6b8a3b8a2b842979286a8b542a586b3b8738673b563b263b372b362a152b832a6327632b532a2b8a3b6a8b572b3b873b563b263b3727283 box12112_29_gram755_run0_eq (box12112_29_gram755_run32_eq)

def box12112_29_gram755 : Tree 12 := .close 55 0xb1a4a154b183b8738153b372b362a1528152b832b4324251532154ba51baa2b842a5a865a165b563b2638163b372b532b432b132a132a6b8a3b8a2b842979286a8b542a586b3b8738673b563b263b372b362a152b832a6327632b532a2b8a3b6a8b572b3b873b563b263b3727283
private theorem box12112_29_gram755_checked : box12112_29_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram751_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram755_run (by decide +kernel)

def box12112_29_gram751 : Tree 12 := .split 17 0xb263b372b362b263b372b362b263b372b263b37272857563b2637683516365326132 2 8 (-153078703905424) box12112_29_gram752 box12112_29_gram755
private theorem box12112_29_gram751_checked : box12112_29_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram743_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram751_run box12112_29_gram751_left_eq box12112_29_gram751_right_eq box12112_29_gram752_checked box12112_29_gram755_checked

def box12112_29_gram743 : Tree 12 := .split 3 0xb17351322130 3 6 (56621790610040) box12112_29_gram744 box12112_29_gram751
private theorem box12112_29_gram743_checked : box12112_29_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram742_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram743_run box12112_29_gram743_left_eq box12112_29_gram743_right_eq box12112_29_gram744_checked box12112_29_gram751_checked

private def box12112_29_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram742_right.bind (run row12112Orientation.signs 9 0x728575327285752172857283b16251322130))).map Grid.toRows)
private def box12112_29_gram756_run0 : Option (Grid 12) := box12112_29_gram756_run0Rows.map Grid.ofRows
private theorem box12112_29_gram756_run0_eq : (box12112_29_gram742_right.bind (run row12112Orientation.signs 9 0x728575327285752172857283b16251322130)) = box12112_29_gram756_run0 := by decide +kernel

private theorem box12112_29_gram756_run : box12112_29_gram742_right.bind (run row12112Orientation.signs 9 0x728575327285752172857283b16251322130) = box12112_29_gram756_run0 :=
  box12112_29_gram756_run0_eq

private def box12112_29_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram756_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram756_left : Option (Grid 12) := box12112_29_gram756_leftRows.map Grid.ofRows
private theorem box12112_29_gram756_left_eq : splitChild? row12112Orientation.signs box12112_29_gram756_run0 0 0 3 6 (56621790610040) false = box12112_29_gram756_left := by decide +kernel

private def box12112_29_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram756_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram756_right : Option (Grid 12) := box12112_29_gram756_rightRows.map Grid.ofRows
private theorem box12112_29_gram756_right_eq : splitChild? row12112Orientation.signs box12112_29_gram756_run0 0 0 3 6 (56621790610040) true = box12112_29_gram756_right := by decide +kernel

private def box12112_29_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram756_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b372b263b372b263b3728673b2635063b372763265326032))).map Grid.toRows)
private def box12112_29_gram757_run0 : Option (Grid 12) := box12112_29_gram757_run0Rows.map Grid.ofRows
private theorem box12112_29_gram757_run0_eq : (box12112_29_gram756_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b372b263b372b263b3728673b2635063b372763265326032)) = box12112_29_gram757_run0 := by decide +kernel

private theorem box12112_29_gram757_run : box12112_29_gram756_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b372b263b372b263b3728673b2635063b372763265326032) = box12112_29_gram757_run0 :=
  box12112_29_gram757_run0_eq

private def box12112_29_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram757_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram757_left : Option (Grid 12) := box12112_29_gram757_leftRows.map Grid.ofRows
private theorem box12112_29_gram757_left_eq : splitChild? row12112Orientation.signs box12112_29_gram757_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram757_left := by decide +kernel

private def box12112_29_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram757_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram757_right : Option (Grid 12) := box12112_29_gram757_rightRows.map Grid.ofRows
private theorem box12112_29_gram757_right_eq : splitChild? row12112Orientation.signs box12112_29_gram757_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram757_right := by decide +kernel

private def box12112_29_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram757_left.bind (run row12112Orientation.signs 20 0x51bab1a5a1949183b563b372936292715120928672857583728371835382508281528632b1328132))).map Grid.toRows)
private def box12112_29_gram758_run0 : Option (Grid 12) := box12112_29_gram758_run0Rows.map Grid.ofRows
private theorem box12112_29_gram758_run0_eq : (box12112_29_gram757_left.bind (run row12112Orientation.signs 20 0x51bab1a5a1949183b563b372936292715120928672857583728371835382508281528632b1328132)) = box12112_29_gram758_run0 := by decide +kernel

private theorem box12112_29_gram758_run : box12112_29_gram757_left.bind (run row12112Orientation.signs 20 0x51bab1a5a1949183b563b372936292715120928672857583728371835382508281528632b1328132) = box12112_29_gram758_run0 :=
  box12112_29_gram758_run0_eq

def box12112_29_gram758 : Tree 12 := .close 20 0x51bab1a5a1949183b563b372936292715120928672857583728371835382508281528632b1328132
private theorem box12112_29_gram758_checked : box12112_29_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram757_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram758_run (by decide +kernel)

private def box12112_29_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram757_right.bind (run row12112Orientation.signs 9 0xb263b372b263b063b3729172713272855082))).map Grid.toRows)
private def box12112_29_gram759_run0 : Option (Grid 12) := box12112_29_gram759_run0Rows.map Grid.ofRows
private theorem box12112_29_gram759_run0_eq : (box12112_29_gram757_right.bind (run row12112Orientation.signs 9 0xb263b372b263b063b3729172713272855082)) = box12112_29_gram759_run0 := by decide +kernel

private theorem box12112_29_gram759_run : box12112_29_gram757_right.bind (run row12112Orientation.signs 9 0xb263b372b263b063b3729172713272855082) = box12112_29_gram759_run0 :=
  box12112_29_gram759_run0_eq

private def box12112_29_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram759_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram759_left : Option (Grid 12) := box12112_29_gram759_leftRows.map Grid.ofRows
private theorem box12112_29_gram759_left_eq : splitChild? row12112Orientation.signs box12112_29_gram759_run0 0 0 2 3 (47474407035858) false = box12112_29_gram759_left := by decide +kernel

private def box12112_29_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram759_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram759_right : Option (Grid 12) := box12112_29_gram759_rightRows.map Grid.ofRows
private theorem box12112_29_gram759_right_eq : splitChild? row12112Orientation.signs box12112_29_gram759_run0 0 0 2 3 (47474407035858) true = box12112_29_gram759_right := by decide +kernel

private def box12112_29_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram759_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251ba9362a152b132a2b1a150a0b8a8b5b1a5b563b3728062b832b132b032a150a0b8a8b5a1948673b563b263b3729162a0528052b83276326532613251326032503292712130))).map Grid.toRows)
private def box12112_29_gram760_run0 : Option (Grid 12) := box12112_29_gram760_run0Rows.map Grid.ofRows
private theorem box12112_29_gram760_run0_eq : (box12112_29_gram759_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251ba9362a152b132a2b1a150a0b8a8b5b1a5b563b3728062b832b132b032a150a0b8a8b5a1948673b563b263b3729162a0528052b83276326532613251326032503292712130)) = box12112_29_gram760_run0 := by decide +kernel

private def box12112_29_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram760_run0.bind (run row12112Orientation.signs 7 0xb1a5a1949183815251ba9362a152))).map Grid.toRows)
private def box12112_29_gram760_run32 : Option (Grid 12) := box12112_29_gram760_run32Rows.map Grid.ofRows
private theorem box12112_29_gram760_run32_eq : (box12112_29_gram760_run0.bind (run row12112Orientation.signs 7 0xb1a5a1949183815251ba9362a152)) = box12112_29_gram760_run32 := by decide +kernel

private theorem box12112_29_gram760_run : box12112_29_gram759_left.bind (run row12112Orientation.signs 39 0xb1a5a1949183815251ba9362a152b132a2b1a150a0b8a8b5b1a5b563b3728062b832b132b032a150a0b8a8b5a1948673b563b263b3729162a0528052b83276326532613251326032503292712130) = box12112_29_gram760_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a5a1949183815251ba9362a152b132a2b1a150a0b8a8b5b1a5b563b3728062b832b132b032a150a0b8a8b5a1948673b563b263b3729162a0528052b83276326532613251326032503292712130 box12112_29_gram760_run0_eq (box12112_29_gram760_run32_eq)

def box12112_29_gram760 : Tree 12 := .close 39 0xb1a5a1949183815251ba9362a152b132a2b1a150a0b8a8b5b1a5b563b3728062b832b132b032a150a0b8a8b5a1948673b563b263b3729162a0528052b83276326532613251326032503292712130
private theorem box12112_29_gram760_checked : box12112_29_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram760_run (by decide +kernel)

private def box12112_29_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram759_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram761_run0 : Option (Grid 12) := box12112_29_gram761_run0Rows.map Grid.ofRows
private theorem box12112_29_gram761_run0_eq : (box12112_29_gram759_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563538293626532b1328132513292712130)) = box12112_29_gram761_run0 := by decide +kernel

private theorem box12112_29_gram761_run : box12112_29_gram759_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563538293626532b1328132513292712130) = box12112_29_gram761_run0 :=
  box12112_29_gram761_run0_eq

def box12112_29_gram761 : Tree 12 := .close 13 0x51bab1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_29_gram761_checked : box12112_29_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram761_run (by decide +kernel)

def box12112_29_gram759 : Tree 12 := .split 9 0xb263b372b263b063b3729172713272855082 2 3 (47474407035858) box12112_29_gram760 box12112_29_gram761
private theorem box12112_29_gram759_checked : box12112_29_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram757_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram759_run box12112_29_gram759_left_eq box12112_29_gram759_right_eq box12112_29_gram760_checked box12112_29_gram761_checked

def box12112_29_gram757 : Tree 12 := .split 18 0xb372b263b372b263b372b263b372b263b372b263b3728673b2635063b372763265326032 2 8 (-153078703905424) box12112_29_gram758 box12112_29_gram759
private theorem box12112_29_gram757_checked : box12112_29_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram756_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram757_run box12112_29_gram757_left_eq box12112_29_gram757_right_eq box12112_29_gram758_checked box12112_29_gram759_checked

private def box12112_29_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram756_right.bind (run row12112Orientation.signs 14 0xa8b5b563b263b372b832b263b372b263b372a0525062653261326032))).map Grid.toRows)
private def box12112_29_gram762_run0 : Option (Grid 12) := box12112_29_gram762_run0Rows.map Grid.ofRows
private theorem box12112_29_gram762_run0_eq : (box12112_29_gram756_right.bind (run row12112Orientation.signs 14 0xa8b5b563b263b372b832b263b372b263b372a0525062653261326032)) = box12112_29_gram762_run0 := by decide +kernel

private theorem box12112_29_gram762_run : box12112_29_gram756_right.bind (run row12112Orientation.signs 14 0xa8b5b563b263b372b832b263b372b263b372a0525062653261326032) = box12112_29_gram762_run0 :=
  box12112_29_gram762_run0_eq

private def box12112_29_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram762_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram762_left : Option (Grid 12) := box12112_29_gram762_leftRows.map Grid.ofRows
private theorem box12112_29_gram762_left_eq : splitChild? row12112Orientation.signs box12112_29_gram762_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram762_left := by decide +kernel

private def box12112_29_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram762_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram762_right : Option (Grid 12) := box12112_29_gram762_rightRows.map Grid.ofRows
private theorem box12112_29_gram762_right_eq : splitChild? row12112Orientation.signs box12112_29_gram762_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram762_right := by decide +kernel

private def box12112_29_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram762_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b03254baa3b8a3b7a8b5b263b872b3729271a7217285a1948673b563b263b0637582b372917276326532713250325120a28572857583728350635382b08250828632))).map Grid.toRows)
private def box12112_29_gram763_run0 : Option (Grid 12) := box12112_29_gram763_run0Rows.map Grid.ofRows
private theorem box12112_29_gram763_run0_eq : (box12112_29_gram762_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b03254baa3b8a3b7a8b5b263b872b3729271a7217285a1948673b563b263b0637582b372917276326532713250325120a28572857583728350635382b08250828632)) = box12112_29_gram763_run0 := by decide +kernel

private def box12112_29_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram763_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b032))).map Grid.toRows)
private def box12112_29_gram763_run32 : Option (Grid 12) := box12112_29_gram763_run32Rows.map Grid.ofRows
private theorem box12112_29_gram763_run32_eq : (box12112_29_gram763_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b032)) = box12112_29_gram763_run32 := by decide +kernel

private def box12112_29_gram763_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram763_run32.bind (run row12112Orientation.signs 24 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132))).map Grid.toRows)
private def box12112_29_gram763_run64 : Option (Grid 12) := box12112_29_gram763_run64Rows.map Grid.ofRows
private theorem box12112_29_gram763_run64_eq : (box12112_29_gram763_run32.bind (run row12112Orientation.signs 24 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132)) = box12112_29_gram763_run64 := by decide +kernel

private theorem box12112_29_gram763_run : box12112_29_gram762_left.bind (run row12112Orientation.signs 88 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b03254baa3b8a3b7a8b5b263b872b3729271a7217285a1948673b563b263b0637582b372917276326532713250325120a28572857583728350635382b08250828632) = box12112_29_gram763_run64 :=
  run_from_eq row12112Orientation.signs 32 56 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b03254baa3b8a3b7a8b5b263b872b3729271a7217285a1948673b563b263b0637582b372917276326532713250325120a28572857583728350635382b08250828632 box12112_29_gram763_run0_eq (run_from_eq row12112Orientation.signs 32 24 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b032 box12112_29_gram763_run32_eq (box12112_29_gram763_run64_eq))

def box12112_29_gram763 : Tree 12 := .close 88 0xb1a4a1949183815393628152b432439192714251a941532151bab1a5a165916591a4a6b3b5a3b563a6536532b132a132a321532151baa3b8a2b8a865a165a6b3a253b372a132a321a150a0b89586a8b5a3b5a1948673b563b263b872b372b172917293628062a6327632b1327132b03254baa3b8a3b7a8b5b263b872b3729271a7217285a1948673b563b263b0637582b372917276326532713250325120a28572857583728350635382b08250828632
private theorem box12112_29_gram763_checked : box12112_29_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram763_run (by decide +kernel)

private def box12112_29_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram762_right.bind (run row12112Orientation.signs 11 0xb372b263b3728673b263b063b3729172763272855082))).map Grid.toRows)
private def box12112_29_gram764_run0 : Option (Grid 12) := box12112_29_gram764_run0Rows.map Grid.ofRows
private theorem box12112_29_gram764_run0_eq : (box12112_29_gram762_right.bind (run row12112Orientation.signs 11 0xb372b263b3728673b263b063b3729172763272855082)) = box12112_29_gram764_run0 := by decide +kernel

private theorem box12112_29_gram764_run : box12112_29_gram762_right.bind (run row12112Orientation.signs 11 0xb372b263b3728673b263b063b3729172763272855082) = box12112_29_gram764_run0 :=
  box12112_29_gram764_run0_eq

private def box12112_29_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram764_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram764_left : Option (Grid 12) := box12112_29_gram764_leftRows.map Grid.ofRows
private theorem box12112_29_gram764_left_eq : splitChild? row12112Orientation.signs box12112_29_gram764_run0 0 0 2 3 (47474407035858) false = box12112_29_gram764_left := by decide +kernel

private def box12112_29_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram764_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram764_right : Option (Grid 12) := box12112_29_gram764_rightRows.map Grid.ofRows
private theorem box12112_29_gram764_right_eq : splitChild? row12112Orientation.signs box12112_29_gram764_run0 0 0 2 3 (47474407035858) true = box12112_29_gram764_right := by decide +kernel

private def box12112_29_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram764_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1a150a0b8a0b6a8b5b1a5a194b873b563b2635063b372b3629162b06280626532b13261325132b032603292712130))).map Grid.toRows)
private def box12112_29_gram765_run0 : Option (Grid 12) := box12112_29_gram765_run0Rows.map Grid.ofRows
private theorem box12112_29_gram765_run0_eq : (box12112_29_gram764_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1a150a0b8a0b6a8b5b1a5a194b873b563b2635063b372b3629162b06280626532b13261325132b032603292712130)) = box12112_29_gram765_run0 := by decide +kernel

private def box12112_29_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram765_run0.bind (run row12112Orientation.signs 3 0xb1a2a152a2b1))).map Grid.toRows)
private def box12112_29_gram765_run32 : Option (Grid 12) := box12112_29_gram765_run32Rows.map Grid.ofRows
private theorem box12112_29_gram765_run32_eq : (box12112_29_gram765_run0.bind (run row12112Orientation.signs 3 0xb1a2a152a2b1)) = box12112_29_gram765_run32 := by decide +kernel

private theorem box12112_29_gram765_run : box12112_29_gram764_left.bind (run row12112Orientation.signs 35 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1a150a0b8a0b6a8b5b1a5a194b873b563b2635063b372b3629162b06280626532b13261325132b032603292712130) = box12112_29_gram765_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1a150a0b8a0b6a8b5b1a5a194b873b563b2635063b372b3629162b06280626532b13261325132b032603292712130 box12112_29_gram765_run0_eq (box12112_29_gram765_run32_eq)

def box12112_29_gram765 : Tree 12 := .close 35 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1a150a0b8a0b6a8b5b1a5a194b873b563b2635063b372b3629162b06280626532b13261325132b032603292712130
private theorem box12112_29_gram765_checked : box12112_29_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram765_run (by decide +kernel)

private def box12112_29_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram764_right.bind (run row12112Orientation.signs 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130))).map Grid.toRows)
private def box12112_29_gram766_run0 : Option (Grid 12) := box12112_29_gram766_run0Rows.map Grid.ofRows
private theorem box12112_29_gram766_run0_eq : (box12112_29_gram764_right.bind (run row12112Orientation.signs 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130)) = box12112_29_gram766_run0 := by decide +kernel

private theorem box12112_29_gram766_run : box12112_29_gram764_right.bind (run row12112Orientation.signs 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130) = box12112_29_gram766_run0 :=
  box12112_29_gram766_run0_eq

def box12112_29_gram766 : Tree 12 := .close 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130
private theorem box12112_29_gram766_checked : box12112_29_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram766_run (by decide +kernel)

def box12112_29_gram764 : Tree 12 := .split 11 0xb372b263b3728673b263b063b3729172763272855082 2 3 (47474407035858) box12112_29_gram765 box12112_29_gram766
private theorem box12112_29_gram764_checked : box12112_29_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram762_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram764_run box12112_29_gram764_left_eq box12112_29_gram764_right_eq box12112_29_gram765_checked box12112_29_gram766_checked

def box12112_29_gram762 : Tree 12 := .split 14 0xa8b5b563b263b372b832b263b372b263b372a0525062653261326032 2 8 (-153078703905424) box12112_29_gram763 box12112_29_gram764
private theorem box12112_29_gram762_checked : box12112_29_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram756_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram762_run box12112_29_gram762_left_eq box12112_29_gram762_right_eq box12112_29_gram763_checked box12112_29_gram764_checked

def box12112_29_gram756 : Tree 12 := .split 9 0x728575327285752172857283b16251322130 3 6 (56621790610040) box12112_29_gram757 box12112_29_gram762
private theorem box12112_29_gram756_checked : box12112_29_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram742_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram756_run box12112_29_gram756_left_eq box12112_29_gram756_right_eq box12112_29_gram757_checked box12112_29_gram762_checked

def box12112_29_gram742 : Tree 12 := .split 1 0xa285 2 3 (41425312911852) box12112_29_gram743 box12112_29_gram756
theorem box12112_29_gram742_checked : box12112_29_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram741_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram742_run box12112_29_gram742_left_eq box12112_29_gram742_right_eq box12112_29_gram743_checked box12112_29_gram756_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
