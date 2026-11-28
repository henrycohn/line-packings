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
private def box12112_21_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram577_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132))).map Grid.toRows)
private def box12112_21_gram605_run0 : Option (Grid 12) := box12112_21_gram605_run0Rows.map Grid.ofRows
private theorem box12112_21_gram605_run0_eq : (box12112_21_gram577_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132)) = box12112_21_gram605_run0 := by decide +kernel

private theorem box12112_21_gram605_run : box12112_21_gram577_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132) = box12112_21_gram605_run0 :=
  box12112_21_gram605_run0_eq

private def box12112_21_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram605_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram605_left : Option (Grid 12) := box12112_21_gram605_leftRows.map Grid.ofRows
private theorem box12112_21_gram605_left_eq : splitChild? row12112Orientation.signs box12112_21_gram605_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram605_left := by decide +kernel

private def box12112_21_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram605_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram605_right : Option (Grid 12) := box12112_21_gram605_rightRows.map Grid.ofRows
private theorem box12112_21_gram605_right_eq : splitChild? row12112Orientation.signs box12112_21_gram605_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram605_right := by decide +kernel

private def box12112_21_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram605_left.bind (run row12112Orientation.signs 7 0xb173b263b372b263a28572857283))).map Grid.toRows)
private def box12112_21_gram606_run0 : Option (Grid 12) := box12112_21_gram606_run0Rows.map Grid.ofRows
private theorem box12112_21_gram606_run0_eq : (box12112_21_gram605_left.bind (run row12112Orientation.signs 7 0xb173b263b372b263a28572857283)) = box12112_21_gram606_run0 := by decide +kernel

private theorem box12112_21_gram606_run : box12112_21_gram605_left.bind (run row12112Orientation.signs 7 0xb173b263b372b263a28572857283) = box12112_21_gram606_run0 :=
  box12112_21_gram606_run0_eq

private def box12112_21_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram606_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram606_left : Option (Grid 12) := box12112_21_gram606_leftRows.map Grid.ofRows
private theorem box12112_21_gram606_left_eq : splitChild? row12112Orientation.signs box12112_21_gram606_run0 0 0 2 3 (38160245881322) false = box12112_21_gram606_left := by decide +kernel

private def box12112_21_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram606_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram606_right : Option (Grid 12) := box12112_21_gram606_rightRows.map Grid.ofRows
private theorem box12112_21_gram606_right_eq : splitChild? row12112Orientation.signs box12112_21_gram606_run0 0 0 2 3 (38160245881322) true = box12112_21_gram606_right := by decide +kernel

private def box12112_21_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram606_left.bind (run row12112Orientation.signs 17 0x7285b263b37275327285b263b37275327285b263b372753272857283753251322130))).map Grid.toRows)
private def box12112_21_gram607_run0 : Option (Grid 12) := box12112_21_gram607_run0Rows.map Grid.ofRows
private theorem box12112_21_gram607_run0_eq : (box12112_21_gram606_left.bind (run row12112Orientation.signs 17 0x7285b263b37275327285b263b37275327285b263b372753272857283753251322130)) = box12112_21_gram607_run0 := by decide +kernel

private theorem box12112_21_gram607_run : box12112_21_gram606_left.bind (run row12112Orientation.signs 17 0x7285b263b37275327285b263b37275327285b263b372753272857283753251322130) = box12112_21_gram607_run0 :=
  box12112_21_gram607_run0_eq

private def box12112_21_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram607_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram607_left : Option (Grid 12) := box12112_21_gram607_leftRows.map Grid.ofRows
private theorem box12112_21_gram607_left_eq : splitChild? row12112Orientation.signs box12112_21_gram607_run0 0 0 3 6 (53600824158824) false = box12112_21_gram607_left := by decide +kernel

private def box12112_21_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram607_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram607_right : Option (Grid 12) := box12112_21_gram607_rightRows.map Grid.ofRows
private theorem box12112_21_gram607_right_eq : splitChild? row12112Orientation.signs box12112_21_gram607_run0 0 0 3 6 (53600824158824) true = box12112_21_gram607_right := by decide +kernel

private def box12112_21_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram607_left.bind (run row12112Orientation.signs 3 0xb26365326132))).map Grid.toRows)
private def box12112_21_gram608_run0 : Option (Grid 12) := box12112_21_gram608_run0Rows.map Grid.ofRows
private theorem box12112_21_gram608_run0_eq : (box12112_21_gram607_left.bind (run row12112Orientation.signs 3 0xb26365326132)) = box12112_21_gram608_run0 := by decide +kernel

private theorem box12112_21_gram608_run : box12112_21_gram607_left.bind (run row12112Orientation.signs 3 0xb26365326132) = box12112_21_gram608_run0 :=
  box12112_21_gram608_run0_eq

private def box12112_21_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram608_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram608_left : Option (Grid 12) := box12112_21_gram608_leftRows.map Grid.ofRows
private theorem box12112_21_gram608_left_eq : splitChild? row12112Orientation.signs box12112_21_gram608_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram608_left := by decide +kernel

private def box12112_21_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram608_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram608_right : Option (Grid 12) := box12112_21_gram608_rightRows.map Grid.ofRows
private theorem box12112_21_gram608_right_eq : splitChild? row12112Orientation.signs box12112_21_gram608_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram608_right := by decide +kernel

private def box12112_21_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram608_left.bind (run row12112Orientation.signs 18 0xa253b372a3b57285b563b263b3727532a3b6b263a6b2b3727285b263b3727532a2857283))).map Grid.toRows)
private def box12112_21_gram609_run0 : Option (Grid 12) := box12112_21_gram609_run0Rows.map Grid.ofRows
private theorem box12112_21_gram609_run0_eq : (box12112_21_gram608_left.bind (run row12112Orientation.signs 18 0xa253b372a3b57285b563b263b3727532a3b6b263a6b2b3727285b263b3727532a2857283)) = box12112_21_gram609_run0 := by decide +kernel

private theorem box12112_21_gram609_run : box12112_21_gram608_left.bind (run row12112Orientation.signs 18 0xa253b372a3b57285b563b263b3727532a3b6b263a6b2b3727285b263b3727532a2857283) = box12112_21_gram609_run0 :=
  box12112_21_gram609_run0_eq

private def box12112_21_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram609_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram609_left : Option (Grid 12) := box12112_21_gram609_leftRows.map Grid.ofRows
private theorem box12112_21_gram609_left_eq : splitChild? row12112Orientation.signs box12112_21_gram609_run0 0 0 2 3 (31555424036841) false = box12112_21_gram609_left := by decide +kernel

private def box12112_21_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram609_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram609_right : Option (Grid 12) := box12112_21_gram609_rightRows.map Grid.ofRows
private theorem box12112_21_gram609_right_eq : splitChild? row12112Orientation.signs box12112_21_gram609_run0 0 0 2 3 (31555424036841) true = box12112_21_gram609_right := by decide +kernel

private def box12112_21_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram609_left.bind (run row12112Orientation.signs 26 0x5031502151bab1a4b563b372a152b432b1324251421054baa2b8a8b57283b873b563b2635163b372b362b8326532613251322130))).map Grid.toRows)
private def box12112_21_gram610_run0 : Option (Grid 12) := box12112_21_gram610_run0Rows.map Grid.ofRows
private theorem box12112_21_gram610_run0_eq : (box12112_21_gram609_left.bind (run row12112Orientation.signs 26 0x5031502151bab1a4b563b372a152b432b1324251421054baa2b8a8b57283b873b563b2635163b372b362b8326532613251322130)) = box12112_21_gram610_run0 := by decide +kernel

private theorem box12112_21_gram610_run : box12112_21_gram609_left.bind (run row12112Orientation.signs 26 0x5031502151bab1a4b563b372a152b432b1324251421054baa2b8a8b57283b873b563b2635163b372b362b8326532613251322130) = box12112_21_gram610_run0 :=
  box12112_21_gram610_run0_eq

def box12112_21_gram610 : Tree 12 := .close 26 0x5031502151bab1a4b563b372a152b432b1324251421054baa2b8a8b57283b873b563b2635163b372b362b8326532613251322130
private theorem box12112_21_gram610_checked : box12112_21_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram610_run (by decide +kernel)

private def box12112_21_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram609_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130))).map Grid.toRows)
private def box12112_21_gram611_run0 : Option (Grid 12) := box12112_21_gram611_run0Rows.map Grid.ofRows
private theorem box12112_21_gram611_run0_eq : (box12112_21_gram609_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130)) = box12112_21_gram611_run0 := by decide +kernel

private theorem box12112_21_gram611_run : box12112_21_gram609_right.bind (run row12112Orientation.signs 8 0x51bab1a5b563a1526532b13251322130) = box12112_21_gram611_run0 :=
  box12112_21_gram611_run0_eq

def box12112_21_gram611 : Tree 12 := .close 8 0x51bab1a5b563a1526532b13251322130
private theorem box12112_21_gram611_checked : box12112_21_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram609_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram611_run (by decide +kernel)

def box12112_21_gram609 : Tree 12 := .split 18 0xa253b372a3b57285b563b263b3727532a3b6b263a6b2b3727285b263b3727532a2857283 2 3 (31555424036841) box12112_21_gram610 box12112_21_gram611
private theorem box12112_21_gram609_checked : box12112_21_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram608_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram609_run box12112_21_gram609_left_eq box12112_21_gram609_right_eq box12112_21_gram610_checked box12112_21_gram611_checked

private def box12112_21_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram608_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563a1526532b13281325132a2b85386a8b5b863b563b2638163b372863265327283516353828652))).map Grid.toRows)
private def box12112_21_gram612_run0 : Option (Grid 12) := box12112_21_gram612_run0Rows.map Grid.ofRows
private theorem box12112_21_gram612_run0_eq : (box12112_21_gram608_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563a1526532b13281325132a2b85386a8b5b863b563b2638163b372863265327283516353828652)) = box12112_21_gram612_run0 := by decide +kernel

private theorem box12112_21_gram612_run : box12112_21_gram608_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563a1526532b13281325132a2b85386a8b5b863b563b2638163b372863265327283516353828652) = box12112_21_gram612_run0 :=
  box12112_21_gram612_run0_eq

def box12112_21_gram612 : Tree 12 := .close 25 0x51baa1b8a8b5b1a5b873b563a1526532b13281325132a2b85386a8b5b863b563b2638163b372863265327283516353828652
private theorem box12112_21_gram612_checked : box12112_21_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram612_run (by decide +kernel)

def box12112_21_gram608 : Tree 12 := .split 3 0xb26365326132 2 8 (-150695091889020) box12112_21_gram609 box12112_21_gram612
private theorem box12112_21_gram608_checked : box12112_21_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram607_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram608_run box12112_21_gram608_left_eq box12112_21_gram608_right_eq box12112_21_gram609_checked box12112_21_gram612_checked

private def box12112_21_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram607_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263b372b362a6327632a2b8a8b5a3b5728576b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_21_gram613_run0 : Option (Grid 12) := box12112_21_gram613_run0Rows.map Grid.ofRows
private theorem box12112_21_gram613_run0_eq : (box12112_21_gram607_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263b372b362a6327632a2b8a8b5a3b5728576b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132)) = box12112_21_gram613_run0 := by decide +kernel

private def box12112_21_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram613_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263))).map Grid.toRows)
private def box12112_21_gram613_run32 : Option (Grid 12) := box12112_21_gram613_run32Rows.map Grid.ofRows
private theorem box12112_21_gram613_run32_eq : (box12112_21_gram613_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263)) = box12112_21_gram613_run32 := by decide +kernel

private def box12112_21_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram613_run32.bind (run row12112Orientation.signs 3 0xb1a4a194b183))).map Grid.toRows)
private def box12112_21_gram613_run64 : Option (Grid 12) := box12112_21_gram613_run64Rows.map Grid.ofRows
private theorem box12112_21_gram613_run64_eq : (box12112_21_gram613_run32.bind (run row12112Orientation.signs 3 0xb1a4a194b183)) = box12112_21_gram613_run64 := by decide +kernel

private theorem box12112_21_gram613_run : box12112_21_gram607_right.bind (run row12112Orientation.signs 67 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263b372b362a6327632a2b8a8b5a3b5728576b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132) = box12112_21_gram613_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263b372b362a6327632a2b8a8b5a3b5728576b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132 box12112_21_gram613_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263 box12112_21_gram613_run32_eq (box12112_21_gram613_run64_eq))

def box12112_21_gram613 : Tree 12 := .close 67 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a165b132a132a6b8a3b8a2b8a86582b3b873b372b362a6b8a8b5728586b3b8738673b5637563b263b372b362a6327632a2b8a8b5a3b5728576b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132
private theorem box12112_21_gram613_checked : box12112_21_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram613_run (by decide +kernel)

def box12112_21_gram607 : Tree 12 := .split 17 0x7285b263b37275327285b263b37275327285b263b372753272857283753251322130 3 6 (53600824158824) box12112_21_gram608 box12112_21_gram613
private theorem box12112_21_gram607_checked : box12112_21_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram606_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram607_run box12112_21_gram607_left_eq box12112_21_gram607_right_eq box12112_21_gram608_checked box12112_21_gram613_checked

private def box12112_21_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram606_right.bind (run row12112Orientation.signs 14 0xb063b372753271327285b263b37275327283b263b372513260322130))).map Grid.toRows)
private def box12112_21_gram614_run0 : Option (Grid 12) := box12112_21_gram614_run0Rows.map Grid.ofRows
private theorem box12112_21_gram614_run0_eq : (box12112_21_gram606_right.bind (run row12112Orientation.signs 14 0xb063b372753271327285b263b37275327283b263b372513260322130)) = box12112_21_gram614_run0 := by decide +kernel

private theorem box12112_21_gram614_run : box12112_21_gram606_right.bind (run row12112Orientation.signs 14 0xb063b372753271327285b263b37275327283b263b372513260322130) = box12112_21_gram614_run0 :=
  box12112_21_gram614_run0_eq

private def box12112_21_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram614_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram614_left : Option (Grid 12) := box12112_21_gram614_leftRows.map Grid.ofRows
private theorem box12112_21_gram614_left_eq : splitChild? row12112Orientation.signs box12112_21_gram614_run0 0 0 3 6 (53600824158824) false = box12112_21_gram614_left := by decide +kernel

private def box12112_21_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram614_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram614_right : Option (Grid 12) := box12112_21_gram614_rightRows.map Grid.ofRows
private theorem box12112_21_gram614_right_eq : splitChild? row12112Orientation.signs box12112_21_gram614_run0 0 0 3 6 (53600824158824) true = box12112_21_gram614_right := by decide +kernel

private def box12112_21_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram614_left.bind (run row12112Orientation.signs 17 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b263506365326032))).map Grid.toRows)
private def box12112_21_gram615_run0 : Option (Grid 12) := box12112_21_gram615_run0Rows.map Grid.ofRows
private theorem box12112_21_gram615_run0_eq : (box12112_21_gram614_left.bind (run row12112Orientation.signs 17 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b263506365326032)) = box12112_21_gram615_run0 := by decide +kernel

private theorem box12112_21_gram615_run : box12112_21_gram614_left.bind (run row12112Orientation.signs 17 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b263506365326032) = box12112_21_gram615_run0 :=
  box12112_21_gram615_run0_eq

private def box12112_21_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram615_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram615_left : Option (Grid 12) := box12112_21_gram615_leftRows.map Grid.ofRows
private theorem box12112_21_gram615_left_eq : splitChild? row12112Orientation.signs box12112_21_gram615_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram615_left := by decide +kernel

private def box12112_21_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram615_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram615_right : Option (Grid 12) := box12112_21_gram615_rightRows.map Grid.ofRows
private theorem box12112_21_gram615_right_eq : splitChild? row12112Orientation.signs box12112_21_gram615_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram615_right := by decide +kernel

private def box12112_21_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram615_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b3729362753271329271a1505120a0b8a8b57285728350828052b8328132))).map Grid.toRows)
private def box12112_21_gram616_run0 : Option (Grid 12) := box12112_21_gram616_run0Rows.map Grid.ofRows
private theorem box12112_21_gram616_run0_eq : (box12112_21_gram615_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b3729362753271329271a1505120a0b8a8b57285728350828052b8328132)) = box12112_21_gram616_run0 := by decide +kernel

private def box12112_21_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram616_run0.bind (run row12112Orientation.signs 9 0xb1a2a152a2b1a25151bab1a5a1949183b563))).map Grid.toRows)
private def box12112_21_gram616_run32 : Option (Grid 12) := box12112_21_gram616_run32Rows.map Grid.ofRows
private theorem box12112_21_gram616_run32_eq : (box12112_21_gram616_run0.bind (run row12112Orientation.signs 9 0xb1a2a152a2b1a25151bab1a5a1949183b563)) = box12112_21_gram616_run32 := by decide +kernel

private theorem box12112_21_gram616_run : box12112_21_gram615_left.bind (run row12112Orientation.signs 41 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b3729362753271329271a1505120a0b8a8b57285728350828052b8328132) = box12112_21_gram616_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b3729362753271329271a1505120a0b8a8b57285728350828052b8328132 box12112_21_gram616_run0_eq (box12112_21_gram616_run32_eq)

def box12112_21_gram616 : Tree 12 := .close 41 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b3729362753271329271a1505120a0b8a8b57285728350828052b8328132
private theorem box12112_21_gram616_checked : box12112_21_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram615_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram616_run (by decide +kernel)

private def box12112_21_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram615_right.bind (run row12112Orientation.signs 10 0xb263b372b263b3727285b263b372753272855082))).map Grid.toRows)
private def box12112_21_gram617_run0 : Option (Grid 12) := box12112_21_gram617_run0Rows.map Grid.ofRows
private theorem box12112_21_gram617_run0_eq : (box12112_21_gram615_right.bind (run row12112Orientation.signs 10 0xb263b372b263b3727285b263b372753272855082)) = box12112_21_gram617_run0 := by decide +kernel

private theorem box12112_21_gram617_run : box12112_21_gram615_right.bind (run row12112Orientation.signs 10 0xb263b372b263b3727285b263b372753272855082) = box12112_21_gram617_run0 :=
  box12112_21_gram617_run0_eq

private def box12112_21_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram617_run0 0 0 2 3 (44765067725803) false).map Grid.toRows)
private def box12112_21_gram617_left : Option (Grid 12) := box12112_21_gram617_leftRows.map Grid.ofRows
private theorem box12112_21_gram617_left_eq : splitChild? row12112Orientation.signs box12112_21_gram617_run0 0 0 2 3 (44765067725803) false = box12112_21_gram617_left := by decide +kernel

private def box12112_21_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram617_run0 0 0 2 3 (44765067725803) true).map Grid.toRows)
private def box12112_21_gram617_right : Option (Grid 12) := box12112_21_gram617_rightRows.map Grid.ofRows
private theorem box12112_21_gram617_right_eq : splitChild? row12112Orientation.signs box12112_21_gram617_run0 0 0 2 3 (44765067725803) true = box12112_21_gram617_right := by decide +kernel

private def box12112_21_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram617_left.bind (run row12112Orientation.signs 25 0x52b1b5a1b2a1a251a15051baa0b8a8b5b1a5a194b873b5635382b37291628052b8326532b13261325132b032503292712130))).map Grid.toRows)
private def box12112_21_gram618_run0 : Option (Grid 12) := box12112_21_gram618_run0Rows.map Grid.ofRows
private theorem box12112_21_gram618_run0_eq : (box12112_21_gram617_left.bind (run row12112Orientation.signs 25 0x52b1b5a1b2a1a251a15051baa0b8a8b5b1a5a194b873b5635382b37291628052b8326532b13261325132b032503292712130)) = box12112_21_gram618_run0 := by decide +kernel

private theorem box12112_21_gram618_run : box12112_21_gram617_left.bind (run row12112Orientation.signs 25 0x52b1b5a1b2a1a251a15051baa0b8a8b5b1a5a194b873b5635382b37291628052b8326532b13261325132b032503292712130) = box12112_21_gram618_run0 :=
  box12112_21_gram618_run0_eq

def box12112_21_gram618 : Tree 12 := .close 25 0x52b1b5a1b2a1a251a15051baa0b8a8b5b1a5a194b873b5635382b37291628052b8326532b13261325132b032503292712130
private theorem box12112_21_gram618_checked : box12112_21_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram617_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram618_run (by decide +kernel)

private def box12112_21_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram617_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram619_run0 : Option (Grid 12) := box12112_21_gram619_run0Rows.map Grid.ofRows
private theorem box12112_21_gram619_run0_eq : (box12112_21_gram617_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_21_gram619_run0 := by decide +kernel

private theorem box12112_21_gram619_run : box12112_21_gram617_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_21_gram619_run0 :=
  box12112_21_gram619_run0_eq

def box12112_21_gram619 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_21_gram619_checked : box12112_21_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram617_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram619_run (by decide +kernel)

def box12112_21_gram617 : Tree 12 := .split 10 0xb263b372b263b3727285b263b372753272855082 2 3 (44765067725803) box12112_21_gram618 box12112_21_gram619
private theorem box12112_21_gram617_checked : box12112_21_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram615_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram617_run box12112_21_gram617_left_eq box12112_21_gram617_right_eq box12112_21_gram618_checked box12112_21_gram619_checked

def box12112_21_gram615 : Tree 12 := .split 17 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b263506365326032 2 8 (-150695091889020) box12112_21_gram616 box12112_21_gram617
private theorem box12112_21_gram615_checked : box12112_21_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram615_run box12112_21_gram615_left_eq box12112_21_gram615_right_eq box12112_21_gram616_checked box12112_21_gram617_checked

private def box12112_21_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram614_right.bind (run row12112Orientation.signs 17 0xb132b032b263b372b263b3727285b5637563b263b372a05250327683b26350636532))).map Grid.toRows)
private def box12112_21_gram620_run0 : Option (Grid 12) := box12112_21_gram620_run0Rows.map Grid.ofRows
private theorem box12112_21_gram620_run0_eq : (box12112_21_gram614_right.bind (run row12112Orientation.signs 17 0xb132b032b263b372b263b3727285b5637563b263b372a05250327683b26350636532)) = box12112_21_gram620_run0 := by decide +kernel

private theorem box12112_21_gram620_run : box12112_21_gram614_right.bind (run row12112Orientation.signs 17 0xb132b032b263b372b263b3727285b5637563b263b372a05250327683b26350636532) = box12112_21_gram620_run0 :=
  box12112_21_gram620_run0_eq

private def box12112_21_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram620_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram620_left : Option (Grid 12) := box12112_21_gram620_leftRows.map Grid.ofRows
private theorem box12112_21_gram620_left_eq : splitChild? row12112Orientation.signs box12112_21_gram620_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram620_left := by decide +kernel

private def box12112_21_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram620_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram620_right : Option (Grid 12) := box12112_21_gram620_rightRows.map Grid.ofRows
private theorem box12112_21_gram620_right_eq : splitChild? row12112Orientation.signs box12112_21_gram620_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram620_right := by decide +kernel

private def box12112_21_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram620_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321a150a0b8a8b5b1a57285a194b563756376b2b37291727132a1505120a0b8a8b57285728350828052b832))).map Grid.toRows)
private def box12112_21_gram621_run0 : Option (Grid 12) := box12112_21_gram621_run0Rows.map Grid.ofRows
private theorem box12112_21_gram621_run0_eq : (box12112_21_gram620_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321a150a0b8a8b5b1a57285a194b563756376b2b37291727132a1505120a0b8a8b57285728350828052b832)) = box12112_21_gram621_run0 := by decide +kernel

private def box12112_21_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram621_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba))).map Grid.toRows)
private def box12112_21_gram621_run32 : Option (Grid 12) := box12112_21_gram621_run32Rows.map Grid.ofRows
private theorem box12112_21_gram621_run32_eq : (box12112_21_gram621_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba)) = box12112_21_gram621_run32 := by decide +kernel

private theorem box12112_21_gram621_run : box12112_21_gram620_left.bind (run row12112Orientation.signs 37 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321a150a0b8a8b5b1a57285a194b563756376b2b37291727132a1505120a0b8a8b57285728350828052b832) = box12112_21_gram621_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321a150a0b8a8b5b1a57285a194b563756376b2b37291727132a1505120a0b8a8b57285728350828052b832 box12112_21_gram621_run0_eq (box12112_21_gram621_run32_eq)

def box12112_21_gram621 : Tree 12 := .close 37 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321a150a0b8a8b5b1a57285a194b563756376b2b37291727132a1505120a0b8a8b57285728350828052b832
private theorem box12112_21_gram621_checked : box12112_21_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram620_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram621_run (by decide +kernel)

private def box12112_21_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram620_right.bind (run row12112Orientation.signs 18 0xa150a0b8b372a052a2857285b032a8b5b863b563b263b372b263b3727532728550828052))).map Grid.toRows)
private def box12112_21_gram622_run0 : Option (Grid 12) := box12112_21_gram622_run0Rows.map Grid.ofRows
private theorem box12112_21_gram622_run0_eq : (box12112_21_gram620_right.bind (run row12112Orientation.signs 18 0xa150a0b8b372a052a2857285b032a8b5b863b563b263b372b263b3727532728550828052)) = box12112_21_gram622_run0 := by decide +kernel

private theorem box12112_21_gram622_run : box12112_21_gram620_right.bind (run row12112Orientation.signs 18 0xa150a0b8b372a052a2857285b032a8b5b863b563b263b372b263b3727532728550828052) = box12112_21_gram622_run0 :=
  box12112_21_gram622_run0_eq

private def box12112_21_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram622_run0 0 0 2 3 (44765067725803) false).map Grid.toRows)
private def box12112_21_gram622_left : Option (Grid 12) := box12112_21_gram622_leftRows.map Grid.ofRows
private theorem box12112_21_gram622_left_eq : splitChild? row12112Orientation.signs box12112_21_gram622_run0 0 0 2 3 (44765067725803) false = box12112_21_gram622_left := by decide +kernel

private def box12112_21_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram622_run0 0 0 2 3 (44765067725803) true).map Grid.toRows)
private def box12112_21_gram622_right : Option (Grid 12) := box12112_21_gram622_rightRows.map Grid.ofRows
private theorem box12112_21_gram622_right_eq : splitChild? row12112Orientation.signs box12112_21_gram622_run0 0 0 2 3 (44765067725803) true = box12112_21_gram622_right := by decide +kernel

private def box12112_21_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram622_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382b372b36291626532b1326132513292712130))).map Grid.toRows)
private def box12112_21_gram623_run0 : Option (Grid 12) := box12112_21_gram623_run0Rows.map Grid.ofRows
private theorem box12112_21_gram623_run0_eq : (box12112_21_gram622_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382b372b36291626532b1326132513292712130)) = box12112_21_gram623_run0 := by decide +kernel

private theorem box12112_21_gram623_run : box12112_21_gram622_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382b372b36291626532b1326132513292712130) = box12112_21_gram623_run0 :=
  box12112_21_gram623_run0_eq

def box12112_21_gram623 : Tree 12 := .close 13 0xb1a5a194b5635382b372b36291626532b1326132513292712130
private theorem box12112_21_gram623_checked : box12112_21_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram623_run (by decide +kernel)

private def box12112_21_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram622_right.bind (run row12112Orientation.signs 7 0xb1a5a19491626132513292712130))).map Grid.toRows)
private def box12112_21_gram624_run0 : Option (Grid 12) := box12112_21_gram624_run0Rows.map Grid.ofRows
private theorem box12112_21_gram624_run0_eq : (box12112_21_gram622_right.bind (run row12112Orientation.signs 7 0xb1a5a19491626132513292712130)) = box12112_21_gram624_run0 := by decide +kernel

private theorem box12112_21_gram624_run : box12112_21_gram622_right.bind (run row12112Orientation.signs 7 0xb1a5a19491626132513292712130) = box12112_21_gram624_run0 :=
  box12112_21_gram624_run0_eq

def box12112_21_gram624 : Tree 12 := .close 7 0xb1a5a19491626132513292712130
private theorem box12112_21_gram624_checked : box12112_21_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram622_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram624_run (by decide +kernel)

def box12112_21_gram622 : Tree 12 := .split 18 0xa150a0b8b372a052a2857285b032a8b5b863b563b263b372b263b3727532728550828052 2 3 (44765067725803) box12112_21_gram623 box12112_21_gram624
private theorem box12112_21_gram622_checked : box12112_21_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram620_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram622_run box12112_21_gram622_left_eq box12112_21_gram622_right_eq box12112_21_gram623_checked box12112_21_gram624_checked

def box12112_21_gram620 : Tree 12 := .split 17 0xb132b032b263b372b263b3727285b5637563b263b372a05250327683b26350636532 2 8 (-150695091889020) box12112_21_gram621 box12112_21_gram622
private theorem box12112_21_gram620_checked : box12112_21_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram620_run box12112_21_gram620_left_eq box12112_21_gram620_right_eq box12112_21_gram621_checked box12112_21_gram622_checked

def box12112_21_gram614 : Tree 12 := .split 14 0xb063b372753271327285b263b37275327283b263b372513260322130 3 6 (53600824158824) box12112_21_gram615 box12112_21_gram620
private theorem box12112_21_gram614_checked : box12112_21_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram606_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram614_run box12112_21_gram614_left_eq box12112_21_gram614_right_eq box12112_21_gram615_checked box12112_21_gram620_checked

def box12112_21_gram606 : Tree 12 := .split 7 0xb173b263b372b263a28572857283 2 3 (38160245881322) box12112_21_gram607 box12112_21_gram614
private theorem box12112_21_gram606_checked : box12112_21_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram605_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram606_run box12112_21_gram606_left_eq box12112_21_gram606_right_eq box12112_21_gram607_checked box12112_21_gram614_checked

private def box12112_21_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram605_right.bind (run row12112Orientation.signs 8 0x8673b173b263b37276327283b2637285))).map Grid.toRows)
private def box12112_21_gram625_run0 : Option (Grid 12) := box12112_21_gram625_run0Rows.map Grid.ofRows
private theorem box12112_21_gram625_run0_eq : (box12112_21_gram605_right.bind (run row12112Orientation.signs 8 0x8673b173b263b37276327283b2637285)) = box12112_21_gram625_run0 := by decide +kernel

private theorem box12112_21_gram625_run : box12112_21_gram605_right.bind (run row12112Orientation.signs 8 0x8673b173b263b37276327283b2637285) = box12112_21_gram625_run0 :=
  box12112_21_gram625_run0_eq

private def box12112_21_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram625_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram625_left : Option (Grid 12) := box12112_21_gram625_leftRows.map Grid.ofRows
private theorem box12112_21_gram625_left_eq : splitChild? row12112Orientation.signs box12112_21_gram625_run0 0 0 2 3 (38160245881322) false = box12112_21_gram625_left := by decide +kernel

private def box12112_21_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram625_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram625_right : Option (Grid 12) := box12112_21_gram625_rightRows.map Grid.ofRows
private theorem box12112_21_gram625_right_eq : splitChild? row12112Orientation.signs box12112_21_gram625_run0 0 0 2 3 (38160245881322) true = box12112_21_gram625_right := by decide +kernel

private def box12112_21_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram625_left.bind (run row12112Orientation.signs 31 0xb1a4b493b96343b2b3729362a152b432b132513221304210a2b84297b387b9869386538692863286a8b57283b873b863b563b26382636382b37286322130))).map Grid.toRows)
private def box12112_21_gram626_run0 : Option (Grid 12) := box12112_21_gram626_run0Rows.map Grid.ofRows
private theorem box12112_21_gram626_run0_eq : (box12112_21_gram625_left.bind (run row12112Orientation.signs 31 0xb1a4b493b96343b2b3729362a152b432b132513221304210a2b84297b387b9869386538692863286a8b57283b873b863b563b26382636382b37286322130)) = box12112_21_gram626_run0 := by decide +kernel

private theorem box12112_21_gram626_run : box12112_21_gram625_left.bind (run row12112Orientation.signs 31 0xb1a4b493b96343b2b3729362a152b432b132513221304210a2b84297b387b9869386538692863286a8b57283b873b863b563b26382636382b37286322130) = box12112_21_gram626_run0 :=
  box12112_21_gram626_run0_eq

def box12112_21_gram626 : Tree 12 := .close 31 0xb1a4b493b96343b2b3729362a152b432b132513221304210a2b84297b387b9869386538692863286a8b57283b873b863b563b26382636382b37286322130
private theorem box12112_21_gram626_checked : box12112_21_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram625_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram626_run (by decide +kernel)

private def box12112_21_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram625_right.bind (run row12112Orientation.signs 32 0xb1a4a19491838153b4a2a1528152a2b142b14251532151ba549695865386b1a59362a152b5326532b1325132a2b853869286a8b5b873b263b372b8328632b5328673b263b3727632a26572832130))).map Grid.toRows)
private def box12112_21_gram627_run0 : Option (Grid 12) := box12112_21_gram627_run0Rows.map Grid.ofRows
private theorem box12112_21_gram627_run0_eq : (box12112_21_gram625_right.bind (run row12112Orientation.signs 32 0xb1a4a19491838153b4a2a1528152a2b142b14251532151ba549695865386b1a59362a152b5326532b1325132a2b853869286a8b5b873b263b372b8328632b5328673b263b3727632a26572832130)) = box12112_21_gram627_run0 := by decide +kernel

private def box12112_21_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram627_run0.bind (run row12112Orientation.signs 7 0xb1a4a19491838153b4a2a1528152))).map Grid.toRows)
private def box12112_21_gram627_run32 : Option (Grid 12) := box12112_21_gram627_run32Rows.map Grid.ofRows
private theorem box12112_21_gram627_run32_eq : (box12112_21_gram627_run0.bind (run row12112Orientation.signs 7 0xb1a4a19491838153b4a2a1528152)) = box12112_21_gram627_run32 := by decide +kernel

private theorem box12112_21_gram627_run : box12112_21_gram625_right.bind (run row12112Orientation.signs 39 0xb1a4a19491838153b4a2a1528152a2b142b14251532151ba549695865386b1a59362a152b5326532b1325132a2b853869286a8b5b873b263b372b8328632b5328673b263b3727632a26572832130) = box12112_21_gram627_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a19491838153b4a2a1528152a2b142b14251532151ba549695865386b1a59362a152b5326532b1325132a2b853869286a8b5b873b263b372b8328632b5328673b263b3727632a26572832130 box12112_21_gram627_run0_eq (box12112_21_gram627_run32_eq)

def box12112_21_gram627 : Tree 12 := .close 39 0xb1a4a19491838153b4a2a1528152a2b142b14251532151ba549695865386b1a59362a152b5326532b1325132a2b853869286a8b5b873b263b372b8328632b5328673b263b3727632a26572832130
private theorem box12112_21_gram627_checked : box12112_21_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram625_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram627_run (by decide +kernel)

def box12112_21_gram625 : Tree 12 := .split 8 0x8673b173b263b37276327283b2637285 2 3 (38160245881322) box12112_21_gram626 box12112_21_gram627
private theorem box12112_21_gram625_checked : box12112_21_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram605_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram625_run box12112_21_gram625_left_eq box12112_21_gram625_right_eq box12112_21_gram626_checked box12112_21_gram627_checked

def box12112_21_gram605 : Tree 12 := .split 7 0x7563726376835163516265326132 2 8 (-139263774643869) box12112_21_gram606 box12112_21_gram625
theorem box12112_21_gram605_checked : box12112_21_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram605_run box12112_21_gram605_left_eq box12112_21_gram605_right_eq box12112_21_gram606_checked box12112_21_gram625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
