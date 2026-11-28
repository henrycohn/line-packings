module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram599_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_22_gram600_run0 : Option (Grid 12) := box12112_22_gram600_run0Rows.map Grid.ofRows
private theorem box12112_22_gram600_run0_eq : (box12112_22_gram599_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_22_gram600_run0 := by decide +kernel

private theorem box12112_22_gram600_run : box12112_22_gram599_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_22_gram600_run0 :=
  box12112_22_gram600_run0_eq

private def box12112_22_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram600_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram600_left : Option (Grid 12) := box12112_22_gram600_leftRows.map Grid.ofRows
private theorem box12112_22_gram600_left_eq : splitChild? row12112Orientation.signs box12112_22_gram600_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram600_left := by decide +kernel

private def box12112_22_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram600_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram600_right : Option (Grid 12) := box12112_22_gram600_rightRows.map Grid.ofRows
private theorem box12112_22_gram600_right_eq : splitChild? row12112Orientation.signs box12112_22_gram600_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram600_right := by decide +kernel

private theorem box12112_22_gram601_run : box12112_22_gram600_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram600_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram600_left

private def box12112_22_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram600_left 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram601_left : Option (Grid 12) := box12112_22_gram601_leftRows.map Grid.ofRows
private theorem box12112_22_gram601_left_eq : splitChild? row12112Orientation.signs box12112_22_gram600_left 0 0 2 3 (38569662837059) false = box12112_22_gram601_left := by decide +kernel

private def box12112_22_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram600_left 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram601_right : Option (Grid 12) := box12112_22_gram601_rightRows.map Grid.ofRows
private theorem box12112_22_gram601_right_eq : splitChild? row12112Orientation.signs box12112_22_gram600_left 0 0 2 3 (38569662837059) true = box12112_22_gram601_right := by decide +kernel

private def box12112_22_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram601_left.bind (run row12112Orientation.signs 11 0x7285b173753272857532421072857283756365322130))).map Grid.toRows)
private def box12112_22_gram602_run0 : Option (Grid 12) := box12112_22_gram602_run0Rows.map Grid.ofRows
private theorem box12112_22_gram602_run0_eq : (box12112_22_gram601_left.bind (run row12112Orientation.signs 11 0x7285b173753272857532421072857283756365322130)) = box12112_22_gram602_run0 := by decide +kernel

private theorem box12112_22_gram602_run : box12112_22_gram601_left.bind (run row12112Orientation.signs 11 0x7285b173753272857532421072857283756365322130) = box12112_22_gram602_run0 :=
  box12112_22_gram602_run0_eq

private def box12112_22_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram602_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram602_left : Option (Grid 12) := box12112_22_gram602_leftRows.map Grid.ofRows
private theorem box12112_22_gram602_left_eq : splitChild? row12112Orientation.signs box12112_22_gram602_run0 0 0 3 6 (30273693016142) false = box12112_22_gram602_left := by decide +kernel

private def box12112_22_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram602_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram602_right : Option (Grid 12) := box12112_22_gram602_rightRows.map Grid.ofRows
private theorem box12112_22_gram602_right_eq : splitChild? row12112Orientation.signs box12112_22_gram602_run0 0 0 3 6 (30273693016142) true = box12112_22_gram602_right := by decide +kernel

private def box12112_22_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram602_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263516386526132))).map Grid.toRows)
private def box12112_22_gram603_run0 : Option (Grid 12) := box12112_22_gram603_run0Rows.map Grid.ofRows
private theorem box12112_22_gram603_run0_eq : (box12112_22_gram602_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263516386526132)) = box12112_22_gram603_run0 := by decide +kernel

private theorem box12112_22_gram603_run : box12112_22_gram602_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263516386526132) = box12112_22_gram603_run0 :=
  box12112_22_gram603_run0_eq

private def box12112_22_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram603_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram603_left : Option (Grid 12) := box12112_22_gram603_leftRows.map Grid.ofRows
private theorem box12112_22_gram603_left_eq : splitChild? row12112Orientation.signs box12112_22_gram603_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram603_left := by decide +kernel

private def box12112_22_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram603_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram603_right : Option (Grid 12) := box12112_22_gram603_rightRows.map Grid.ofRows
private theorem box12112_22_gram603_right_eq : splitChild? row12112Orientation.signs box12112_22_gram603_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram603_right := by decide +kernel

private def box12112_22_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram603_left.bind (run row12112Orientation.signs 9 0xb3729172b263b37271327285753272835082))).map Grid.toRows)
private def box12112_22_gram604_run0 : Option (Grid 12) := box12112_22_gram604_run0Rows.map Grid.ofRows
private theorem box12112_22_gram604_run0_eq : (box12112_22_gram603_left.bind (run row12112Orientation.signs 9 0xb3729172b263b37271327285753272835082)) = box12112_22_gram604_run0 := by decide +kernel

private theorem box12112_22_gram604_run : box12112_22_gram603_left.bind (run row12112Orientation.signs 9 0xb3729172b263b37271327285753272835082) = box12112_22_gram604_run0 :=
  box12112_22_gram604_run0_eq

private def box12112_22_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram604_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram604_left : Option (Grid 12) := box12112_22_gram604_leftRows.map Grid.ofRows
private theorem box12112_22_gram604_left_eq : splitChild? row12112Orientation.signs box12112_22_gram604_run0 0 0 2 3 (32032816621078) false = box12112_22_gram604_left := by decide +kernel

private def box12112_22_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram604_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram604_right : Option (Grid 12) := box12112_22_gram604_rightRows.map Grid.ofRows
private theorem box12112_22_gram604_right_eq : splitChild? row12112Orientation.signs box12112_22_gram604_run0 0 0 2 3 (32032816621078) true = box12112_22_gram604_right := by decide +kernel

private def box12112_22_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram604_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a4a154b432b1324231431054bab563816343b2b372b8328632b43242514051421054ba7283b563b2635163b37286526532613251322130))).map Grid.toRows)
private def box12112_22_gram605_run0 : Option (Grid 12) := box12112_22_gram605_run0Rows.map Grid.ofRows
private theorem box12112_22_gram605_run0_eq : (box12112_22_gram604_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a4a154b432b1324231431054bab563816343b2b372b8328632b43242514051421054ba7283b563b2635163b37286526532613251322130)) = box12112_22_gram605_run0 := by decide +kernel

private theorem box12112_22_gram605_run : box12112_22_gram604_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a4a154b432b1324231431054bab563816343b2b372b8328632b43242514051421054ba7283b563b2635163b37286526532613251322130) = box12112_22_gram605_run0 :=
  box12112_22_gram605_run0_eq

def box12112_22_gram605 : Tree 12 := .close 31 0x51baa1b8a8b5b1a4a154b432b1324231431054bab563816343b2b372b8328632b43242514051421054ba7283b563b2635163b37286526532613251322130
private theorem box12112_22_gram605_checked : box12112_22_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram605_run (by decide +kernel)

private def box12112_22_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram604_right.bind (run row12112Orientation.signs 11 0xb231b1a5a1949183b563936265328132513292712130))).map Grid.toRows)
private def box12112_22_gram606_run0 : Option (Grid 12) := box12112_22_gram606_run0Rows.map Grid.ofRows
private theorem box12112_22_gram606_run0_eq : (box12112_22_gram604_right.bind (run row12112Orientation.signs 11 0xb231b1a5a1949183b563936265328132513292712130)) = box12112_22_gram606_run0 := by decide +kernel

private theorem box12112_22_gram606_run : box12112_22_gram604_right.bind (run row12112Orientation.signs 11 0xb231b1a5a1949183b563936265328132513292712130) = box12112_22_gram606_run0 :=
  box12112_22_gram606_run0_eq

def box12112_22_gram606 : Tree 12 := .close 11 0xb231b1a5a1949183b563936265328132513292712130
private theorem box12112_22_gram606_checked : box12112_22_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram606_run (by decide +kernel)

def box12112_22_gram604 : Tree 12 := .split 9 0xb3729172b263b37271327285753272835082 2 3 (32032816621078) box12112_22_gram605 box12112_22_gram606
private theorem box12112_22_gram604_checked : box12112_22_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram604_run box12112_22_gram604_left_eq box12112_22_gram604_right_eq box12112_22_gram605_checked box12112_22_gram606_checked

private def box12112_22_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram603_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a3414310a2b8a186a8b5a3b5b873b563b263a6b243b2b372b8324251405154baa2b8a3b6a8b5a285b873b863b563b263b37265328132513253867283816350828632))).map Grid.toRows)
private def box12112_22_gram607_run0 : Option (Grid 12) := box12112_22_gram607_run0Rows.map Grid.ofRows
private theorem box12112_22_gram607_run0_eq : (box12112_22_gram603_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a3414310a2b8a186a8b5a3b5b873b563b263a6b243b2b372b8324251405154baa2b8a3b6a8b5a285b873b863b563b263b37265328132513253867283816350828632)) = box12112_22_gram607_run0 := by decide +kernel

private def box12112_22_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram607_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341))).map Grid.toRows)
private def box12112_22_gram607_run32 : Option (Grid 12) := box12112_22_gram607_run32Rows.map Grid.ofRows
private theorem box12112_22_gram607_run32_eq : (box12112_22_gram607_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341)) = box12112_22_gram607_run32 := by decide +kernel

private theorem box12112_22_gram607_run : box12112_22_gram603_right.bind (run row12112Orientation.signs 37 0x51bab1a5b132a132a3414310a2b8a186a8b5a3b5b873b563b263a6b243b2b372b8324251405154baa2b8a3b6a8b5a285b873b863b563b263b37265328132513253867283816350828632) = box12112_22_gram607_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5b132a132a3414310a2b8a186a8b5a3b5b873b563b263a6b243b2b372b8324251405154baa2b8a3b6a8b5a285b873b863b563b263b37265328132513253867283816350828632 box12112_22_gram607_run0_eq (box12112_22_gram607_run32_eq)

def box12112_22_gram607 : Tree 12 := .close 37 0x51bab1a5b132a132a3414310a2b8a186a8b5a3b5b873b563b263a6b243b2b372b8324251405154baa2b8a3b6a8b5a285b873b863b563b263b37265328132513253867283816350828632
private theorem box12112_22_gram607_checked : box12112_22_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram607_run (by decide +kernel)

def box12112_22_gram603 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263516386526132 2 8 (-150992513048509) box12112_22_gram604 box12112_22_gram607
private theorem box12112_22_gram603_checked : box12112_22_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram602_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram603_run box12112_22_gram603_left_eq box12112_22_gram603_right_eq box12112_22_gram604_checked box12112_22_gram607_checked

private def box12112_22_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram602_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2635163865265326132))).map Grid.toRows)
private def box12112_22_gram608_run0 : Option (Grid 12) := box12112_22_gram608_run0Rows.map Grid.ofRows
private theorem box12112_22_gram608_run0_eq : (box12112_22_gram602_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2635163865265326132)) = box12112_22_gram608_run0 := by decide +kernel

private theorem box12112_22_gram608_run : box12112_22_gram602_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2635163865265326132) = box12112_22_gram608_run0 :=
  box12112_22_gram608_run0_eq

private def box12112_22_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram608_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram608_left : Option (Grid 12) := box12112_22_gram608_leftRows.map Grid.ofRows
private theorem box12112_22_gram608_left_eq : splitChild? row12112Orientation.signs box12112_22_gram608_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram608_left := by decide +kernel

private def box12112_22_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram608_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram608_right : Option (Grid 12) := box12112_22_gram608_rightRows.map Grid.ofRows
private theorem box12112_22_gram608_right_eq : splitChild? row12112Orientation.signs box12112_22_gram608_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram608_right := by decide +kernel

private def box12112_22_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram608_left.bind (run row12112Orientation.signs 9 0xb263b3729172b263b3727285753272835082))).map Grid.toRows)
private def box12112_22_gram609_run0 : Option (Grid 12) := box12112_22_gram609_run0Rows.map Grid.ofRows
private theorem box12112_22_gram609_run0_eq : (box12112_22_gram608_left.bind (run row12112Orientation.signs 9 0xb263b3729172b263b3727285753272835082)) = box12112_22_gram609_run0 := by decide +kernel

private theorem box12112_22_gram609_run : box12112_22_gram608_left.bind (run row12112Orientation.signs 9 0xb263b3729172b263b3727285753272835082) = box12112_22_gram609_run0 :=
  box12112_22_gram609_run0_eq

private def box12112_22_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram609_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram609_left : Option (Grid 12) := box12112_22_gram609_leftRows.map Grid.ofRows
private theorem box12112_22_gram609_left_eq : splitChild? row12112Orientation.signs box12112_22_gram609_run0 0 0 2 3 (32032816621078) false = box12112_22_gram609_left := by decide +kernel

private def box12112_22_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram609_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram609_right : Option (Grid 12) := box12112_22_gram609_rightRows.map Grid.ofRows
private theorem box12112_22_gram609_right_eq : splitChild? row12112Orientation.signs box12112_22_gram609_run0 0 0 2 3 (32032816621078) true = box12112_22_gram609_right := by decide +kernel

private def box12112_22_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram609_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_22_gram610_run0 : Option (Grid 12) := box12112_22_gram610_run0Rows.map Grid.ofRows
private theorem box12112_22_gram610_run0_eq : (box12112_22_gram609_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130)) = box12112_22_gram610_run0 := by decide +kernel

private theorem box12112_22_gram610_run : box12112_22_gram609_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130) = box12112_22_gram610_run0 :=
  box12112_22_gram610_run0_eq

def box12112_22_gram610 : Tree 12 := .close 25 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b3726532613251322130
private theorem box12112_22_gram610_checked : box12112_22_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram610_run (by decide +kernel)

private def box12112_22_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram609_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152a2b19271a150a0b8a0b6a8b5b1a5a19497839183b563b263b06393625062b8326532b13281325132b0328032603292712130))).map Grid.toRows)
private def box12112_22_gram611_run0 : Option (Grid 12) := box12112_22_gram611_run0Rows.map Grid.ofRows
private theorem box12112_22_gram611_run0_eq : (box12112_22_gram609_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152a2b19271a150a0b8a0b6a8b5b1a5a19497839183b563b263b06393625062b8326532b13281325132b0328032603292712130)) = box12112_22_gram611_run0 := by decide +kernel

private theorem box12112_22_gram611_run : box12112_22_gram609_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152a2b19271a150a0b8a0b6a8b5b1a5a19497839183b563b263b06393625062b8326532b13281325132b0328032603292712130) = box12112_22_gram611_run0 :=
  box12112_22_gram611_run0_eq

def box12112_22_gram611 : Tree 12 := .close 32 0xb1a5a1949183b563b3729362a152a2b19271a150a0b8a0b6a8b5b1a5a19497839183b563b263b06393625062b8326532b13281325132b0328032603292712130
private theorem box12112_22_gram611_checked : box12112_22_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram609_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram611_run (by decide +kernel)

def box12112_22_gram609 : Tree 12 := .split 9 0xb263b3729172b263b3727285753272835082 2 3 (32032816621078) box12112_22_gram610 box12112_22_gram611
private theorem box12112_22_gram609_checked : box12112_22_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram608_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram609_run box12112_22_gram609_left_eq box12112_22_gram609_right_eq box12112_22_gram610_checked box12112_22_gram611_checked

private def box12112_22_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram608_right.bind (run row12112Orientation.signs 26 0x325151baa1b8a186a8b5b1a5b563a6b2b372a152b832b1325132a2b8a8b5b873b863b563b263b372653281325386728381638632))).map Grid.toRows)
private def box12112_22_gram612_run0 : Option (Grid 12) := box12112_22_gram612_run0Rows.map Grid.ofRows
private theorem box12112_22_gram612_run0_eq : (box12112_22_gram608_right.bind (run row12112Orientation.signs 26 0x325151baa1b8a186a8b5b1a5b563a6b2b372a152b832b1325132a2b8a8b5b873b863b563b263b372653281325386728381638632)) = box12112_22_gram612_run0 := by decide +kernel

private theorem box12112_22_gram612_run : box12112_22_gram608_right.bind (run row12112Orientation.signs 26 0x325151baa1b8a186a8b5b1a5b563a6b2b372a152b832b1325132a2b8a8b5b873b863b563b263b372653281325386728381638632) = box12112_22_gram612_run0 :=
  box12112_22_gram612_run0_eq

def box12112_22_gram612 : Tree 12 := .close 26 0x325151baa1b8a186a8b5b1a5b563a6b2b372a152b832b1325132a2b8a8b5b873b863b563b263b372653281325386728381638632
private theorem box12112_22_gram612_checked : box12112_22_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram612_run (by decide +kernel)

def box12112_22_gram608 : Tree 12 := .split 11 0xb263b372b263b372b263b372b2635163865265326132 2 8 (-150992513048509) box12112_22_gram609 box12112_22_gram612
private theorem box12112_22_gram608_checked : box12112_22_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram602_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram608_run box12112_22_gram608_left_eq box12112_22_gram608_right_eq box12112_22_gram609_checked box12112_22_gram612_checked

def box12112_22_gram602 : Tree 12 := .split 11 0x7285b173753272857532421072857283756365322130 3 6 (30273693016142) box12112_22_gram603 box12112_22_gram608
private theorem box12112_22_gram602_checked : box12112_22_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram601_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram602_run box12112_22_gram602_left_eq box12112_22_gram602_right_eq box12112_22_gram603_checked box12112_22_gram608_checked

private def box12112_22_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram601_right.bind (run row12112Orientation.signs 16 0x72857532713272857532728575327285752172857283b263b162613251322130))).map Grid.toRows)
private def box12112_22_gram613_run0 : Option (Grid 12) := box12112_22_gram613_run0Rows.map Grid.ofRows
private theorem box12112_22_gram613_run0_eq : (box12112_22_gram601_right.bind (run row12112Orientation.signs 16 0x72857532713272857532728575327285752172857283b263b162613251322130)) = box12112_22_gram613_run0 := by decide +kernel

private theorem box12112_22_gram613_run : box12112_22_gram601_right.bind (run row12112Orientation.signs 16 0x72857532713272857532728575327285752172857283b263b162613251322130) = box12112_22_gram613_run0 :=
  box12112_22_gram613_run0_eq

private def box12112_22_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram613_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram613_left : Option (Grid 12) := box12112_22_gram613_leftRows.map Grid.ofRows
private theorem box12112_22_gram613_left_eq : splitChild? row12112Orientation.signs box12112_22_gram613_run0 0 0 3 6 (30273693016142) false = box12112_22_gram613_left := by decide +kernel

private def box12112_22_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram613_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram613_right : Option (Grid 12) := box12112_22_gram613_rightRows.map Grid.ofRows
private theorem box12112_22_gram613_right_eq : splitChild? row12112Orientation.signs box12112_22_gram613_run0 0 0 3 6 (30273693016142) true = box12112_22_gram613_right := by decide +kernel

private def box12112_22_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram613_left.bind (run row12112Orientation.signs 20 0xb563b372b263b372b263b372b263b372b263b063b3729362a05250329271b2635063b37265326032))).map Grid.toRows)
private def box12112_22_gram614_run0 : Option (Grid 12) := box12112_22_gram614_run0Rows.map Grid.ofRows
private theorem box12112_22_gram614_run0_eq : (box12112_22_gram613_left.bind (run row12112Orientation.signs 20 0xb563b372b263b372b263b372b263b372b263b063b3729362a05250329271b2635063b37265326032)) = box12112_22_gram614_run0 := by decide +kernel

private theorem box12112_22_gram614_run : box12112_22_gram613_left.bind (run row12112Orientation.signs 20 0xb563b372b263b372b263b372b263b372b263b063b3729362a05250329271b2635063b37265326032) = box12112_22_gram614_run0 :=
  box12112_22_gram614_run0_eq

private def box12112_22_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram614_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram614_left : Option (Grid 12) := box12112_22_gram614_leftRows.map Grid.ofRows
private theorem box12112_22_gram614_left_eq : splitChild? row12112Orientation.signs box12112_22_gram614_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram614_left := by decide +kernel

private def box12112_22_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram614_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram614_right : Option (Grid 12) := box12112_22_gram614_rightRows.map Grid.ofRows
private theorem box12112_22_gram614_right_eq : splitChild? row12112Orientation.signs box12112_22_gram614_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram614_right := by decide +kernel

private def box12112_22_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram614_left.bind (run row12112Orientation.signs 18 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a194918350828052b832b1328132b032))).map Grid.toRows)
private def box12112_22_gram615_run0 : Option (Grid 12) := box12112_22_gram615_run0Rows.map Grid.ofRows
private theorem box12112_22_gram615_run0_eq : (box12112_22_gram614_left.bind (run row12112Orientation.signs 18 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a194918350828052b832b1328132b032)) = box12112_22_gram615_run0 := by decide +kernel

private theorem box12112_22_gram615_run : box12112_22_gram614_left.bind (run row12112Orientation.signs 18 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a194918350828052b832b1328132b032) = box12112_22_gram615_run0 :=
  box12112_22_gram615_run0_eq

def box12112_22_gram615 : Tree 12 := .close 18 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a194918350828052b832b1328132b032
private theorem box12112_22_gram615_checked : box12112_22_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram614_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram615_run (by decide +kernel)

private def box12112_22_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram614_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b372753272858132))).map Grid.toRows)
private def box12112_22_gram616_run0 : Option (Grid 12) := box12112_22_gram616_run0Rows.map Grid.ofRows
private theorem box12112_22_gram616_run0_eq : (box12112_22_gram614_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b372753272858132)) = box12112_22_gram616_run0 := by decide +kernel

private def box12112_22_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram616_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b563a152b132))).map Grid.toRows)
private def box12112_22_gram616_run32 : Option (Grid 12) := box12112_22_gram616_run32Rows.map Grid.ofRows
private theorem box12112_22_gram616_run32_eq : (box12112_22_gram616_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b563a152b132)) = box12112_22_gram616_run32 := by decide +kernel

private theorem box12112_22_gram616_run : box12112_22_gram614_right.bind (run row12112Orientation.signs 37 0x51bab1a5b563a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b372753272858132) = box12112_22_gram616_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5b563a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b372753272858132 box12112_22_gram616_run0_eq (box12112_22_gram616_run32_eq)

def box12112_22_gram616 : Tree 12 := .close 37 0x51bab1a5b563a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b1327132927172859183b263b372753272858132
private theorem box12112_22_gram616_checked : box12112_22_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram614_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram616_run (by decide +kernel)

def box12112_22_gram614 : Tree 12 := .split 20 0xb563b372b263b372b263b372b263b372b263b063b3729362a05250329271b2635063b37265326032 2 8 (-150992513048509) box12112_22_gram615 box12112_22_gram616
private theorem box12112_22_gram614_checked : box12112_22_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram613_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram614_run box12112_22_gram614_left_eq box12112_22_gram614_right_eq box12112_22_gram615_checked box12112_22_gram616_checked

private def box12112_22_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram613_right.bind (run row12112Orientation.signs 17 0xb372b563b263b372b263b372b263b372b263b372b263b37293629271506365326032))).map Grid.toRows)
private def box12112_22_gram617_run0 : Option (Grid 12) := box12112_22_gram617_run0Rows.map Grid.ofRows
private theorem box12112_22_gram617_run0_eq : (box12112_22_gram613_right.bind (run row12112Orientation.signs 17 0xb372b563b263b372b263b372b263b372b263b372b263b37293629271506365326032)) = box12112_22_gram617_run0 := by decide +kernel

private theorem box12112_22_gram617_run : box12112_22_gram613_right.bind (run row12112Orientation.signs 17 0xb372b563b263b372b263b372b263b372b263b372b263b37293629271506365326032) = box12112_22_gram617_run0 :=
  box12112_22_gram617_run0_eq

private def box12112_22_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram617_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram617_left : Option (Grid 12) := box12112_22_gram617_leftRows.map Grid.ofRows
private theorem box12112_22_gram617_left_eq : splitChild? row12112Orientation.signs box12112_22_gram617_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram617_left := by decide +kernel

private def box12112_22_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram617_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram617_right : Option (Grid 12) := box12112_22_gram617_rightRows.map Grid.ofRows
private theorem box12112_22_gram617_right_eq : splitChild? row12112Orientation.signs box12112_22_gram617_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram617_right := by decide +kernel

private def box12112_22_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram617_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132))).map Grid.toRows)
private def box12112_22_gram618_run0 : Option (Grid 12) := box12112_22_gram618_run0Rows.map Grid.ofRows
private theorem box12112_22_gram618_run0_eq : (box12112_22_gram617_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132)) = box12112_22_gram618_run0 := by decide +kernel

private theorem box12112_22_gram618_run : box12112_22_gram617_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132) = box12112_22_gram618_run0 :=
  box12112_22_gram618_run0_eq

def box12112_22_gram618 : Tree 12 := .close 7 0x805151bab1a5a1949183b1328132
private theorem box12112_22_gram618_checked : box12112_22_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram617_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram618_run (by decide +kernel)

private def box12112_22_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram617_right.bind (run row12112Orientation.signs 5 0xb263b063b37272855082))).map Grid.toRows)
private def box12112_22_gram619_run0 : Option (Grid 12) := box12112_22_gram619_run0Rows.map Grid.ofRows
private theorem box12112_22_gram619_run0_eq : (box12112_22_gram617_right.bind (run row12112Orientation.signs 5 0xb263b063b37272855082)) = box12112_22_gram619_run0 := by decide +kernel

private theorem box12112_22_gram619_run : box12112_22_gram617_right.bind (run row12112Orientation.signs 5 0xb263b063b37272855082) = box12112_22_gram619_run0 :=
  box12112_22_gram619_run0_eq

private def box12112_22_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram619_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram619_left : Option (Grid 12) := box12112_22_gram619_leftRows.map Grid.ofRows
private theorem box12112_22_gram619_left_eq : splitChild? row12112Orientation.signs box12112_22_gram619_run0 0 0 2 3 (45106509053039) false = box12112_22_gram619_left := by decide +kernel

private def box12112_22_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram619_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram619_right : Option (Grid 12) := box12112_22_gram619_rightRows.map Grid.ofRows
private theorem box12112_22_gram619_right_eq : splitChild? row12112Orientation.signs box12112_22_gram619_run0 0 0 2 3 (45106509053039) true = box12112_22_gram619_right := by decide +kernel

private def box12112_22_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram619_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_22_gram620_run0 : Option (Grid 12) := box12112_22_gram620_run0Rows.map Grid.ofRows
private theorem box12112_22_gram620_run0_eq : (box12112_22_gram619_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130)) = box12112_22_gram620_run0 := by decide +kernel

private theorem box12112_22_gram620_run : box12112_22_gram619_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130) = box12112_22_gram620_run0 :=
  box12112_22_gram620_run0_eq

def box12112_22_gram620 : Tree 12 := .close 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130
private theorem box12112_22_gram620_checked : box12112_22_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram620_run (by decide +kernel)

private def box12112_22_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram619_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_22_gram621_run0 : Option (Grid 12) := box12112_22_gram621_run0Rows.map Grid.ofRows
private theorem box12112_22_gram621_run0_eq : (box12112_22_gram619_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_22_gram621_run0 := by decide +kernel

private theorem box12112_22_gram621_run : box12112_22_gram619_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_22_gram621_run0 :=
  box12112_22_gram621_run0_eq

def box12112_22_gram621 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_22_gram621_checked : box12112_22_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram619_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram621_run (by decide +kernel)

def box12112_22_gram619 : Tree 12 := .split 5 0xb263b063b37272855082 2 3 (45106509053039) box12112_22_gram620 box12112_22_gram621
private theorem box12112_22_gram619_checked : box12112_22_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram617_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram619_run box12112_22_gram619_left_eq box12112_22_gram619_right_eq box12112_22_gram620_checked box12112_22_gram621_checked

def box12112_22_gram617 : Tree 12 := .split 17 0xb372b563b263b372b263b372b263b372b263b372b263b37293629271506365326032 2 8 (-150992513048509) box12112_22_gram618 box12112_22_gram619
private theorem box12112_22_gram617_checked : box12112_22_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram613_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram617_run box12112_22_gram617_left_eq box12112_22_gram617_right_eq box12112_22_gram618_checked box12112_22_gram619_checked

def box12112_22_gram613 : Tree 12 := .split 16 0x72857532713272857532728575327285752172857283b263b162613251322130 3 6 (30273693016142) box12112_22_gram614 box12112_22_gram617
private theorem box12112_22_gram613_checked : box12112_22_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram601_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram613_run box12112_22_gram613_left_eq box12112_22_gram613_right_eq box12112_22_gram614_checked box12112_22_gram617_checked

def box12112_22_gram601 : Tree 12 := .split 0 0x0 2 3 (38569662837059) box12112_22_gram602 box12112_22_gram613
private theorem box12112_22_gram601_checked : box12112_22_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram600_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram601_run box12112_22_gram601_left_eq box12112_22_gram601_right_eq box12112_22_gram602_checked box12112_22_gram613_checked

private def box12112_22_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram600_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_22_gram622_run0 : Option (Grid 12) := box12112_22_gram622_run0Rows.map Grid.ofRows
private theorem box12112_22_gram622_run0_eq : (box12112_22_gram600_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_22_gram622_run0 := by decide +kernel

private theorem box12112_22_gram622_run : box12112_22_gram600_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_22_gram622_run0 :=
  box12112_22_gram622_run0_eq

private def box12112_22_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram622_run0 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram622_left : Option (Grid 12) := box12112_22_gram622_leftRows.map Grid.ofRows
private theorem box12112_22_gram622_left_eq : splitChild? row12112Orientation.signs box12112_22_gram622_run0 0 0 2 3 (38569662837059) false = box12112_22_gram622_left := by decide +kernel

private def box12112_22_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram622_run0 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram622_right : Option (Grid 12) := box12112_22_gram622_rightRows.map Grid.ofRows
private theorem box12112_22_gram622_right_eq : splitChild? row12112Orientation.signs box12112_22_gram622_run0 0 0 2 3 (38569662837059) true = box12112_22_gram622_right := by decide +kernel

private def box12112_22_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram622_left.bind (run row12112Orientation.signs 32 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186a8b5a3b5b873b56343b2b372b832a63242514051a3b754969586a7b5b563b263b3727532653281325132503242105386b1657283b26381635163863261322130))).map Grid.toRows)
private def box12112_22_gram623_run0 : Option (Grid 12) := box12112_22_gram623_run0Rows.map Grid.ofRows
private theorem box12112_22_gram623_run0_eq : (box12112_22_gram622_left.bind (run row12112Orientation.signs 32 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186a8b5a3b5b873b56343b2b372b832a63242514051a3b754969586a7b5b563b263b3727532653281325132503242105386b1657283b26381635163863261322130)) = box12112_22_gram623_run0 := by decide +kernel

private def box12112_22_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram623_run0.bind (run row12112Orientation.signs 14 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186))).map Grid.toRows)
private def box12112_22_gram623_run32 : Option (Grid 12) := box12112_22_gram623_run32Rows.map Grid.ofRows
private theorem box12112_22_gram623_run32_eq : (box12112_22_gram623_run0.bind (run row12112Orientation.signs 14 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186)) = box12112_22_gram623_run32 := by decide +kernel

private theorem box12112_22_gram623_run : box12112_22_gram622_left.bind (run row12112Orientation.signs 46 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186a8b5a3b5b873b56343b2b372b832a63242514051a3b754969586a7b5b563b263b3727532653281325132503242105386b1657283b26381635163863261322130) = box12112_22_gram623_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186a8b5a3b5b873b56343b2b372b832a63242514051a3b754969586a7b5b563b263b3727532653281325132503242105386b1657283b26381635163863261322130 box12112_22_gram623_run0_eq (box12112_22_gram623_run32_eq)

def box12112_22_gram623 : Tree 12 := .close 46 0xb1a881a6a186a865b1a4a6b3b432b132a132a34142314310b387a186a8b5a3b5b873b56343b2b372b832a63242514051a3b754969586a7b5b563b263b3727532653281325132503242105386b1657283b26381635163863261322130
private theorem box12112_22_gram623_checked : box12112_22_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram623_run (by decide +kernel)

private def box12112_22_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram622_right.bind (run row12112Orientation.signs 6 0x7683b1628652653261322130))).map Grid.toRows)
private def box12112_22_gram624_run0 : Option (Grid 12) := box12112_22_gram624_run0Rows.map Grid.ofRows
private theorem box12112_22_gram624_run0_eq : (box12112_22_gram622_right.bind (run row12112Orientation.signs 6 0x7683b1628652653261322130)) = box12112_22_gram624_run0 := by decide +kernel

private theorem box12112_22_gram624_run : box12112_22_gram622_right.bind (run row12112Orientation.signs 6 0x7683b1628652653261322130) = box12112_22_gram624_run0 :=
  box12112_22_gram624_run0_eq

private def box12112_22_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram624_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram624_left : Option (Grid 12) := box12112_22_gram624_leftRows.map Grid.ofRows
private theorem box12112_22_gram624_left_eq : splitChild? row12112Orientation.signs box12112_22_gram624_run0 0 0 3 6 (30273693016142) false = box12112_22_gram624_left := by decide +kernel

private def box12112_22_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram624_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram624_right : Option (Grid 12) := box12112_22_gram624_rightRows.map Grid.ofRows
private theorem box12112_22_gram624_right_eq : splitChild? row12112Orientation.signs box12112_22_gram624_run0 0 0 3 6 (30273693016142) true = box12112_22_gram624_right := by decide +kernel

private def box12112_22_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram624_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5b563b372a1526532b132a2b1b321b1a5b563b2637263b372a152b1325132a2b85386a8b576b3b873b863b563b263b372b263b372653253867283b26372638632))).map Grid.toRows)
private def box12112_22_gram625_run0 : Option (Grid 12) := box12112_22_gram625_run0Rows.map Grid.ofRows
private theorem box12112_22_gram625_run0_eq : (box12112_22_gram624_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5b563b372a1526532b132a2b1b321b1a5b563b2637263b372a152b1325132a2b85386a8b576b3b873b863b563b263b372b263b372653253867283b26372638632)) = box12112_22_gram625_run0 := by decide +kernel

private def box12112_22_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram625_run0.bind (run row12112Orientation.signs 3 0x51baa1b5b1a5))).map Grid.toRows)
private def box12112_22_gram625_run32 : Option (Grid 12) := box12112_22_gram625_run32Rows.map Grid.ofRows
private theorem box12112_22_gram625_run32_eq : (box12112_22_gram625_run0.bind (run row12112Orientation.signs 3 0x51baa1b5b1a5)) = box12112_22_gram625_run32 := by decide +kernel

private theorem box12112_22_gram625_run : box12112_22_gram624_left.bind (run row12112Orientation.signs 35 0x51baa1b5b1a5b563b372a1526532b132a2b1b321b1a5b563b2637263b372a152b1325132a2b85386a8b576b3b873b863b563b263b372b263b372653253867283b26372638632) = box12112_22_gram625_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa1b5b1a5b563b372a1526532b132a2b1b321b1a5b563b2637263b372a152b1325132a2b85386a8b576b3b873b863b563b263b372b263b372653253867283b26372638632 box12112_22_gram625_run0_eq (box12112_22_gram625_run32_eq)

def box12112_22_gram625 : Tree 12 := .close 35 0x51baa1b5b1a5b563b372a1526532b132a2b1b321b1a5b563b2637263b372a152b1325132a2b85386a8b576b3b873b863b563b263b372b263b372653253867283b26372638632
private theorem box12112_22_gram625_checked : box12112_22_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram624_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram625_run (by decide +kernel)

private def box12112_22_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram624_right.bind (run row12112Orientation.signs 27 0x51baa1b5b1a5b563b372a1526532b1325132a2b8a8b5a285b873b863b563b263b3725386b263b3727283b26372638632768386526532))).map Grid.toRows)
private def box12112_22_gram626_run0 : Option (Grid 12) := box12112_22_gram626_run0Rows.map Grid.ofRows
private theorem box12112_22_gram626_run0_eq : (box12112_22_gram624_right.bind (run row12112Orientation.signs 27 0x51baa1b5b1a5b563b372a1526532b1325132a2b8a8b5a285b873b863b563b263b3725386b263b3727283b26372638632768386526532)) = box12112_22_gram626_run0 := by decide +kernel

private theorem box12112_22_gram626_run : box12112_22_gram624_right.bind (run row12112Orientation.signs 27 0x51baa1b5b1a5b563b372a1526532b1325132a2b8a8b5a285b873b863b563b263b3725386b263b3727283b26372638632768386526532) = box12112_22_gram626_run0 :=
  box12112_22_gram626_run0_eq

def box12112_22_gram626 : Tree 12 := .close 27 0x51baa1b5b1a5b563b372a1526532b1325132a2b8a8b5a285b873b863b563b263b3725386b263b3727283b26372638632768386526532
private theorem box12112_22_gram626_checked : box12112_22_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram624_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram626_run (by decide +kernel)

def box12112_22_gram624 : Tree 12 := .split 6 0x7683b1628652653261322130 3 6 (30273693016142) box12112_22_gram625 box12112_22_gram626
private theorem box12112_22_gram624_checked : box12112_22_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram622_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram624_run box12112_22_gram624_left_eq box12112_22_gram624_right_eq box12112_22_gram625_checked box12112_22_gram626_checked

def box12112_22_gram622 : Tree 12 := .split 2 0x72858652 2 3 (38569662837059) box12112_22_gram623 box12112_22_gram624
private theorem box12112_22_gram622_checked : box12112_22_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram600_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram622_run box12112_22_gram622_left_eq box12112_22_gram622_right_eq box12112_22_gram623_checked box12112_22_gram624_checked

def box12112_22_gram600 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-139583736444562) box12112_22_gram601 box12112_22_gram622
theorem box12112_22_gram600_checked : box12112_22_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram599_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram600_run box12112_22_gram600_left_eq box12112_22_gram600_right_eq box12112_22_gram601_checked box12112_22_gram622_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
