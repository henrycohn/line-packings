module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram602_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_16_gram603_run0 : Option (Grid 12) := box12112_16_gram603_run0Rows.map Grid.ofRows
private theorem box12112_16_gram603_run0_eq : (box12112_16_gram602_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_16_gram603_run0 := by decide +kernel

private theorem box12112_16_gram603_run : box12112_16_gram602_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_16_gram603_run0 :=
  box12112_16_gram603_run0_eq

private def box12112_16_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram603_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram603_left : Option (Grid 12) := box12112_16_gram603_leftRows.map Grid.ofRows
private theorem box12112_16_gram603_left_eq : splitChild? row12112Orientation.signs box12112_16_gram603_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram603_left := by decide +kernel

private def box12112_16_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram603_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram603_right : Option (Grid 12) := box12112_16_gram603_rightRows.map Grid.ofRows
private theorem box12112_16_gram603_right_eq : splitChild? row12112Orientation.signs box12112_16_gram603_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram603_right := by decide +kernel

private theorem box12112_16_gram604_run : box12112_16_gram603_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram603_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram603_left

private def box12112_16_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram603_left 0 0 2 3 (54754719359676) false).map Grid.toRows)
private def box12112_16_gram604_left : Option (Grid 12) := box12112_16_gram604_leftRows.map Grid.ofRows
private theorem box12112_16_gram604_left_eq : splitChild? row12112Orientation.signs box12112_16_gram603_left 0 0 2 3 (54754719359676) false = box12112_16_gram604_left := by decide +kernel

private def box12112_16_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram603_left 0 0 2 3 (54754719359676) true).map Grid.toRows)
private def box12112_16_gram604_right : Option (Grid 12) := box12112_16_gram604_rightRows.map Grid.ofRows
private theorem box12112_16_gram604_right_eq : splitChild? row12112Orientation.signs box12112_16_gram603_left 0 0 2 3 (54754719359676) true = box12112_16_gram604_right := by decide +kernel

private def box12112_16_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram604_left.bind (run row12112Orientation.signs 4 0x7683865265322130))).map Grid.toRows)
private def box12112_16_gram605_run0 : Option (Grid 12) := box12112_16_gram605_run0Rows.map Grid.ofRows
private theorem box12112_16_gram605_run0_eq : (box12112_16_gram604_left.bind (run row12112Orientation.signs 4 0x7683865265322130)) = box12112_16_gram605_run0 := by decide +kernel

private theorem box12112_16_gram605_run : box12112_16_gram604_left.bind (run row12112Orientation.signs 4 0x7683865265322130) = box12112_16_gram605_run0 :=
  box12112_16_gram605_run0_eq

private def box12112_16_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram605_run0 0 0 3 6 (39803604224388) false).map Grid.toRows)
private def box12112_16_gram605_left : Option (Grid 12) := box12112_16_gram605_leftRows.map Grid.ofRows
private theorem box12112_16_gram605_left_eq : splitChild? row12112Orientation.signs box12112_16_gram605_run0 0 0 3 6 (39803604224388) false = box12112_16_gram605_left := by decide +kernel

private def box12112_16_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram605_run0 0 0 3 6 (39803604224388) true).map Grid.toRows)
private def box12112_16_gram605_right : Option (Grid 12) := box12112_16_gram605_rightRows.map Grid.ofRows
private theorem box12112_16_gram605_right_eq : splitChild? row12112Orientation.signs box12112_16_gram605_run0 0 0 3 6 (39803604224388) true = box12112_16_gram605_right := by decide +kernel

private def box12112_16_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram605_left.bind (run row12112Orientation.signs 24 0xb1a5a194b56391826532b13281325132b130213053863286b376b2767683728382637263b06363826082516286326132))).map Grid.toRows)
private def box12112_16_gram606_run0 : Option (Grid 12) := box12112_16_gram606_run0Rows.map Grid.ofRows
private theorem box12112_16_gram606_run0_eq : (box12112_16_gram605_left.bind (run row12112Orientation.signs 24 0xb1a5a194b56391826532b13281325132b130213053863286b376b2767683728382637263b06363826082516286326132)) = box12112_16_gram606_run0 := by decide +kernel

private theorem box12112_16_gram606_run : box12112_16_gram605_left.bind (run row12112Orientation.signs 24 0xb1a5a194b56391826532b13281325132b130213053863286b376b2767683728382637263b06363826082516286326132) = box12112_16_gram606_run0 :=
  box12112_16_gram606_run0_eq

def box12112_16_gram606 : Tree 12 := .close 24 0xb1a5a194b56391826532b13281325132b130213053863286b376b2767683728382637263b06363826082516286326132
private theorem box12112_16_gram606_checked : box12112_16_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram605_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram606_run (by decide +kernel)

private def box12112_16_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram605_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_16_gram607_run0 : Option (Grid 12) := box12112_16_gram607_run0Rows.map Grid.ofRows
private theorem box12112_16_gram607_run0_eq : (box12112_16_gram605_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_16_gram607_run0 := by decide +kernel

private theorem box12112_16_gram607_run : box12112_16_gram605_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_16_gram607_run0 :=
  box12112_16_gram607_run0_eq

def box12112_16_gram607 : Tree 12 := .close 3 0x865286326532
private theorem box12112_16_gram607_checked : box12112_16_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram605_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram607_run (by decide +kernel)

def box12112_16_gram605 : Tree 12 := .split 4 0x7683865265322130 3 6 (39803604224388) box12112_16_gram606 box12112_16_gram607
private theorem box12112_16_gram605_checked : box12112_16_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram604_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram605_run box12112_16_gram605_left_eq box12112_16_gram605_right_eq box12112_16_gram606_checked box12112_16_gram607_checked

private def box12112_16_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram604_right.bind (run row12112Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12112_16_gram608_run0 : Option (Grid 12) := box12112_16_gram608_run0Rows.map Grid.ofRows
private theorem box12112_16_gram608_run0_eq : (box12112_16_gram604_right.bind (run row12112Orientation.signs 2 0x65322130)) = box12112_16_gram608_run0 := by decide +kernel

private theorem box12112_16_gram608_run : box12112_16_gram604_right.bind (run row12112Orientation.signs 2 0x65322130) = box12112_16_gram608_run0 :=
  box12112_16_gram608_run0_eq

private def box12112_16_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram608_run0 0 0 3 6 (39803604224388) false).map Grid.toRows)
private def box12112_16_gram608_left : Option (Grid 12) := box12112_16_gram608_leftRows.map Grid.ofRows
private theorem box12112_16_gram608_left_eq : splitChild? row12112Orientation.signs box12112_16_gram608_run0 0 0 3 6 (39803604224388) false = box12112_16_gram608_left := by decide +kernel

private def box12112_16_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram608_run0 0 0 3 6 (39803604224388) true).map Grid.toRows)
private def box12112_16_gram608_right : Option (Grid 12) := box12112_16_gram608_rightRows.map Grid.ofRows
private theorem box12112_16_gram608_right_eq : splitChild? row12112Orientation.signs box12112_16_gram608_run0 0 0 3 6 (39803604224388) true = box12112_16_gram608_right := by decide +kernel

private def box12112_16_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram608_left.bind (run row12112Orientation.signs 5 0xb2635063516261326032))).map Grid.toRows)
private def box12112_16_gram609_run0 : Option (Grid 12) := box12112_16_gram609_run0Rows.map Grid.ofRows
private theorem box12112_16_gram609_run0_eq : (box12112_16_gram608_left.bind (run row12112Orientation.signs 5 0xb2635063516261326032)) = box12112_16_gram609_run0 := by decide +kernel

private theorem box12112_16_gram609_run : box12112_16_gram608_left.bind (run row12112Orientation.signs 5 0xb2635063516261326032) = box12112_16_gram609_run0 :=
  box12112_16_gram609_run0_eq

private def box12112_16_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram609_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram609_left : Option (Grid 12) := box12112_16_gram609_leftRows.map Grid.ofRows
private theorem box12112_16_gram609_left_eq : splitChild? row12112Orientation.signs box12112_16_gram609_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram609_left := by decide +kernel

private def box12112_16_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram609_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram609_right : Option (Grid 12) := box12112_16_gram609_rightRows.map Grid.ofRows
private theorem box12112_16_gram609_right_eq : splitChild? row12112Orientation.signs box12112_16_gram609_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram609_right := by decide +kernel

private theorem box12112_16_gram610_run : box12112_16_gram609_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram609_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram609_left

private def box12112_16_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram609_left 0 0 2 3 (71016561840468) false).map Grid.toRows)
private def box12112_16_gram610_left : Option (Grid 12) := box12112_16_gram610_leftRows.map Grid.ofRows
private theorem box12112_16_gram610_left_eq : splitChild? row12112Orientation.signs box12112_16_gram609_left 0 0 2 3 (71016561840468) false = box12112_16_gram610_left := by decide +kernel

private def box12112_16_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram609_left 0 0 2 3 (71016561840468) true).map Grid.toRows)
private def box12112_16_gram610_right : Option (Grid 12) := box12112_16_gram610_rightRows.map Grid.ofRows
private theorem box12112_16_gram610_right_eq : splitChild? row12112Orientation.signs box12112_16_gram609_left 0 0 2 3 (71016561840468) true = box12112_16_gram610_right := by decide +kernel

private def box12112_16_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram610_left.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b387b873b863b263b372b263b372936253869286b27676837283726386327683b162865265322130))).map Grid.toRows)
private def box12112_16_gram611_run0 : Option (Grid 12) := box12112_16_gram611_run0Rows.map Grid.ofRows
private theorem box12112_16_gram611_run0_eq : (box12112_16_gram610_left.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b387b873b863b263b372b263b372936253869286b27676837283726386327683b162865265322130)) = box12112_16_gram611_run0 := by decide +kernel

private def box12112_16_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram611_run0.bind (run row12112Orientation.signs 17 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386))).map Grid.toRows)
private def box12112_16_gram611_run32 : Option (Grid 12) := box12112_16_gram611_run32Rows.map Grid.ofRows
private theorem box12112_16_gram611_run32_eq : (box12112_16_gram611_run0.bind (run row12112Orientation.signs 17 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386)) = box12112_16_gram611_run32 := by decide +kernel

private theorem box12112_16_gram611_run : box12112_16_gram610_left.bind (run row12112Orientation.signs 49 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b387b873b863b263b372b263b372936253869286b27676837283726386327683b162865265322130) = box12112_16_gram611_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b387b873b863b263b372b263b372936253869286b27676837283726386327683b162865265322130 box12112_16_gram611_run0_eq (box12112_16_gram611_run32_eq)

def box12112_16_gram611 : Tree 12 := .close 49 0xb1a5a19491838152b13251bab387b1a5b873b563a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b387b873b863b263b372b263b372936253869286b27676837283726386327683b162865265322130
private theorem box12112_16_gram611_checked : box12112_16_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram610_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram611_run (by decide +kernel)

private def box12112_16_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram610_right.bind (run row12112Orientation.signs 8 0x92717283b16286528132513272302130))).map Grid.toRows)
private def box12112_16_gram612_run0 : Option (Grid 12) := box12112_16_gram612_run0Rows.map Grid.ofRows
private theorem box12112_16_gram612_run0_eq : (box12112_16_gram610_right.bind (run row12112Orientation.signs 8 0x92717283b16286528132513272302130)) = box12112_16_gram612_run0 := by decide +kernel

private theorem box12112_16_gram612_run : box12112_16_gram610_right.bind (run row12112Orientation.signs 8 0x92717283b16286528132513272302130) = box12112_16_gram612_run0 :=
  box12112_16_gram612_run0_eq

private def box12112_16_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram612_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram612_left : Option (Grid 12) := box12112_16_gram612_leftRows.map Grid.ofRows
private theorem box12112_16_gram612_left_eq : splitChild? row12112Orientation.signs box12112_16_gram612_run0 0 0 3 6 (27866141072741) false = box12112_16_gram612_left := by decide +kernel

private def box12112_16_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram612_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram612_right : Option (Grid 12) := box12112_16_gram612_rightRows.map Grid.ofRows
private theorem box12112_16_gram612_right_eq : splitChild? row12112Orientation.signs box12112_16_gram612_run0 0 0 3 6 (27866141072741) true = box12112_16_gram612_right := by decide +kernel

private def box12112_16_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram612_left.bind (run row12112Orientation.signs 11 0x72637683869090719183706393627683b26390626032))).map Grid.toRows)
private def box12112_16_gram613_run0 : Option (Grid 12) := box12112_16_gram613_run0Rows.map Grid.ofRows
private theorem box12112_16_gram613_run0_eq : (box12112_16_gram612_left.bind (run row12112Orientation.signs 11 0x72637683869090719183706393627683b26390626032)) = box12112_16_gram613_run0 := by decide +kernel

private theorem box12112_16_gram613_run : box12112_16_gram612_left.bind (run row12112Orientation.signs 11 0x72637683869090719183706393627683b26390626032) = box12112_16_gram613_run0 :=
  box12112_16_gram613_run0_eq

private def box12112_16_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram613_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram613_left : Option (Grid 12) := box12112_16_gram613_leftRows.map Grid.ofRows
private theorem box12112_16_gram613_left_eq : splitChild? row12112Orientation.signs box12112_16_gram613_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram613_left := by decide +kernel

private def box12112_16_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram613_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram613_right : Option (Grid 12) := box12112_16_gram613_rightRows.map Grid.ofRows
private theorem box12112_16_gram613_right_eq : splitChild? row12112Orientation.signs box12112_16_gram613_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram613_right := by decide +kernel

private def box12112_16_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram613_left.bind (run row12112Orientation.signs 1 0x8152))).map Grid.toRows)
private def box12112_16_gram614_run0 : Option (Grid 12) := box12112_16_gram614_run0Rows.map Grid.ofRows
private theorem box12112_16_gram614_run0_eq : (box12112_16_gram613_left.bind (run row12112Orientation.signs 1 0x8152)) = box12112_16_gram614_run0 := by decide +kernel

private theorem box12112_16_gram614_run : box12112_16_gram613_left.bind (run row12112Orientation.signs 1 0x8152) = box12112_16_gram614_run0 :=
  box12112_16_gram614_run0_eq

private def box12112_16_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram614_run0 0 0 2 3 (79147483080864) false).map Grid.toRows)
private def box12112_16_gram614_left : Option (Grid 12) := box12112_16_gram614_leftRows.map Grid.ofRows
private theorem box12112_16_gram614_left_eq : splitChild? row12112Orientation.signs box12112_16_gram614_run0 0 0 2 3 (79147483080864) false = box12112_16_gram614_left := by decide +kernel

private def box12112_16_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram614_run0 0 0 2 3 (79147483080864) true).map Grid.toRows)
private def box12112_16_gram614_right : Option (Grid 12) := box12112_16_gram614_rightRows.map Grid.ofRows
private theorem box12112_16_gram614_right_eq : splitChild? row12112Orientation.signs box12112_16_gram614_run0 0 0 2 3 (79147483080864) true = box12112_16_gram614_right := by decide +kernel

private def box12112_16_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram614_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a19472837183b26353829182518281322130))).map Grid.toRows)
private def box12112_16_gram615_run0 : Option (Grid 12) := box12112_16_gram615_run0Rows.map Grid.ofRows
private theorem box12112_16_gram615_run0_eq : (box12112_16_gram614_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a19472837183b26353829182518281322130)) = box12112_16_gram615_run0 := by decide +kernel

private theorem box12112_16_gram615_run : box12112_16_gram614_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a19472837183b26353829182518281322130) = box12112_16_gram615_run0 :=
  box12112_16_gram615_run0_eq

def box12112_16_gram615 : Tree 12 := .close 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a19472837183b26353829182518281322130
private theorem box12112_16_gram615_checked : box12112_16_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram614_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram615_run (by decide +kernel)

private def box12112_16_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram614_right.bind (run row12112Orientation.signs 29 0x42b3b2634263b37243216430423042107283b2637263406340314321b37676838632439186904210918342539362906281528132603292712130))).map Grid.toRows)
private def box12112_16_gram616_run0 : Option (Grid 12) := box12112_16_gram616_run0Rows.map Grid.ofRows
private theorem box12112_16_gram616_run0_eq : (box12112_16_gram614_right.bind (run row12112Orientation.signs 29 0x42b3b2634263b37243216430423042107283b2637263406340314321b37676838632439186904210918342539362906281528132603292712130)) = box12112_16_gram616_run0 := by decide +kernel

private theorem box12112_16_gram616_run : box12112_16_gram614_right.bind (run row12112Orientation.signs 29 0x42b3b2634263b37243216430423042107283b2637263406340314321b37676838632439186904210918342539362906281528132603292712130) = box12112_16_gram616_run0 :=
  box12112_16_gram616_run0_eq

def box12112_16_gram616 : Tree 12 := .close 29 0x42b3b2634263b37243216430423042107283b2637263406340314321b37676838632439186904210918342539362906281528132603292712130
private theorem box12112_16_gram616_checked : box12112_16_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram614_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram616_run (by decide +kernel)

def box12112_16_gram614 : Tree 12 := .split 1 0x8152 2 3 (79147483080864) box12112_16_gram615 box12112_16_gram616
private theorem box12112_16_gram614_checked : box12112_16_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram613_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram614_run box12112_16_gram614_left_eq box12112_16_gram614_right_eq box12112_16_gram615_checked box12112_16_gram616_checked

private def box12112_16_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram613_right.bind (run row12112Orientation.signs 25 0xb28686b3b873b273b372b821b321b1a5b563b263b372b172a194b263658291825182b3728632653281327283538286528152))).map Grid.toRows)
private def box12112_16_gram617_run0 : Option (Grid 12) := box12112_16_gram617_run0Rows.map Grid.ofRows
private theorem box12112_16_gram617_run0_eq : (box12112_16_gram613_right.bind (run row12112Orientation.signs 25 0xb28686b3b873b273b372b821b321b1a5b563b263b372b172a194b263658291825182b3728632653281327283538286528152)) = box12112_16_gram617_run0 := by decide +kernel

private theorem box12112_16_gram617_run : box12112_16_gram613_right.bind (run row12112Orientation.signs 25 0xb28686b3b873b273b372b821b321b1a5b563b263b372b172a194b263658291825182b3728632653281327283538286528152) = box12112_16_gram617_run0 :=
  box12112_16_gram617_run0_eq

def box12112_16_gram617 : Tree 12 := .close 25 0xb28686b3b873b273b372b821b321b1a5b563b263b372b172a194b263658291825182b3728632653281327283538286528152
private theorem box12112_16_gram617_checked : box12112_16_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram613_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram617_run (by decide +kernel)

def box12112_16_gram613 : Tree 12 := .split 11 0x72637683869090719183706393627683b26390626032 2 8 (-103035995500933) box12112_16_gram614 box12112_16_gram617
private theorem box12112_16_gram613_checked : box12112_16_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram612_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram613_run box12112_16_gram613_left_eq box12112_16_gram613_right_eq box12112_16_gram614_checked box12112_16_gram617_checked

private def box12112_16_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram612_right.bind (run row12112Orientation.signs 6 0x706393627683906265326032))).map Grid.toRows)
private def box12112_16_gram618_run0 : Option (Grid 12) := box12112_16_gram618_run0Rows.map Grid.ofRows
private theorem box12112_16_gram618_run0_eq : (box12112_16_gram612_right.bind (run row12112Orientation.signs 6 0x706393627683906265326032)) = box12112_16_gram618_run0 := by decide +kernel

private theorem box12112_16_gram618_run : box12112_16_gram612_right.bind (run row12112Orientation.signs 6 0x706393627683906265326032) = box12112_16_gram618_run0 :=
  box12112_16_gram618_run0_eq

private def box12112_16_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram618_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram618_left : Option (Grid 12) := box12112_16_gram618_leftRows.map Grid.ofRows
private theorem box12112_16_gram618_left_eq : splitChild? row12112Orientation.signs box12112_16_gram618_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram618_left := by decide +kernel

private def box12112_16_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram618_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram618_right : Option (Grid 12) := box12112_16_gram618_rightRows.map Grid.ofRows
private theorem box12112_16_gram618_right_eq : splitChild? row12112Orientation.signs box12112_16_gram618_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram618_right := by decide +kernel

private def box12112_16_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram618_left.bind (run row12112Orientation.signs 5 0x86909071918381528132))).map Grid.toRows)
private def box12112_16_gram619_run0 : Option (Grid 12) := box12112_16_gram619_run0Rows.map Grid.ofRows
private theorem box12112_16_gram619_run0_eq : (box12112_16_gram618_left.bind (run row12112Orientation.signs 5 0x86909071918381528132)) = box12112_16_gram619_run0 := by decide +kernel

private theorem box12112_16_gram619_run : box12112_16_gram618_left.bind (run row12112Orientation.signs 5 0x86909071918381528132) = box12112_16_gram619_run0 :=
  box12112_16_gram619_run0_eq

private def box12112_16_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram619_run0 0 0 2 3 (79147483080864) false).map Grid.toRows)
private def box12112_16_gram619_left : Option (Grid 12) := box12112_16_gram619_leftRows.map Grid.ofRows
private theorem box12112_16_gram619_left_eq : splitChild? row12112Orientation.signs box12112_16_gram619_run0 0 0 2 3 (79147483080864) false = box12112_16_gram619_left := by decide +kernel

private def box12112_16_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram619_run0 0 0 2 3 (79147483080864) true).map Grid.toRows)
private def box12112_16_gram619_right : Option (Grid 12) := box12112_16_gram619_rightRows.map Grid.ofRows
private theorem box12112_16_gram619_right_eq : splitChild? row12112Orientation.signs box12112_16_gram619_run0 0 0 2 3 (79147483080864) true = box12112_16_gram619_right := by decide +kernel

private def box12112_16_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram619_left.bind (run row12112Orientation.signs 18 0x615464835483845343914381846154619183658253825182936286328132613292712130))).map Grid.toRows)
private def box12112_16_gram620_run0 : Option (Grid 12) := box12112_16_gram620_run0Rows.map Grid.ofRows
private theorem box12112_16_gram620_run0_eq : (box12112_16_gram619_left.bind (run row12112Orientation.signs 18 0x615464835483845343914381846154619183658253825182936286328132613292712130)) = box12112_16_gram620_run0 := by decide +kernel

private theorem box12112_16_gram620_run : box12112_16_gram619_left.bind (run row12112Orientation.signs 18 0x615464835483845343914381846154619183658253825182936286328132613292712130) = box12112_16_gram620_run0 :=
  box12112_16_gram620_run0_eq

def box12112_16_gram620 : Tree 12 := .close 18 0x615464835483845343914381846154619183658253825182936286328132613292712130
private theorem box12112_16_gram620_checked : box12112_16_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram620_run (by decide +kernel)

private def box12112_16_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram619_right.bind (run row12112Orientation.signs 30 0x42b3b2634263b37243216430423042107283b2637263406340314321b376768342538632439154618690421091839362906281326132513260322130))).map Grid.toRows)
private def box12112_16_gram621_run0 : Option (Grid 12) := box12112_16_gram621_run0Rows.map Grid.ofRows
private theorem box12112_16_gram621_run0_eq : (box12112_16_gram619_right.bind (run row12112Orientation.signs 30 0x42b3b2634263b37243216430423042107283b2637263406340314321b376768342538632439154618690421091839362906281326132513260322130)) = box12112_16_gram621_run0 := by decide +kernel

private theorem box12112_16_gram621_run : box12112_16_gram619_right.bind (run row12112Orientation.signs 30 0x42b3b2634263b37243216430423042107283b2637263406340314321b376768342538632439154618690421091839362906281326132513260322130) = box12112_16_gram621_run0 :=
  box12112_16_gram621_run0_eq

def box12112_16_gram621 : Tree 12 := .close 30 0x42b3b2634263b37243216430423042107283b2637263406340314321b376768342538632439154618690421091839362906281326132513260322130
private theorem box12112_16_gram621_checked : box12112_16_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram619_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram621_run (by decide +kernel)

def box12112_16_gram619 : Tree 12 := .split 5 0x86909071918381528132 2 3 (79147483080864) box12112_16_gram620 box12112_16_gram621
private theorem box12112_16_gram619_checked : box12112_16_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram618_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram619_run box12112_16_gram619_left_eq box12112_16_gram619_right_eq box12112_16_gram620_checked box12112_16_gram621_checked

private def box12112_16_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram618_right.bind (run row12112Orientation.signs 23 0xb273b263b372b321b1a5b563b263b372b172b276a194768372839182518286326532813272857563538286528152))).map Grid.toRows)
private def box12112_16_gram622_run0 : Option (Grid 12) := box12112_16_gram622_run0Rows.map Grid.ofRows
private theorem box12112_16_gram622_run0_eq : (box12112_16_gram618_right.bind (run row12112Orientation.signs 23 0xb273b263b372b321b1a5b563b263b372b172b276a194768372839182518286326532813272857563538286528152)) = box12112_16_gram622_run0 := by decide +kernel

private theorem box12112_16_gram622_run : box12112_16_gram618_right.bind (run row12112Orientation.signs 23 0xb273b263b372b321b1a5b563b263b372b172b276a194768372839182518286326532813272857563538286528152) = box12112_16_gram622_run0 :=
  box12112_16_gram622_run0_eq

def box12112_16_gram622 : Tree 12 := .close 23 0xb273b263b372b321b1a5b563b263b372b172b276a194768372839182518286326532813272857563538286528152
private theorem box12112_16_gram622_checked : box12112_16_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram622_run (by decide +kernel)

def box12112_16_gram618 : Tree 12 := .split 6 0x706393627683906265326032 2 8 (-103035995500933) box12112_16_gram619 box12112_16_gram622
private theorem box12112_16_gram618_checked : box12112_16_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram612_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram618_run box12112_16_gram618_left_eq box12112_16_gram618_right_eq box12112_16_gram619_checked box12112_16_gram622_checked

def box12112_16_gram612 : Tree 12 := .split 8 0x92717283b16286528132513272302130 3 6 (27866141072741) box12112_16_gram613 box12112_16_gram618
private theorem box12112_16_gram612_checked : box12112_16_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram612_run box12112_16_gram612_left_eq box12112_16_gram612_right_eq box12112_16_gram613_checked box12112_16_gram618_checked

def box12112_16_gram610 : Tree 12 := .split 0 0x0 2 3 (71016561840468) box12112_16_gram611 box12112_16_gram612
private theorem box12112_16_gram610_checked : box12112_16_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram609_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram610_run box12112_16_gram610_left_eq box12112_16_gram610_right_eq box12112_16_gram611_checked box12112_16_gram612_checked

private def box12112_16_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram609_right.bind (run row12112Orientation.signs 32 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3b873b563b263b832b387b873b263a653b832a3b7b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b37272837263768365828652))).map Grid.toRows)
private def box12112_16_gram623_run0 : Option (Grid 12) := box12112_16_gram623_run0Rows.map Grid.ofRows
private theorem box12112_16_gram623_run0_eq : (box12112_16_gram609_right.bind (run row12112Orientation.signs 32 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3b873b563b263b832b387b873b263a653b832a3b7b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b37272837263768365828652)) = box12112_16_gram623_run0 := by decide +kernel

private def box12112_16_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram623_run0.bind (run row12112Orientation.signs 32 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3))).map Grid.toRows)
private def box12112_16_gram623_run32 : Option (Grid 12) := box12112_16_gram623_run32Rows.map Grid.ofRows
private theorem box12112_16_gram623_run32_eq : (box12112_16_gram623_run0.bind (run row12112Orientation.signs 32 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3)) = box12112_16_gram623_run32 := by decide +kernel

private def box12112_16_gram623_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram623_run32.bind (run row12112Orientation.signs 3 0xa3b8a0b8b387))).map Grid.toRows)
private def box12112_16_gram623_run64 : Option (Grid 12) := box12112_16_gram623_run64Rows.map Grid.ofRows
private theorem box12112_16_gram623_run64_eq : (box12112_16_gram623_run32.bind (run row12112Orientation.signs 3 0xa3b8a0b8b387)) = box12112_16_gram623_run64 := by decide +kernel

private theorem box12112_16_gram623_run : box12112_16_gram609_right.bind (run row12112Orientation.signs 67 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3b873b563b263b832b387b873b263a653b832a3b7b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b37272837263768365828652) = box12112_16_gram623_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3b873b563b263b832b387b873b263a653b832a3b7b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b37272837263768365828652 box12112_16_gram623_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3 box12112_16_gram623_run32_eq (box12112_16_gram623_run64_eq))

private def box12112_16_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram623_run64 0 0 2 3 (73704154241265) false).map Grid.toRows)
private def box12112_16_gram623_left : Option (Grid 12) := box12112_16_gram623_leftRows.map Grid.ofRows
private theorem box12112_16_gram623_left_eq : splitChild? row12112Orientation.signs box12112_16_gram623_run64 0 0 2 3 (73704154241265) false = box12112_16_gram623_left := by decide +kernel

private def box12112_16_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram623_run64 0 0 2 3 (73704154241265) true).map Grid.toRows)
private def box12112_16_gram623_right : Option (Grid 12) := box12112_16_gram623_rightRows.map Grid.ofRows
private theorem box12112_16_gram623_right_eq : splitChild? row12112Orientation.signs box12112_16_gram623_run64 0 0 2 3 (73704154241265) true = box12112_16_gram623_right := by decide +kernel

private def box12112_16_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram623_left.bind (run row12112Orientation.signs 3 0xb86363828632))).map Grid.toRows)
private def box12112_16_gram624_run0 : Option (Grid 12) := box12112_16_gram624_run0Rows.map Grid.ofRows
private theorem box12112_16_gram624_run0_eq : (box12112_16_gram623_left.bind (run row12112Orientation.signs 3 0xb86363828632)) = box12112_16_gram624_run0 := by decide +kernel

private theorem box12112_16_gram624_run : box12112_16_gram623_left.bind (run row12112Orientation.signs 3 0xb86363828632) = box12112_16_gram624_run0 :=
  box12112_16_gram624_run0_eq

def box12112_16_gram624 : Tree 12 := .close 3 0xb86363828632
private theorem box12112_16_gram624_checked : box12112_16_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram623_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram624_run (by decide +kernel)

private def box12112_16_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram623_right.bind (run row12112Orientation.signs 13 0x50ba50a6a086a865a6b3b563806360826532b03260325032a310))).map Grid.toRows)
private def box12112_16_gram625_run0 : Option (Grid 12) := box12112_16_gram625_run0Rows.map Grid.ofRows
private theorem box12112_16_gram625_run0_eq : (box12112_16_gram623_right.bind (run row12112Orientation.signs 13 0x50ba50a6a086a865a6b3b563806360826532b03260325032a310)) = box12112_16_gram625_run0 := by decide +kernel

private theorem box12112_16_gram625_run : box12112_16_gram623_right.bind (run row12112Orientation.signs 13 0x50ba50a6a086a865a6b3b563806360826532b03260325032a310) = box12112_16_gram625_run0 :=
  box12112_16_gram625_run0_eq

def box12112_16_gram625 : Tree 12 := .close 13 0x50ba50a6a086a865a6b3b563806360826532b03260325032a310
private theorem box12112_16_gram625_checked : box12112_16_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram623_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram625_run (by decide +kernel)

def box12112_16_gram623 : Tree 12 := .split 67 0xa3b8a0b8b387a3865386a8b582b3b873b563b263b06380636082a152b83265325132b032a2b8b38753863286b873b263806365826082a052b8328632a2b8b387a3b6a8b586b3b873b563b263b832b387b873b263a653b832a3b7b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b37272837263768365828652 2 3 (73704154241265) box12112_16_gram624 box12112_16_gram625
private theorem box12112_16_gram623_checked : box12112_16_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram609_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram623_run box12112_16_gram623_left_eq box12112_16_gram623_right_eq box12112_16_gram624_checked box12112_16_gram625_checked

def box12112_16_gram609 : Tree 12 := .split 5 0xb2635063516261326032 2 8 (-91492429629099) box12112_16_gram610 box12112_16_gram623
private theorem box12112_16_gram609_checked : box12112_16_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram608_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram609_run box12112_16_gram609_left_eq box12112_16_gram609_right_eq box12112_16_gram610_checked box12112_16_gram623_checked

private def box12112_16_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram608_right.bind (run row12112Orientation.signs 4 0x7263516265326132))).map Grid.toRows)
private def box12112_16_gram626_run0 : Option (Grid 12) := box12112_16_gram626_run0Rows.map Grid.ofRows
private theorem box12112_16_gram626_run0_eq : (box12112_16_gram608_right.bind (run row12112Orientation.signs 4 0x7263516265326132)) = box12112_16_gram626_run0 := by decide +kernel

private theorem box12112_16_gram626_run : box12112_16_gram608_right.bind (run row12112Orientation.signs 4 0x7263516265326132) = box12112_16_gram626_run0 :=
  box12112_16_gram626_run0_eq

private def box12112_16_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram626_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram626_left : Option (Grid 12) := box12112_16_gram626_leftRows.map Grid.ofRows
private theorem box12112_16_gram626_left_eq : splitChild? row12112Orientation.signs box12112_16_gram626_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram626_left := by decide +kernel

private def box12112_16_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram626_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram626_right : Option (Grid 12) := box12112_16_gram626_rightRows.map Grid.ofRows
private theorem box12112_16_gram626_right_eq : splitChild? row12112Orientation.signs box12112_16_gram626_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram626_right := by decide +kernel

private theorem box12112_16_gram627_run : box12112_16_gram626_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram626_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram626_left

private def box12112_16_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram626_left 0 0 2 3 (71016561840468) false).map Grid.toRows)
private def box12112_16_gram627_left : Option (Grid 12) := box12112_16_gram627_leftRows.map Grid.ofRows
private theorem box12112_16_gram627_left_eq : splitChild? row12112Orientation.signs box12112_16_gram626_left 0 0 2 3 (71016561840468) false = box12112_16_gram627_left := by decide +kernel

private def box12112_16_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram626_left 0 0 2 3 (71016561840468) true).map Grid.toRows)
private def box12112_16_gram627_right : Option (Grid 12) := box12112_16_gram627_rightRows.map Grid.ofRows
private theorem box12112_16_gram627_right_eq : splitChild? row12112Orientation.signs box12112_16_gram626_left 0 0 2 3 (71016561840468) true = box12112_16_gram627_right := by decide +kernel

private def box12112_16_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram627_left.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263b372916265327132513253869286b276768372837263863276836382b1628652653261322130))).map Grid.toRows)
private def box12112_16_gram628_run0 : Option (Grid 12) := box12112_16_gram628_run0Rows.map Grid.ofRows
private theorem box12112_16_gram628_run0_eq : (box12112_16_gram627_left.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263b372916265327132513253869286b276768372837263863276836382b1628652653261322130)) = box12112_16_gram628_run0 := by decide +kernel

private theorem box12112_16_gram628_run : box12112_16_gram627_left.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263b372916265327132513253869286b276768372837263863276836382b1628652653261322130) = box12112_16_gram628_run0 :=
  box12112_16_gram628_run0_eq

def box12112_16_gram628 : Tree 12 := .close 24 0x21b7b1a5a194b563b263b372916265327132513253869286b276768372837263863276836382b1628652653261322130
private theorem box12112_16_gram628_checked : box12112_16_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram627_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram628_run (by decide +kernel)

private def box12112_16_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram627_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132513292712130))).map Grid.toRows)
private def box12112_16_gram629_run0 : Option (Grid 12) := box12112_16_gram629_run0Rows.map Grid.ofRows
private theorem box12112_16_gram629_run0_eq : (box12112_16_gram627_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132513292712130)) = box12112_16_gram629_run0 := by decide +kernel

private theorem box12112_16_gram629_run : box12112_16_gram627_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132513292712130) = box12112_16_gram629_run0 :=
  box12112_16_gram629_run0_eq

private def box12112_16_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram629_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram629_left : Option (Grid 12) := box12112_16_gram629_leftRows.map Grid.ofRows
private theorem box12112_16_gram629_left_eq : splitChild? row12112Orientation.signs box12112_16_gram629_run0 0 0 3 6 (51741067376034) false = box12112_16_gram629_left := by decide +kernel

private def box12112_16_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram629_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram629_right : Option (Grid 12) := box12112_16_gram629_rightRows.map Grid.ofRows
private theorem box12112_16_gram629_right_eq : splitChild? row12112Orientation.signs box12112_16_gram629_run0 0 0 3 6 (51741067376034) true = box12112_16_gram629_right := by decide +kernel

private def box12112_16_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram629_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26381636132))).map Grid.toRows)
private def box12112_16_gram630_run0 : Option (Grid 12) := box12112_16_gram630_run0Rows.map Grid.ofRows
private theorem box12112_16_gram630_run0_eq : (box12112_16_gram629_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26381636132)) = box12112_16_gram630_run0 := by decide +kernel

private theorem box12112_16_gram630_run : box12112_16_gram629_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26381636132) = box12112_16_gram630_run0 :=
  box12112_16_gram630_run0_eq

private def box12112_16_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram630_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram630_left : Option (Grid 12) := box12112_16_gram630_leftRows.map Grid.ofRows
private theorem box12112_16_gram630_left_eq : splitChild? row12112Orientation.signs box12112_16_gram630_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram630_left := by decide +kernel

private def box12112_16_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram630_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram630_right : Option (Grid 12) := box12112_16_gram630_rightRows.map Grid.ofRows
private theorem box12112_16_gram630_right_eq : splitChild? row12112Orientation.signs box12112_16_gram630_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram630_right := by decide +kernel

private def box12112_16_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram630_left.bind (run row12112Orientation.signs 2 0x72838152))).map Grid.toRows)
private def box12112_16_gram631_run0 : Option (Grid 12) := box12112_16_gram631_run0Rows.map Grid.ofRows
private theorem box12112_16_gram631_run0_eq : (box12112_16_gram630_left.bind (run row12112Orientation.signs 2 0x72838152)) = box12112_16_gram631_run0 := by decide +kernel

private theorem box12112_16_gram631_run : box12112_16_gram630_left.bind (run row12112Orientation.signs 2 0x72838152) = box12112_16_gram631_run0 :=
  box12112_16_gram631_run0_eq

private def box12112_16_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram631_run0 0 0 2 3 (79147483080864) false).map Grid.toRows)
private def box12112_16_gram631_left : Option (Grid 12) := box12112_16_gram631_leftRows.map Grid.ofRows
private theorem box12112_16_gram631_left_eq : splitChild? row12112Orientation.signs box12112_16_gram631_run0 0 0 2 3 (79147483080864) false = box12112_16_gram631_left := by decide +kernel

private def box12112_16_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram631_run0 0 0 2 3 (79147483080864) true).map Grid.toRows)
private def box12112_16_gram631_right : Option (Grid 12) := box12112_16_gram631_rightRows.map Grid.ofRows
private theorem box12112_16_gram631_right_eq : splitChild? row12112Orientation.signs box12112_16_gram631_run0 0 0 2 3 (79147483080864) true = box12112_16_gram631_right := by decide +kernel

private def box12112_16_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram631_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b17265327132728351829162813261322130))).map Grid.toRows)
private def box12112_16_gram632_run0 : Option (Grid 12) := box12112_16_gram632_run0Rows.map Grid.ofRows
private theorem box12112_16_gram632_run0_eq : (box12112_16_gram631_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b17265327132728351829162813261322130)) = box12112_16_gram632_run0 := by decide +kernel

private theorem box12112_16_gram632_run : box12112_16_gram631_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b17265327132728351829162813261322130) = box12112_16_gram632_run0 :=
  box12112_16_gram632_run0_eq

def box12112_16_gram632 : Tree 12 := .close 13 0xb1a5a194b563b372b17265327132728351829162813261322130
private theorem box12112_16_gram632_checked : box12112_16_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram632_run (by decide +kernel)

private def box12112_16_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram631_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b37243216430423042107283b2634063b372403143217285b2634253b37243915461752142107285728391837183b263936281526532813261325132603275212130))).map Grid.toRows)
private def box12112_16_gram633_run0 : Option (Grid 12) := box12112_16_gram633_run0Rows.map Grid.ofRows
private theorem box12112_16_gram633_run0_eq : (box12112_16_gram631_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b37243216430423042107283b2634063b372403143217285b2634253b37243915461752142107285728391837183b263936281526532813261325132603275212130)) = box12112_16_gram633_run0 := by decide +kernel

private def box12112_16_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram633_run0.bind (run row12112Orientation.signs 4 0x42b3b2634263b372))).map Grid.toRows)
private def box12112_16_gram633_run32 : Option (Grid 12) := box12112_16_gram633_run32Rows.map Grid.ofRows
private theorem box12112_16_gram633_run32_eq : (box12112_16_gram633_run0.bind (run row12112Orientation.signs 4 0x42b3b2634263b372)) = box12112_16_gram633_run32 := by decide +kernel

private theorem box12112_16_gram633_run : box12112_16_gram631_right.bind (run row12112Orientation.signs 36 0x42b3b2634263b37243216430423042107283b2634063b372403143217285b2634253b37243915461752142107285728391837183b263936281526532813261325132603275212130) = box12112_16_gram633_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x42b3b2634263b37243216430423042107283b2634063b372403143217285b2634253b37243915461752142107285728391837183b263936281526532813261325132603275212130 box12112_16_gram633_run0_eq (box12112_16_gram633_run32_eq)

def box12112_16_gram633 : Tree 12 := .close 36 0x42b3b2634263b37243216430423042107283b2634063b372403143217285b2634253b37243915461752142107285728391837183b263936281526532813261325132603275212130
private theorem box12112_16_gram633_checked : box12112_16_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram631_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram633_run (by decide +kernel)

def box12112_16_gram631 : Tree 12 := .split 2 0x72838152 2 3 (79147483080864) box12112_16_gram632 box12112_16_gram633
private theorem box12112_16_gram631_checked : box12112_16_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram631_run box12112_16_gram631_left_eq box12112_16_gram631_right_eq box12112_16_gram632_checked box12112_16_gram633_checked

private def box12112_16_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram630_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b26391825182b372653281327132728353828152))).map Grid.toRows)
private def box12112_16_gram634_run0 : Option (Grid 12) := box12112_16_gram634_run0Rows.map Grid.ofRows
private theorem box12112_16_gram634_run0_eq : (box12112_16_gram630_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b26391825182b372653281327132728353828152)) = box12112_16_gram634_run0 := by decide +kernel

private theorem box12112_16_gram634_run : box12112_16_gram630_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b26391825182b372653281327132728353828152) = box12112_16_gram634_run0 :=
  box12112_16_gram634_run0_eq

def box12112_16_gram634 : Tree 12 := .close 14 0x21b7b1a5a194b563b26391825182b372653281327132728353828152
private theorem box12112_16_gram634_checked : box12112_16_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram634_run (by decide +kernel)

def box12112_16_gram630 : Tree 12 := .split 7 0x7285756372637683b26381636132 2 8 (-103035995500933) box12112_16_gram631 box12112_16_gram634
private theorem box12112_16_gram630_checked : box12112_16_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram630_run box12112_16_gram630_left_eq box12112_16_gram630_right_eq box12112_16_gram631_checked box12112_16_gram634_checked

private def box12112_16_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram629_right.bind (run row12112Orientation.signs 8 0x728575637263a1947683916265326132))).map Grid.toRows)
private def box12112_16_gram635_run0 : Option (Grid 12) := box12112_16_gram635_run0Rows.map Grid.ofRows
private theorem box12112_16_gram635_run0_eq : (box12112_16_gram629_right.bind (run row12112Orientation.signs 8 0x728575637263a1947683916265326132)) = box12112_16_gram635_run0 := by decide +kernel

private theorem box12112_16_gram635_run : box12112_16_gram629_right.bind (run row12112Orientation.signs 8 0x728575637263a1947683916265326132) = box12112_16_gram635_run0 :=
  box12112_16_gram635_run0_eq

private def box12112_16_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram635_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram635_left : Option (Grid 12) := box12112_16_gram635_leftRows.map Grid.ofRows
private theorem box12112_16_gram635_left_eq : splitChild? row12112Orientation.signs box12112_16_gram635_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram635_left := by decide +kernel

private def box12112_16_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram635_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram635_right : Option (Grid 12) := box12112_16_gram635_rightRows.map Grid.ofRows
private theorem box12112_16_gram635_right_eq : splitChild? row12112Orientation.signs box12112_16_gram635_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram635_right := by decide +kernel

private def box12112_16_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram635_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263728572838152))).map Grid.toRows)
private def box12112_16_gram636_run0 : Option (Grid 12) := box12112_16_gram636_run0Rows.map Grid.ofRows
private theorem box12112_16_gram636_run0_eq : (box12112_16_gram635_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263728572838152)) = box12112_16_gram636_run0 := by decide +kernel

private theorem box12112_16_gram636_run : box12112_16_gram635_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263728572838152) = box12112_16_gram636_run0 :=
  box12112_16_gram636_run0_eq

private def box12112_16_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram636_run0 0 0 2 3 (79147483080864) false).map Grid.toRows)
private def box12112_16_gram636_left : Option (Grid 12) := box12112_16_gram636_leftRows.map Grid.ofRows
private theorem box12112_16_gram636_left_eq : splitChild? row12112Orientation.signs box12112_16_gram636_run0 0 0 2 3 (79147483080864) false = box12112_16_gram636_left := by decide +kernel

private def box12112_16_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram636_run0 0 0 2 3 (79147483080864) true).map Grid.toRows)
private def box12112_16_gram636_right : Option (Grid 12) := box12112_16_gram636_rightRows.map Grid.ofRows
private theorem box12112_16_gram636_right_eq : splitChild? row12112Orientation.signs box12112_16_gram636_run0 0 0 2 3 (79147483080864) true = box12112_16_gram636_right := by decide +kernel

private def box12112_16_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram636_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26353825182b37291626532813261322130))).map Grid.toRows)
private def box12112_16_gram637_run0 : Option (Grid 12) := box12112_16_gram637_run0Rows.map Grid.ofRows
private theorem box12112_16_gram637_run0_eq : (box12112_16_gram636_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26353825182b37291626532813261322130)) = box12112_16_gram637_run0 := by decide +kernel

private theorem box12112_16_gram637_run : box12112_16_gram636_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26353825182b37291626532813261322130) = box12112_16_gram637_run0 :=
  box12112_16_gram637_run0_eq

def box12112_16_gram637 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b26353825182b37291626532813261322130
private theorem box12112_16_gram637_checked : box12112_16_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram636_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram637_run (by decide +kernel)

private def box12112_16_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram636_right.bind (run row12112Orientation.signs 28 0x42b3b2634263b3724321643042307283b2634063b372403143217285b2634253b37243915461752142107283936291626132513260322130))).map Grid.toRows)
private def box12112_16_gram638_run0 : Option (Grid 12) := box12112_16_gram638_run0Rows.map Grid.ofRows
private theorem box12112_16_gram638_run0_eq : (box12112_16_gram636_right.bind (run row12112Orientation.signs 28 0x42b3b2634263b3724321643042307283b2634063b372403143217285b2634253b37243915461752142107283936291626132513260322130)) = box12112_16_gram638_run0 := by decide +kernel

private theorem box12112_16_gram638_run : box12112_16_gram636_right.bind (run row12112Orientation.signs 28 0x42b3b2634263b3724321643042307283b2634063b372403143217285b2634253b37243915461752142107283936291626132513260322130) = box12112_16_gram638_run0 :=
  box12112_16_gram638_run0_eq

def box12112_16_gram638 : Tree 12 := .close 28 0x42b3b2634263b3724321643042307283b2634063b372403143217285b2634253b37243915461752142107283936291626132513260322130
private theorem box12112_16_gram638_checked : box12112_16_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram636_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram638_run (by decide +kernel)

def box12112_16_gram636 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263728572838152 2 3 (79147483080864) box12112_16_gram637 box12112_16_gram638
private theorem box12112_16_gram636_checked : box12112_16_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram635_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram636_run box12112_16_gram636_left_eq box12112_16_gram636_right_eq box12112_16_gram637_checked box12112_16_gram638_checked

private def box12112_16_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram635_right.bind (run row12112Orientation.signs 20 0x71b6b1a576837183b5638163658261825182b372b17286326532813271327283b263538286528152))).map Grid.toRows)
private def box12112_16_gram639_run0 : Option (Grid 12) := box12112_16_gram639_run0Rows.map Grid.ofRows
private theorem box12112_16_gram639_run0_eq : (box12112_16_gram635_right.bind (run row12112Orientation.signs 20 0x71b6b1a576837183b5638163658261825182b372b17286326532813271327283b263538286528152)) = box12112_16_gram639_run0 := by decide +kernel

private theorem box12112_16_gram639_run : box12112_16_gram635_right.bind (run row12112Orientation.signs 20 0x71b6b1a576837183b5638163658261825182b372b17286326532813271327283b263538286528152) = box12112_16_gram639_run0 :=
  box12112_16_gram639_run0_eq

def box12112_16_gram639 : Tree 12 := .close 20 0x71b6b1a576837183b5638163658261825182b372b17286326532813271327283b263538286528152
private theorem box12112_16_gram639_checked : box12112_16_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram635_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram639_run (by decide +kernel)

def box12112_16_gram635 : Tree 12 := .split 8 0x728575637263a1947683916265326132 2 8 (-103035995500933) box12112_16_gram636 box12112_16_gram639
private theorem box12112_16_gram635_checked : box12112_16_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram629_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram635_run box12112_16_gram635_left_eq box12112_16_gram635_right_eq box12112_16_gram636_checked box12112_16_gram639_checked

def box12112_16_gram629 : Tree 12 := .split 9 0x9271728391639362b1626132513292712130 3 6 (51741067376034) box12112_16_gram630 box12112_16_gram635
private theorem box12112_16_gram629_checked : box12112_16_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram629_run box12112_16_gram629_left_eq box12112_16_gram629_right_eq box12112_16_gram630_checked box12112_16_gram635_checked

def box12112_16_gram627 : Tree 12 := .split 0 0x0 2 3 (71016561840468) box12112_16_gram628 box12112_16_gram629
private theorem box12112_16_gram627_checked : box12112_16_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram626_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram627_run box12112_16_gram627_left_eq box12112_16_gram627_right_eq box12112_16_gram628_checked box12112_16_gram629_checked

private def box12112_16_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram626_right.bind (run row12112Orientation.signs 30 0x714271327481427184212130742042988496749692863286846576837283718382637263816370636182608286328132428576838163658263828652))).map Grid.toRows)
private def box12112_16_gram640_run0 : Option (Grid 12) := box12112_16_gram640_run0Rows.map Grid.ofRows
private theorem box12112_16_gram640_run0_eq : (box12112_16_gram626_right.bind (run row12112Orientation.signs 30 0x714271327481427184212130742042988496749692863286846576837283718382637263816370636182608286328132428576838163658263828652)) = box12112_16_gram640_run0 := by decide +kernel

private theorem box12112_16_gram640_run : box12112_16_gram626_right.bind (run row12112Orientation.signs 30 0x714271327481427184212130742042988496749692863286846576837283718382637263816370636182608286328132428576838163658263828652) = box12112_16_gram640_run0 :=
  box12112_16_gram640_run0_eq

def box12112_16_gram640 : Tree 12 := .close 30 0x714271327481427184212130742042988496749692863286846576837283718382637263816370636182608286328132428576838163658263828652
private theorem box12112_16_gram640_checked : box12112_16_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram626_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram640_run (by decide +kernel)

def box12112_16_gram626 : Tree 12 := .split 4 0x7263516265326132 2 8 (-91492429629099) box12112_16_gram627 box12112_16_gram640
private theorem box12112_16_gram626_checked : box12112_16_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram608_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram626_run box12112_16_gram626_left_eq box12112_16_gram626_right_eq box12112_16_gram627_checked box12112_16_gram640_checked

def box12112_16_gram608 : Tree 12 := .split 2 0x65322130 3 6 (39803604224388) box12112_16_gram609 box12112_16_gram626
private theorem box12112_16_gram608_checked : box12112_16_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram604_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram608_run box12112_16_gram608_left_eq box12112_16_gram608_right_eq box12112_16_gram609_checked box12112_16_gram626_checked

def box12112_16_gram604 : Tree 12 := .split 0 0x0 2 3 (54754719359676) box12112_16_gram605 box12112_16_gram608
private theorem box12112_16_gram604_checked : box12112_16_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram604_run box12112_16_gram604_left_eq box12112_16_gram604_right_eq box12112_16_gram605_checked box12112_16_gram608_checked

private def box12112_16_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram603_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_16_gram641_run0 : Option (Grid 12) := box12112_16_gram641_run0Rows.map Grid.ofRows
private theorem box12112_16_gram641_run0_eq : (box12112_16_gram603_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_16_gram641_run0 := by decide +kernel

private theorem box12112_16_gram641_run : box12112_16_gram603_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_16_gram641_run0 :=
  box12112_16_gram641_run0_eq

private def box12112_16_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram641_run0 0 0 2 3 (54754719359676) false).map Grid.toRows)
private def box12112_16_gram641_left : Option (Grid 12) := box12112_16_gram641_leftRows.map Grid.ofRows
private theorem box12112_16_gram641_left_eq : splitChild? row12112Orientation.signs box12112_16_gram641_run0 0 0 2 3 (54754719359676) false = box12112_16_gram641_left := by decide +kernel

private def box12112_16_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram641_run0 0 0 2 3 (54754719359676) true).map Grid.toRows)
private def box12112_16_gram641_right : Option (Grid 12) := box12112_16_gram641_rightRows.map Grid.ofRows
private theorem box12112_16_gram641_right_eq : splitChild? row12112Orientation.signs box12112_16_gram641_run0 0 0 2 3 (54754719359676) true = box12112_16_gram641_right := by decide +kernel

private def box12112_16_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram641_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_16_gram642_run0 : Option (Grid 12) := box12112_16_gram642_run0Rows.map Grid.ofRows
private theorem box12112_16_gram642_run0_eq : (box12112_16_gram641_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_16_gram642_run0 := by decide +kernel

private theorem box12112_16_gram642_run : box12112_16_gram641_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_16_gram642_run0 :=
  box12112_16_gram642_run0_eq

def box12112_16_gram642 : Tree 12 := .close 1 0x6532
private theorem box12112_16_gram642_checked : box12112_16_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram641_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram642_run (by decide +kernel)

private def box12112_16_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram641_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_16_gram643_run0 : Option (Grid 12) := box12112_16_gram643_run0Rows.map Grid.ofRows
private theorem box12112_16_gram643_run0_eq : (box12112_16_gram641_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_16_gram643_run0 := by decide +kernel

private theorem box12112_16_gram643_run : box12112_16_gram641_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_16_gram643_run0 :=
  box12112_16_gram643_run0_eq

def box12112_16_gram643 : Tree 12 := .close 3 0x865286326532
private theorem box12112_16_gram643_checked : box12112_16_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram641_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram643_run (by decide +kernel)

def box12112_16_gram641 : Tree 12 := .split 2 0x65828632 2 3 (54754719359676) box12112_16_gram642 box12112_16_gram643
private theorem box12112_16_gram641_checked : box12112_16_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram641_run box12112_16_gram641_left_eq box12112_16_gram641_right_eq box12112_16_gram642_checked box12112_16_gram643_checked

def box12112_16_gram603 : Tree 12 := .split 2 0x61306032 2 8 (-68405297885430) box12112_16_gram604 box12112_16_gram641
theorem box12112_16_gram603_checked : box12112_16_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram602_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram603_run box12112_16_gram603_left_eq box12112_16_gram603_right_eq box12112_16_gram604_checked box12112_16_gram641_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
