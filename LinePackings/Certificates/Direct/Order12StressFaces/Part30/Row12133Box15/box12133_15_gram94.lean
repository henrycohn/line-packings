module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram93_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram94_run0 : Option (Grid 12) := box12133_15_gram94_run0Rows.map Grid.ofRows
private theorem box12133_15_gram94_run0_eq : (box12133_15_gram93_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram94_run0 := by decide +kernel

private theorem box12133_15_gram94_run : box12133_15_gram93_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram94_run0 :=
  box12133_15_gram94_run0_eq

private def box12133_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram94_run0 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram94_left : Option (Grid 12) := box12133_15_gram94_leftRows.map Grid.ofRows
private theorem box12133_15_gram94_left_eq : splitChild? row12133Orientation.signs box12133_15_gram94_run0 0 0 1 8 (143719492372233) false = box12133_15_gram94_left := by decide +kernel

private def box12133_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram94_run0 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram94_right : Option (Grid 12) := box12133_15_gram94_rightRows.map Grid.ofRows
private theorem box12133_15_gram94_right_eq : splitChild? row12133Orientation.signs box12133_15_gram94_run0 0 0 1 8 (143719492372233) true = box12133_15_gram94_right := by decide +kernel

private def box12133_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram94_left.bind (run row12133Orientation.signs 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031))).map Grid.toRows)
private def box12133_15_gram95_run0 : Option (Grid 12) := box12133_15_gram95_run0Rows.map Grid.ofRows
private theorem box12133_15_gram95_run0_eq : (box12133_15_gram94_left.bind (run row12133Orientation.signs 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031)) = box12133_15_gram95_run0 := by decide +kernel

private theorem box12133_15_gram95_run : box12133_15_gram94_left.bind (run row12133Orientation.signs 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031) = box12133_15_gram95_run0 :=
  box12133_15_gram95_run0_eq

private def box12133_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram95_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram95_left : Option (Grid 12) := box12133_15_gram95_leftRows.map Grid.ofRows
private theorem box12133_15_gram95_left_eq : splitChild? row12133Orientation.signs box12133_15_gram95_run0 0 0 4 8 (48582726188716) false = box12133_15_gram95_left := by decide +kernel

private def box12133_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram95_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram95_right : Option (Grid 12) := box12133_15_gram95_rightRows.map Grid.ofRows
private theorem box12133_15_gram95_right_eq : splitChild? row12133Orientation.signs box12133_15_gram95_run0 0 0 4 8 (48582726188716) true = box12133_15_gram95_right := by decide +kernel

private def box12133_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram95_left.bind (run row12133Orientation.signs 11 0xb3989381b731b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_15_gram96_run0 : Option (Grid 12) := box12133_15_gram96_run0Rows.map Grid.ofRows
private theorem box12133_15_gram96_run0_eq : (box12133_15_gram95_left.bind (run row12133Orientation.signs 11 0xb3989381b731b498b198b09893849184908443814081)) = box12133_15_gram96_run0 := by decide +kernel

private theorem box12133_15_gram96_run : box12133_15_gram95_left.bind (run row12133Orientation.signs 11 0xb3989381b731b498b198b09893849184908443814081) = box12133_15_gram96_run0 :=
  box12133_15_gram96_run0_eq

private def box12133_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram96_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram96_left : Option (Grid 12) := box12133_15_gram96_leftRows.map Grid.ofRows
private theorem box12133_15_gram96_left_eq : splitChild? row12133Orientation.signs box12133_15_gram96_run0 0 0 1 10 (41115277309591) false = box12133_15_gram96_left := by decide +kernel

private def box12133_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram96_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram96_right : Option (Grid 12) := box12133_15_gram96_rightRows.map Grid.ofRows
private theorem box12133_15_gram96_right_eq : splitChild? row12133Orientation.signs box12133_15_gram96_run0 0 0 1 10 (41115277309591) true = box12133_15_gram96_right := by decide +kernel

private def box12133_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram96_left.bind (run row12133Orientation.signs 32 0x90b872b66072b062b2713240421072b66072b271213072b63240421070a1b271213072b6a07370a1b2713240421072b6a073213070b387b1a3b1b7a1b2a1ba713240a2104210b7a1ba81a871213087b3b7a1ba81a8503240ba41a041))).map Grid.toRows)
private def box12133_15_gram97_run0 : Option (Grid 12) := box12133_15_gram97_run0Rows.map Grid.ofRows
private theorem box12133_15_gram97_run0_eq : (box12133_15_gram96_left.bind (run row12133Orientation.signs 32 0x90b872b66072b062b2713240421072b66072b271213072b63240421070a1b271213072b6a07370a1b2713240421072b6a073213070b387b1a3b1b7a1b2a1ba713240a2104210b7a1ba81a871213087b3b7a1ba81a8503240ba41a041)) = box12133_15_gram97_run0 := by decide +kernel

private def box12133_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram97_run0.bind (run row12133Orientation.signs 14 0x90b872b66072b062b2713240421072b66072b271213072b632404210))).map Grid.toRows)
private def box12133_15_gram97_run32 : Option (Grid 12) := box12133_15_gram97_run32Rows.map Grid.ofRows
private theorem box12133_15_gram97_run32_eq : (box12133_15_gram97_run0.bind (run row12133Orientation.signs 14 0x90b872b66072b062b2713240421072b66072b271213072b632404210)) = box12133_15_gram97_run32 := by decide +kernel

private theorem box12133_15_gram97_run : box12133_15_gram96_left.bind (run row12133Orientation.signs 46 0x90b872b66072b062b2713240421072b66072b271213072b63240421070a1b271213072b6a07370a1b2713240421072b6a073213070b387b1a3b1b7a1b2a1ba713240a2104210b7a1ba81a871213087b3b7a1ba81a8503240ba41a041) = box12133_15_gram97_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x90b872b66072b062b2713240421072b66072b271213072b63240421070a1b271213072b6a07370a1b2713240421072b6a073213070b387b1a3b1b7a1b2a1ba713240a2104210b7a1ba81a871213087b3b7a1ba81a8503240ba41a041 box12133_15_gram97_run0_eq (box12133_15_gram97_run32_eq)

private def box12133_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram97_run32 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram97_left : Option (Grid 12) := box12133_15_gram97_leftRows.map Grid.ofRows
private theorem box12133_15_gram97_left_eq : splitChild? row12133Orientation.signs box12133_15_gram97_run32 0 0 1 8 (132722931492699) false = box12133_15_gram97_left := by decide +kernel

private def box12133_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram97_run32 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram97_right : Option (Grid 12) := box12133_15_gram97_rightRows.map Grid.ofRows
private theorem box12133_15_gram97_right_eq : splitChild? row12133Orientation.signs box12133_15_gram97_run32 0 0 1 8 (132722931492699) true = box12133_15_gram97_right := by decide +kernel

private def box12133_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram97_left.bind (run row12133Orientation.signs 12 0xb098b0767083607287a170a1a0819081a871a84187318031))).map Grid.toRows)
private def box12133_15_gram98_run0 : Option (Grid 12) := box12133_15_gram98_run0Rows.map Grid.ofRows
private theorem box12133_15_gram98_run0_eq : (box12133_15_gram97_left.bind (run row12133Orientation.signs 12 0xb098b0767083607287a170a1a0819081a871a84187318031)) = box12133_15_gram98_run0 := by decide +kernel

private theorem box12133_15_gram98_run : box12133_15_gram97_left.bind (run row12133Orientation.signs 12 0xb098b0767083607287a170a1a0819081a871a84187318031) = box12133_15_gram98_run0 :=
  box12133_15_gram98_run0_eq

def box12133_15_gram98 : Tree 12 := .close 12 0xb098b0767083607287a170a1a0819081a871a84187318031
private theorem box12133_15_gram98_checked : box12133_15_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram98_run (by decide +kernel)

private def box12133_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram97_right.bind (run row12133Orientation.signs 21 0x80b990b8b062b231b18032404210b398b198b098938442b36072b062b481938143819081408180312130))).map Grid.toRows)
private def box12133_15_gram99_run0 : Option (Grid 12) := box12133_15_gram99_run0Rows.map Grid.ofRows
private theorem box12133_15_gram99_run0_eq : (box12133_15_gram97_right.bind (run row12133Orientation.signs 21 0x80b990b8b062b231b18032404210b398b198b098938442b36072b062b481938143819081408180312130)) = box12133_15_gram99_run0 := by decide +kernel

private theorem box12133_15_gram99_run : box12133_15_gram97_right.bind (run row12133Orientation.signs 21 0x80b990b8b062b231b18032404210b398b198b098938442b36072b062b481938143819081408180312130) = box12133_15_gram99_run0 :=
  box12133_15_gram99_run0_eq

def box12133_15_gram99 : Tree 12 := .close 21 0x80b990b8b062b231b18032404210b398b198b098938442b36072b062b481938143819081408180312130
private theorem box12133_15_gram99_checked : box12133_15_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram99_run (by decide +kernel)

def box12133_15_gram97 : Tree 12 := .split 46 0x90b872b66072b062b2713240421072b66072b271213072b63240421070a1b271213072b6a07370a1b2713240421072b6a073213070b387b1a3b1b7a1b2a1ba713240a2104210b7a1ba81a871213087b3b7a1ba81a8503240ba41a041 1 8 (132722931492699) box12133_15_gram98 box12133_15_gram99
private theorem box12133_15_gram97_checked : box12133_15_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram97_run box12133_15_gram97_left_eq box12133_15_gram97_right_eq box12133_15_gram98_checked box12133_15_gram99_checked

private def box12133_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram96_right.bind (run row12133Orientation.signs 10 0x3240421021303240421021303240421021303240))).map Grid.toRows)
private def box12133_15_gram100_run0 : Option (Grid 12) := box12133_15_gram100_run0Rows.map Grid.ofRows
private theorem box12133_15_gram100_run0_eq : (box12133_15_gram96_right.bind (run row12133Orientation.signs 10 0x3240421021303240421021303240421021303240)) = box12133_15_gram100_run0 := by decide +kernel

private theorem box12133_15_gram100_run : box12133_15_gram96_right.bind (run row12133Orientation.signs 10 0x3240421021303240421021303240421021303240) = box12133_15_gram100_run0 :=
  box12133_15_gram100_run0_eq

private def box12133_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram100_run0 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram100_left : Option (Grid 12) := box12133_15_gram100_leftRows.map Grid.ofRows
private theorem box12133_15_gram100_left_eq : splitChild? row12133Orientation.signs box12133_15_gram100_run0 0 0 1 8 (132722931492699) false = box12133_15_gram100_left := by decide +kernel

private def box12133_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram100_run0 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram100_right : Option (Grid 12) := box12133_15_gram100_rightRows.map Grid.ofRows
private theorem box12133_15_gram100_right_eq : splitChild? row12133Orientation.signs box12133_15_gram100_run0 0 0 1 8 (132722931492699) true = box12133_15_gram100_right := by decide +kernel

private def box12133_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram100_left.bind (run row12133Orientation.signs 12 0x90b8b0626032b23132404210b19842b34381908140818031))).map Grid.toRows)
private def box12133_15_gram101_run0 : Option (Grid 12) := box12133_15_gram101_run0Rows.map Grid.ofRows
private theorem box12133_15_gram101_run0_eq : (box12133_15_gram100_left.bind (run row12133Orientation.signs 12 0x90b8b0626032b23132404210b19842b34381908140818031)) = box12133_15_gram101_run0 := by decide +kernel

private theorem box12133_15_gram101_run : box12133_15_gram100_left.bind (run row12133Orientation.signs 12 0x90b8b0626032b23132404210b19842b34381908140818031) = box12133_15_gram101_run0 :=
  box12133_15_gram101_run0_eq

def box12133_15_gram101 : Tree 12 := .close 12 0x90b8b0626032b23132404210b19842b34381908140818031
private theorem box12133_15_gram101_checked : box12133_15_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram101_run (by decide +kernel)

private def box12133_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram100_right.bind (run row12133Orientation.signs 24 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b0989184908442b3b481938143819081408180312130))).map Grid.toRows)
private def box12133_15_gram102_run0 : Option (Grid 12) := box12133_15_gram102_run0Rows.map Grid.ofRows
private theorem box12133_15_gram102_run0_eq : (box12133_15_gram100_right.bind (run row12133Orientation.signs 24 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b0989184908442b3b481938143819081408180312130)) = box12133_15_gram102_run0 := by decide +kernel

private theorem box12133_15_gram102_run : box12133_15_gram100_right.bind (run row12133Orientation.signs 24 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b0989184908442b3b481938143819081408180312130) = box12133_15_gram102_run0 :=
  box12133_15_gram102_run0_eq

def box12133_15_gram102 : Tree 12 := .close 24 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b0989184908442b3b481938143819081408180312130
private theorem box12133_15_gram102_checked : box12133_15_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram102_run (by decide +kernel)

def box12133_15_gram100 : Tree 12 := .split 10 0x3240421021303240421021303240421021303240 1 8 (132722931492699) box12133_15_gram101 box12133_15_gram102
private theorem box12133_15_gram100_checked : box12133_15_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram100_run box12133_15_gram100_left_eq box12133_15_gram100_right_eq box12133_15_gram101_checked box12133_15_gram102_checked

def box12133_15_gram96 : Tree 12 := .split 11 0xb3989381b731b498b198b09893849184908443814081 1 10 (41115277309591) box12133_15_gram97 box12133_15_gram100
private theorem box12133_15_gram96_checked : box12133_15_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram96_run box12133_15_gram96_left_eq box12133_15_gram96_right_eq box12133_15_gram97_checked box12133_15_gram100_checked

private def box12133_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram95_right.bind (run row12133Orientation.signs 22 0x321021b332b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_15_gram103_run0 : Option (Grid 12) := box12133_15_gram103_run0Rows.map Grid.ofRows
private theorem box12133_15_gram103_run0_eq : (box12133_15_gram95_right.bind (run row12133Orientation.signs 22 0x321021b332b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130)) = box12133_15_gram103_run0 := by decide +kernel

private theorem box12133_15_gram103_run : box12133_15_gram95_right.bind (run row12133Orientation.signs 22 0x321021b332b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130) = box12133_15_gram103_run0 :=
  box12133_15_gram103_run0_eq

def box12133_15_gram103 : Tree 12 := .close 22 0x321021b332b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_15_gram103_checked : box12133_15_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram103_run (by decide +kernel)

def box12133_15_gram95 : Tree 12 := .split 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031 4 8 (48582726188716) box12133_15_gram96 box12133_15_gram103
private theorem box12133_15_gram95_checked : box12133_15_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram95_run box12133_15_gram95_left_eq box12133_15_gram95_right_eq box12133_15_gram96_checked box12133_15_gram103_checked

private theorem box12133_15_gram104_run : box12133_15_gram94_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram94_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram94_right

private def box12133_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram94_right 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram104_left : Option (Grid 12) := box12133_15_gram104_leftRows.map Grid.ofRows
private theorem box12133_15_gram104_left_eq : splitChild? row12133Orientation.signs box12133_15_gram94_right 0 0 4 8 (48582726188716) false = box12133_15_gram104_left := by decide +kernel

private def box12133_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram94_right 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram104_right : Option (Grid 12) := box12133_15_gram104_rightRows.map Grid.ofRows
private theorem box12133_15_gram104_right_eq : splitChild? row12133Orientation.signs box12133_15_gram94_right 0 0 4 8 (48582726188716) true = box12133_15_gram104_right := by decide +kernel

private def box12133_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram104_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_15_gram105_run0 : Option (Grid 12) := box12133_15_gram105_run0Rows.map Grid.ofRows
private theorem box12133_15_gram105_run0_eq : (box12133_15_gram104_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_15_gram105_run0 := by decide +kernel

private theorem box12133_15_gram105_run : box12133_15_gram104_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_15_gram105_run0 :=
  box12133_15_gram105_run0_eq

private def box12133_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram105_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram105_left : Option (Grid 12) := box12133_15_gram105_leftRows.map Grid.ofRows
private theorem box12133_15_gram105_left_eq : splitChild? row12133Orientation.signs box12133_15_gram105_run0 0 0 1 10 (41115277309591) false = box12133_15_gram105_left := by decide +kernel

private def box12133_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram105_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram105_right : Option (Grid 12) := box12133_15_gram105_rightRows.map Grid.ofRows
private theorem box12133_15_gram105_right_eq : splitChild? row12133Orientation.signs box12133_15_gram105_run0 0 0 1 10 (41115277309591) true = box12133_15_gram105_right := by decide +kernel

private def box12133_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram105_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram106_run0 : Option (Grid 12) := box12133_15_gram106_run0Rows.map Grid.ofRows
private theorem box12133_15_gram106_run0_eq : (box12133_15_gram105_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram106_run0 := by decide +kernel

private theorem box12133_15_gram106_run : box12133_15_gram105_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram106_run0 :=
  box12133_15_gram106_run0_eq

private def box12133_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram106_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram106_left : Option (Grid 12) := box12133_15_gram106_leftRows.map Grid.ofRows
private theorem box12133_15_gram106_left_eq : splitChild? row12133Orientation.signs box12133_15_gram106_run0 0 0 1 8 (154716053251767) false = box12133_15_gram106_left := by decide +kernel

private def box12133_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram106_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram106_right : Option (Grid 12) := box12133_15_gram106_rightRows.map Grid.ofRows
private theorem box12133_15_gram106_right_eq : splitChild? row12133Orientation.signs box12133_15_gram106_run0 0 0 1 8 (154716053251767) true = box12133_15_gram106_right := by decide +kernel

private def box12133_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram106_left.bind (run row12133Orientation.signs 20 0xb3212130321021b33240421042b33240213042b3b48132404210b398b19893849381438140818031))).map Grid.toRows)
private def box12133_15_gram107_run0 : Option (Grid 12) := box12133_15_gram107_run0Rows.map Grid.ofRows
private theorem box12133_15_gram107_run0_eq : (box12133_15_gram106_left.bind (run row12133Orientation.signs 20 0xb3212130321021b33240421042b33240213042b3b48132404210b398b19893849381438140818031)) = box12133_15_gram107_run0 := by decide +kernel

private theorem box12133_15_gram107_run : box12133_15_gram106_left.bind (run row12133Orientation.signs 20 0xb3212130321021b33240421042b33240213042b3b48132404210b398b19893849381438140818031) = box12133_15_gram107_run0 :=
  box12133_15_gram107_run0_eq

def box12133_15_gram107 : Tree 12 := .close 20 0xb3212130321021b33240421042b33240213042b3b48132404210b398b19893849381438140818031
private theorem box12133_15_gram107_checked : box12133_15_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram106_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram107_run (by decide +kernel)

private def box12133_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram106_right.bind (run row12133Orientation.signs 27 0xb062603232b1b2312130321021b33240421042b332402130b09842b332404210b398b481938190314031b19893849184438140818031))).map Grid.toRows)
private def box12133_15_gram108_run0 : Option (Grid 12) := box12133_15_gram108_run0Rows.map Grid.ofRows
private theorem box12133_15_gram108_run0_eq : (box12133_15_gram106_right.bind (run row12133Orientation.signs 27 0xb062603232b1b2312130321021b33240421042b332402130b09842b332404210b398b481938190314031b19893849184438140818031)) = box12133_15_gram108_run0 := by decide +kernel

private theorem box12133_15_gram108_run : box12133_15_gram106_right.bind (run row12133Orientation.signs 27 0xb062603232b1b2312130321021b33240421042b332402130b09842b332404210b398b481938190314031b19893849184438140818031) = box12133_15_gram108_run0 :=
  box12133_15_gram108_run0_eq

def box12133_15_gram108 : Tree 12 := .close 27 0xb062603232b1b2312130321021b33240421042b332402130b09842b332404210b398b481938190314031b19893849184438140818031
private theorem box12133_15_gram108_checked : box12133_15_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram108_run (by decide +kernel)

def box12133_15_gram106 : Tree 12 := .split 1 0x42a1 1 8 (154716053251767) box12133_15_gram107 box12133_15_gram108
private theorem box12133_15_gram106_checked : box12133_15_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram106_run box12133_15_gram106_left_eq box12133_15_gram106_right_eq box12133_15_gram107_checked box12133_15_gram108_checked

private theorem box12133_15_gram109_run : box12133_15_gram105_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram105_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram105_right

private def box12133_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram105_right 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram109_left : Option (Grid 12) := box12133_15_gram109_leftRows.map Grid.ofRows
private theorem box12133_15_gram109_left_eq : splitChild? row12133Orientation.signs box12133_15_gram105_right 0 0 1 8 (154716053251767) false = box12133_15_gram109_left := by decide +kernel

private def box12133_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram105_right 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram109_right : Option (Grid 12) := box12133_15_gram109_rightRows.map Grid.ofRows
private theorem box12133_15_gram109_right_eq : splitChild? row12133Orientation.signs box12133_15_gram105_right 0 0 1 8 (154716053251767) true = box12133_15_gram109_right := by decide +kernel

private def box12133_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram109_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b32130324042102130b48132404210b398b19893849381438140818031))).map Grid.toRows)
private def box12133_15_gram110_run0 : Option (Grid 12) := box12133_15_gram110_run0Rows.map Grid.ofRows
private theorem box12133_15_gram110_run0_eq : (box12133_15_gram109_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b32130324042102130b48132404210b398b19893849381438140818031)) = box12133_15_gram110_run0 := by decide +kernel

private theorem box12133_15_gram110_run : box12133_15_gram109_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b32130324042102130b48132404210b398b19893849381438140818031) = box12133_15_gram110_run0 :=
  box12133_15_gram110_run0_eq

def box12133_15_gram110 : Tree 12 := .close 21 0xb3212130321021b33240421042b32130324042102130b48132404210b398b19893849381438140818031
private theorem box12133_15_gram110_checked : box12133_15_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram110_run (by decide +kernel)

private def box12133_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram109_right.bind (run row12133Orientation.signs 30 0xb062603232b12130321021b3b2313240421042b3b23121303240421042a12130b09832404210b398b481938190314031b19893849184438140818031))).map Grid.toRows)
private def box12133_15_gram111_run0 : Option (Grid 12) := box12133_15_gram111_run0Rows.map Grid.ofRows
private theorem box12133_15_gram111_run0_eq : (box12133_15_gram109_right.bind (run row12133Orientation.signs 30 0xb062603232b12130321021b3b2313240421042b3b23121303240421042a12130b09832404210b398b481938190314031b19893849184438140818031)) = box12133_15_gram111_run0 := by decide +kernel

private theorem box12133_15_gram111_run : box12133_15_gram109_right.bind (run row12133Orientation.signs 30 0xb062603232b12130321021b3b2313240421042b3b23121303240421042a12130b09832404210b398b481938190314031b19893849184438140818031) = box12133_15_gram111_run0 :=
  box12133_15_gram111_run0_eq

def box12133_15_gram111 : Tree 12 := .close 30 0xb062603232b12130321021b3b2313240421042b3b23121303240421042a12130b09832404210b398b481938190314031b19893849184438140818031
private theorem box12133_15_gram111_checked : box12133_15_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram111_run (by decide +kernel)

def box12133_15_gram109 : Tree 12 := .split 0 0x0 1 8 (154716053251767) box12133_15_gram110 box12133_15_gram111
private theorem box12133_15_gram109_checked : box12133_15_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram109_run box12133_15_gram109_left_eq box12133_15_gram109_right_eq box12133_15_gram110_checked box12133_15_gram111_checked

def box12133_15_gram105 : Tree 12 := .split 1 0x9184 1 10 (41115277309591) box12133_15_gram106 box12133_15_gram109
private theorem box12133_15_gram105_checked : box12133_15_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram105_run box12133_15_gram105_left_eq box12133_15_gram105_right_eq box12133_15_gram106_checked box12133_15_gram109_checked

private def box12133_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram104_right.bind (run row12133Orientation.signs 4 0xb498b39893844381))).map Grid.toRows)
private def box12133_15_gram112_run0 : Option (Grid 12) := box12133_15_gram112_run0Rows.map Grid.ofRows
private theorem box12133_15_gram112_run0_eq : (box12133_15_gram104_right.bind (run row12133Orientation.signs 4 0xb498b39893844381)) = box12133_15_gram112_run0 := by decide +kernel

private theorem box12133_15_gram112_run : box12133_15_gram104_right.bind (run row12133Orientation.signs 4 0xb498b39893844381) = box12133_15_gram112_run0 :=
  box12133_15_gram112_run0_eq

private def box12133_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram112_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram112_left : Option (Grid 12) := box12133_15_gram112_leftRows.map Grid.ofRows
private theorem box12133_15_gram112_left_eq : splitChild? row12133Orientation.signs box12133_15_gram112_run0 0 0 1 10 (41115277309591) false = box12133_15_gram112_left := by decide +kernel

private def box12133_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram112_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram112_right : Option (Grid 12) := box12133_15_gram112_rightRows.map Grid.ofRows
private theorem box12133_15_gram112_right_eq : splitChild? row12133Orientation.signs box12133_15_gram112_run0 0 0 1 10 (41115277309591) true = box12133_15_gram112_right := by decide +kernel

private def box12133_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram112_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram113_run0 : Option (Grid 12) := box12133_15_gram113_run0Rows.map Grid.ofRows
private theorem box12133_15_gram113_run0_eq : (box12133_15_gram112_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram113_run0 := by decide +kernel

private theorem box12133_15_gram113_run : box12133_15_gram112_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram113_run0 :=
  box12133_15_gram113_run0_eq

private def box12133_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram113_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram113_left : Option (Grid 12) := box12133_15_gram113_leftRows.map Grid.ofRows
private theorem box12133_15_gram113_left_eq : splitChild? row12133Orientation.signs box12133_15_gram113_run0 0 0 1 8 (154716053251767) false = box12133_15_gram113_left := by decide +kernel

private def box12133_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram113_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram113_right : Option (Grid 12) := box12133_15_gram113_rightRows.map Grid.ofRows
private theorem box12133_15_gram113_right_eq : splitChild? row12133Orientation.signs box12133_15_gram113_run0 0 0 1 8 (154716053251767) true = box12133_15_gram113_right := by decide +kernel

private def box12133_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram113_left.bind (run row12133Orientation.signs 31 0x40b8b0767083607287a170a1a87172b687b370b3a073b243b043a3b1b7a1ba71ba41a041b73132404210b198ba84b384918470b3b04343814081a8418031))).map Grid.toRows)
private def box12133_15_gram114_run0 : Option (Grid 12) := box12133_15_gram114_run0Rows.map Grid.ofRows
private theorem box12133_15_gram114_run0_eq : (box12133_15_gram113_left.bind (run row12133Orientation.signs 31 0x40b8b0767083607287a170a1a87172b687b370b3a073b243b043a3b1b7a1ba71ba41a041b73132404210b198ba84b384918470b3b04343814081a8418031)) = box12133_15_gram114_run0 := by decide +kernel

private theorem box12133_15_gram114_run : box12133_15_gram113_left.bind (run row12133Orientation.signs 31 0x40b8b0767083607287a170a1a87172b687b370b3a073b243b043a3b1b7a1ba71ba41a041b73132404210b198ba84b384918470b3b04343814081a8418031) = box12133_15_gram114_run0 :=
  box12133_15_gram114_run0_eq

def box12133_15_gram114 : Tree 12 := .close 31 0x40b8b0767083607287a170a1a87172b687b370b3a073b243b043a3b1b7a1ba71ba41a041b73132404210b198ba84b384918470b3b04343814081a8418031
private theorem box12133_15_gram114_checked : box12133_15_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram114_run (by decide +kernel)

private def box12133_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram113_right.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b33240421042b3213032404210b198b3849184b084438140818031))).map Grid.toRows)
private def box12133_15_gram115_run0 : Option (Grid 12) := box12133_15_gram115_run0Rows.map Grid.ofRows
private theorem box12133_15_gram115_run0_eq : (box12133_15_gram113_right.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b33240421042b3213032404210b198b3849184b084438140818031)) = box12133_15_gram115_run0 := by decide +kernel

private theorem box12133_15_gram115_run : box12133_15_gram113_right.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b33240421042b3213032404210b198b3849184b084438140818031) = box12133_15_gram115_run0 :=
  box12133_15_gram115_run0_eq

def box12133_15_gram115 : Tree 12 := .close 19 0xb0626032b2312130321021b33240421042b3213032404210b198b3849184b084438140818031
private theorem box12133_15_gram115_checked : box12133_15_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram115_run (by decide +kernel)

def box12133_15_gram113 : Tree 12 := .split 1 0x42a1 1 8 (154716053251767) box12133_15_gram114 box12133_15_gram115
private theorem box12133_15_gram113_checked : box12133_15_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram113_run box12133_15_gram113_left_eq box12133_15_gram113_right_eq box12133_15_gram114_checked box12133_15_gram115_checked

private def box12133_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram112_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram116_run0 : Option (Grid 12) := box12133_15_gram116_run0Rows.map Grid.ofRows
private theorem box12133_15_gram116_run0_eq : (box12133_15_gram112_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram116_run0 := by decide +kernel

private theorem box12133_15_gram116_run : box12133_15_gram112_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram116_run0 :=
  box12133_15_gram116_run0_eq

private def box12133_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram116_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram116_left : Option (Grid 12) := box12133_15_gram116_leftRows.map Grid.ofRows
private theorem box12133_15_gram116_left_eq : splitChild? row12133Orientation.signs box12133_15_gram116_run0 0 0 1 8 (154716053251767) false = box12133_15_gram116_left := by decide +kernel

private def box12133_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram116_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram116_right : Option (Grid 12) := box12133_15_gram116_rightRows.map Grid.ofRows
private theorem box12133_15_gram116_right_eq : splitChild? row12133Orientation.signs box12133_15_gram116_run0 0 0 1 8 (154716053251767) true = box12133_15_gram116_right := by decide +kernel

private def box12133_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram116_left.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140213042b332404210b198b3849184438140818031))).map Grid.toRows)
private def box12133_15_gram117_run0 : Option (Grid 12) := box12133_15_gram117_run0Rows.map Grid.ofRows
private theorem box12133_15_gram117_run0_eq : (box12133_15_gram116_left.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140213042b332404210b198b3849184438140818031)) = box12133_15_gram117_run0 := by decide +kernel

private theorem box12133_15_gram117_run : box12133_15_gram116_left.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140213042b332404210b198b3849184438140818031) = box12133_15_gram117_run0 :=
  box12133_15_gram117_run0_eq

def box12133_15_gram117 : Tree 12 := .close 16 0xb3212130321021b332402140213042b332404210b198b3849184438140818031
private theorem box12133_15_gram117_checked : box12133_15_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram117_run (by decide +kernel)

private def box12133_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram116_right.bind (run row12133Orientation.signs 24 0xb0626032b2312130321021b3324021402130421042b33240213042b3b043b23132404210b198b384b184438140818031))).map Grid.toRows)
private def box12133_15_gram118_run0 : Option (Grid 12) := box12133_15_gram118_run0Rows.map Grid.ofRows
private theorem box12133_15_gram118_run0_eq : (box12133_15_gram116_right.bind (run row12133Orientation.signs 24 0xb0626032b2312130321021b3324021402130421042b33240213042b3b043b23132404210b198b384b184438140818031)) = box12133_15_gram118_run0 := by decide +kernel

private theorem box12133_15_gram118_run : box12133_15_gram116_right.bind (run row12133Orientation.signs 24 0xb0626032b2312130321021b3324021402130421042b33240213042b3b043b23132404210b198b384b184438140818031) = box12133_15_gram118_run0 :=
  box12133_15_gram118_run0_eq

def box12133_15_gram118 : Tree 12 := .close 24 0xb0626032b2312130321021b3324021402130421042b33240213042b3b043b23132404210b198b384b184438140818031
private theorem box12133_15_gram118_checked : box12133_15_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram118_run (by decide +kernel)

def box12133_15_gram116 : Tree 12 := .split 1 0x42a1 1 8 (154716053251767) box12133_15_gram117 box12133_15_gram118
private theorem box12133_15_gram116_checked : box12133_15_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram116_run box12133_15_gram116_left_eq box12133_15_gram116_right_eq box12133_15_gram117_checked box12133_15_gram118_checked

def box12133_15_gram112 : Tree 12 := .split 4 0xb498b39893844381 1 10 (41115277309591) box12133_15_gram113 box12133_15_gram116
private theorem box12133_15_gram112_checked : box12133_15_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram112_run box12133_15_gram112_left_eq box12133_15_gram112_right_eq box12133_15_gram113_checked box12133_15_gram116_checked

def box12133_15_gram104 : Tree 12 := .split 0 0x0 4 8 (48582726188716) box12133_15_gram105 box12133_15_gram112
private theorem box12133_15_gram104_checked : box12133_15_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram104_run box12133_15_gram104_left_eq box12133_15_gram104_right_eq box12133_15_gram105_checked box12133_15_gram112_checked

def box12133_15_gram94 : Tree 12 := .split 1 0x42a1 1 8 (143719492372233) box12133_15_gram95 box12133_15_gram104
theorem box12133_15_gram94_checked : box12133_15_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram94_run box12133_15_gram94_left_eq box12133_15_gram94_right_eq box12133_15_gram95_checked box12133_15_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
