module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram92_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_14_gram93_run0 : Option (Grid 12) := box12133_14_gram93_run0Rows.map Grid.ofRows
private theorem box12133_14_gram93_run0_eq : (box12133_14_gram92_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_14_gram93_run0 := by decide +kernel

private theorem box12133_14_gram93_run : box12133_14_gram92_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_14_gram93_run0 :=
  box12133_14_gram93_run0_eq

private def box12133_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram93_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
private def box12133_14_gram93_left : Option (Grid 12) := box12133_14_gram93_leftRows.map Grid.ofRows
private theorem box12133_14_gram93_left_eq : splitChild? row12133Orientation.signs box12133_14_gram93_run0 0 0 1 10 (51347244694184) false = box12133_14_gram93_left := by decide +kernel

private def box12133_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram93_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
private def box12133_14_gram93_right : Option (Grid 12) := box12133_14_gram93_rightRows.map Grid.ofRows
private theorem box12133_14_gram93_right_eq : splitChild? row12133Orientation.signs box12133_14_gram93_run0 0 0 1 10 (51347244694184) true = box12133_14_gram93_right := by decide +kernel

private theorem box12133_14_gram94_run : box12133_14_gram93_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram93_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram93_left

private def box12133_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram93_left 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram94_left : Option (Grid 12) := box12133_14_gram94_leftRows.map Grid.ofRows
private theorem box12133_14_gram94_left_eq : splitChild? row12133Orientation.signs box12133_14_gram93_left 0 0 1 8 (143099958150569) false = box12133_14_gram94_left := by decide +kernel

private def box12133_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram93_left 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram94_right : Option (Grid 12) := box12133_14_gram94_rightRows.map Grid.ofRows
private theorem box12133_14_gram94_right_eq : splitChild? row12133Orientation.signs box12133_14_gram93_left 0 0 1 8 (143099958150569) true = box12133_14_gram94_right := by decide +kernel

private def box12133_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram94_left.bind (run row12133Orientation.signs 23 0x3240421021303240421021303240421021303240421021303240421042a190819031938493814381408187318031))).map Grid.toRows)
private def box12133_14_gram95_run0 : Option (Grid 12) := box12133_14_gram95_run0Rows.map Grid.ofRows
private theorem box12133_14_gram95_run0_eq : (box12133_14_gram94_left.bind (run row12133Orientation.signs 23 0x3240421021303240421021303240421021303240421021303240421042a190819031938493814381408187318031)) = box12133_14_gram95_run0 := by decide +kernel

private theorem box12133_14_gram95_run : box12133_14_gram94_left.bind (run row12133Orientation.signs 23 0x3240421021303240421021303240421021303240421021303240421042a190819031938493814381408187318031) = box12133_14_gram95_run0 :=
  box12133_14_gram95_run0_eq

private def box12133_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram95_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram95_left : Option (Grid 12) := box12133_14_gram95_leftRows.map Grid.ofRows
private theorem box12133_14_gram95_left_eq : splitChild? row12133Orientation.signs box12133_14_gram95_run0 0 0 4 8 (47559797576208) false = box12133_14_gram95_left := by decide +kernel

private def box12133_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram95_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram95_right : Option (Grid 12) := box12133_14_gram95_rightRows.map Grid.ofRows
private theorem box12133_14_gram95_right_eq : splitChild? row12133Orientation.signs box12133_14_gram95_run0 0 0 4 8 (47559797576208) true = box12133_14_gram95_right := by decide +kernel

private def box12133_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram95_left.bind (run row12133Orientation.signs 24 0x324042102130324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_14_gram96_run0 : Option (Grid 12) := box12133_14_gram96_run0Rows.map Grid.ofRows
private theorem box12133_14_gram96_run0_eq : (box12133_14_gram95_left.bind (run row12133Orientation.signs 24 0x324042102130324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081)) = box12133_14_gram96_run0 := by decide +kernel

private theorem box12133_14_gram96_run : box12133_14_gram95_left.bind (run row12133Orientation.signs 24 0x324042102130324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081) = box12133_14_gram96_run0 :=
  box12133_14_gram96_run0_eq

private def box12133_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram96_run0 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram96_left : Option (Grid 12) := box12133_14_gram96_leftRows.map Grid.ofRows
private theorem box12133_14_gram96_left_eq : splitChild? row12133Orientation.signs box12133_14_gram96_run0 0 0 1 10 (40062803476447) false = box12133_14_gram96_left := by decide +kernel

private def box12133_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram96_run0 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram96_right : Option (Grid 12) := box12133_14_gram96_rightRows.map Grid.ofRows
private theorem box12133_14_gram96_right_eq : splitChild? row12133Orientation.signs box12133_14_gram96_run0 0 0 1 10 (40062803476447) true = box12133_14_gram96_right := by decide +kernel

private def box12133_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram96_left.bind (run row12133Orientation.signs 32 0x31b0b062b231b180b1306072b06270a1b27172b6a073607270a1b27172b670b3a073a3b1b7a1b2a1ba71213070b3b7a1ba81a871a8503240a210421087b3b7a1ba81ba41a841a0412130))).map Grid.toRows)
private def box12133_14_gram97_run0 : Option (Grid 12) := box12133_14_gram97_run0Rows.map Grid.ofRows
private theorem box12133_14_gram97_run0_eq : (box12133_14_gram96_left.bind (run row12133Orientation.signs 32 0x31b0b062b231b180b1306072b06270a1b27172b6a073607270a1b27172b670b3a073a3b1b7a1b2a1ba71213070b3b7a1ba81a871a8503240a210421087b3b7a1ba81ba41a841a0412130)) = box12133_14_gram97_run0 := by decide +kernel

private def box12133_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram97_run0.bind (run row12133Orientation.signs 5 0x31b0b062b231b180b130))).map Grid.toRows)
private def box12133_14_gram97_run32 : Option (Grid 12) := box12133_14_gram97_run32Rows.map Grid.ofRows
private theorem box12133_14_gram97_run32_eq : (box12133_14_gram97_run0.bind (run row12133Orientation.signs 5 0x31b0b062b231b180b130)) = box12133_14_gram97_run32 := by decide +kernel

private theorem box12133_14_gram97_run : box12133_14_gram96_left.bind (run row12133Orientation.signs 37 0x31b0b062b231b180b1306072b06270a1b27172b6a073607270a1b27172b670b3a073a3b1b7a1b2a1ba71213070b3b7a1ba81a871a8503240a210421087b3b7a1ba81ba41a841a0412130) = box12133_14_gram97_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x31b0b062b231b180b1306072b06270a1b27172b6a073607270a1b27172b670b3a073a3b1b7a1b2a1ba71213070b3b7a1ba81a871a8503240a210421087b3b7a1ba81ba41a841a0412130 box12133_14_gram97_run0_eq (box12133_14_gram97_run32_eq)

def box12133_14_gram97 : Tree 12 := .close 37 0x31b0b062b231b180b1306072b06270a1b27172b6a073607270a1b27172b670b3a073a3b1b7a1b2a1ba71213070b3b7a1ba81a871a8503240a210421087b3b7a1ba81ba41a841a0412130
private theorem box12133_14_gram97_checked : box12133_14_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram97_run (by decide +kernel)

private theorem box12133_14_gram98_run : box12133_14_gram96_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram96_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram96_right

private def box12133_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram96_right 0 0 1 8 (132061714218579) false).map Grid.toRows)
private def box12133_14_gram98_left : Option (Grid 12) := box12133_14_gram98_leftRows.map Grid.ofRows
private theorem box12133_14_gram98_left_eq : splitChild? row12133Orientation.signs box12133_14_gram96_right 0 0 1 8 (132061714218579) false = box12133_14_gram98_left := by decide +kernel

private def box12133_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram96_right 0 0 1 8 (132061714218579) true).map Grid.toRows)
private def box12133_14_gram98_right : Option (Grid 12) := box12133_14_gram98_rightRows.map Grid.ofRows
private theorem box12133_14_gram98_right_eq : splitChild? row12133Orientation.signs box12133_14_gram96_right 0 0 1 8 (132061714218579) true = box12133_14_gram98_right := by decide +kernel

private def box12133_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram98_left.bind (run row12133Orientation.signs 18 0xb0626032b231324021404210b398b198b0989384908442b3938143819081408180312130))).map Grid.toRows)
private def box12133_14_gram99_run0 : Option (Grid 12) := box12133_14_gram99_run0Rows.map Grid.ofRows
private theorem box12133_14_gram99_run0_eq : (box12133_14_gram98_left.bind (run row12133Orientation.signs 18 0xb0626032b231324021404210b398b198b0989384908442b3938143819081408180312130)) = box12133_14_gram99_run0 := by decide +kernel

private theorem box12133_14_gram99_run : box12133_14_gram98_left.bind (run row12133Orientation.signs 18 0xb0626032b231324021404210b398b198b0989384908442b3938143819081408180312130) = box12133_14_gram99_run0 :=
  box12133_14_gram99_run0_eq

def box12133_14_gram99 : Tree 12 := .close 18 0xb0626032b231324021404210b398b198b0989384908442b3938143819081408180312130
private theorem box12133_14_gram99_checked : box12133_14_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram99_run (by decide +kernel)

private def box12133_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram98_right.bind (run row12133Orientation.signs 20 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b393814381908140818031))).map Grid.toRows)
private def box12133_14_gram100_run0 : Option (Grid 12) := box12133_14_gram100_run0Rows.map Grid.ofRows
private theorem box12133_14_gram100_run0_eq : (box12133_14_gram98_right.bind (run row12133Orientation.signs 20 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b393814381908140818031)) = box12133_14_gram100_run0 := by decide +kernel

private theorem box12133_14_gram100_run : box12133_14_gram98_right.bind (run row12133Orientation.signs 20 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b393814381908140818031) = box12133_14_gram100_run0 :=
  box12133_14_gram100_run0_eq

def box12133_14_gram100 : Tree 12 := .close 20 0x21b0b1802130b210321021b3b0626032b23132404210b398b198b09842b393814381908140818031
private theorem box12133_14_gram100_checked : box12133_14_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram100_run (by decide +kernel)

def box12133_14_gram98 : Tree 12 := .split 0 0x0 1 8 (132061714218579) box12133_14_gram99 box12133_14_gram100
private theorem box12133_14_gram98_checked : box12133_14_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram98_run box12133_14_gram98_left_eq box12133_14_gram98_right_eq box12133_14_gram99_checked box12133_14_gram100_checked

def box12133_14_gram96 : Tree 12 := .split 24 0x324042102130324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081 1 10 (40062803476447) box12133_14_gram97 box12133_14_gram98
private theorem box12133_14_gram96_checked : box12133_14_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram96_run box12133_14_gram96_left_eq box12133_14_gram96_right_eq box12133_14_gram97_checked box12133_14_gram98_checked

private def box12133_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram95_right.bind (run row12133Orientation.signs 24 0xb08440b3b062603232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_14_gram101_run0 : Option (Grid 12) := box12133_14_gram101_run0Rows.map Grid.ofRows
private theorem box12133_14_gram101_run0_eq : (box12133_14_gram95_right.bind (run row12133Orientation.signs 24 0xb08440b3b062603232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130)) = box12133_14_gram101_run0 := by decide +kernel

private theorem box12133_14_gram101_run : box12133_14_gram95_right.bind (run row12133Orientation.signs 24 0xb08440b3b062603232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130) = box12133_14_gram101_run0 :=
  box12133_14_gram101_run0_eq

def box12133_14_gram101 : Tree 12 := .close 24 0xb08440b3b062603232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_14_gram101_checked : box12133_14_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram101_run (by decide +kernel)

def box12133_14_gram95 : Tree 12 := .split 23 0x3240421021303240421021303240421021303240421021303240421042a190819031938493814381408187318031 4 8 (47559797576208) box12133_14_gram96 box12133_14_gram101
private theorem box12133_14_gram95_checked : box12133_14_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram95_run box12133_14_gram95_left_eq box12133_14_gram95_right_eq box12133_14_gram96_checked box12133_14_gram101_checked

private def box12133_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram94_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_14_gram102_run0 : Option (Grid 12) := box12133_14_gram102_run0Rows.map Grid.ofRows
private theorem box12133_14_gram102_run0_eq : (box12133_14_gram94_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_14_gram102_run0 := by decide +kernel

private theorem box12133_14_gram102_run : box12133_14_gram94_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_14_gram102_run0 :=
  box12133_14_gram102_run0_eq

private def box12133_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram102_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram102_left : Option (Grid 12) := box12133_14_gram102_leftRows.map Grid.ofRows
private theorem box12133_14_gram102_left_eq : splitChild? row12133Orientation.signs box12133_14_gram102_run0 0 0 4 8 (47559797576208) false = box12133_14_gram102_left := by decide +kernel

private def box12133_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram102_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram102_right : Option (Grid 12) := box12133_14_gram102_rightRows.map Grid.ofRows
private theorem box12133_14_gram102_right_eq : splitChild? row12133Orientation.signs box12133_14_gram102_run0 0 0 4 8 (47559797576208) true = box12133_14_gram102_right := by decide +kernel

private def box12133_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram102_left.bind (run row12133Orientation.signs 6 0x9031b498b198938491844381))).map Grid.toRows)
private def box12133_14_gram103_run0 : Option (Grid 12) := box12133_14_gram103_run0Rows.map Grid.ofRows
private theorem box12133_14_gram103_run0_eq : (box12133_14_gram102_left.bind (run row12133Orientation.signs 6 0x9031b498b198938491844381)) = box12133_14_gram103_run0 := by decide +kernel

private theorem box12133_14_gram103_run : box12133_14_gram102_left.bind (run row12133Orientation.signs 6 0x9031b498b198938491844381) = box12133_14_gram103_run0 :=
  box12133_14_gram103_run0_eq

private def box12133_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram103_run0 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram103_left : Option (Grid 12) := box12133_14_gram103_leftRows.map Grid.ofRows
private theorem box12133_14_gram103_left_eq : splitChild? row12133Orientation.signs box12133_14_gram103_run0 0 0 1 10 (40062803476447) false = box12133_14_gram103_left := by decide +kernel

private def box12133_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram103_run0 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram103_right : Option (Grid 12) := box12133_14_gram103_rightRows.map Grid.ofRows
private theorem box12133_14_gram103_right_eq : splitChild? row12133Orientation.signs box12133_14_gram103_run0 0 0 1 10 (40062803476447) true = box12133_14_gram103_right := by decide +kernel

private def box12133_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram103_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841))).map Grid.toRows)
private def box12133_14_gram104_run0 : Option (Grid 12) := box12133_14_gram104_run0Rows.map Grid.ofRows
private theorem box12133_14_gram104_run0_eq : (box12133_14_gram103_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841)) = box12133_14_gram104_run0 := by decide +kernel

private theorem box12133_14_gram104_run : box12133_14_gram103_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841) = box12133_14_gram104_run0 :=
  box12133_14_gram104_run0_eq

private def box12133_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram104_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram104_left : Option (Grid 12) := box12133_14_gram104_leftRows.map Grid.ofRows
private theorem box12133_14_gram104_left_eq : splitChild? row12133Orientation.signs box12133_14_gram104_run0 0 0 1 8 (154138202082558) false = box12133_14_gram104_left := by decide +kernel

private def box12133_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram104_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram104_right : Option (Grid 12) := box12133_14_gram104_rightRows.map Grid.ofRows
private theorem box12133_14_gram104_right_eq : splitChild? row12133Orientation.signs box12133_14_gram104_run0 0 0 1 8 (154138202082558) true = box12133_14_gram104_right := by decide +kernel

private def box12133_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram104_left.bind (run row12133Orientation.signs 32 0x80b990b8b062b231324021304210321021b742b36072b2313240213072b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031))).map Grid.toRows)
private def box12133_14_gram105_run0 : Option (Grid 12) := box12133_14_gram105_run0Rows.map Grid.ofRows
private theorem box12133_14_gram105_run0_eq : (box12133_14_gram104_left.bind (run row12133Orientation.signs 32 0x80b990b8b062b231324021304210321021b742b36072b2313240213072b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031)) = box12133_14_gram105_run0 := by decide +kernel

private def box12133_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram105_run0.bind (run row12133Orientation.signs 2 0x80b990b8))).map Grid.toRows)
private def box12133_14_gram105_run32 : Option (Grid 12) := box12133_14_gram105_run32Rows.map Grid.ofRows
private theorem box12133_14_gram105_run32_eq : (box12133_14_gram105_run0.bind (run row12133Orientation.signs 2 0x80b990b8)) = box12133_14_gram105_run32 := by decide +kernel

private theorem box12133_14_gram105_run : box12133_14_gram104_left.bind (run row12133Orientation.signs 34 0x80b990b8b062b231324021304210321021b742b36072b2313240213072b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031) = box12133_14_gram105_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x80b990b8b062b231324021304210321021b742b36072b2313240213072b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031 box12133_14_gram105_run0_eq (box12133_14_gram105_run32_eq)

def box12133_14_gram105 : Tree 12 := .close 34 0x80b990b8b062b231324021304210321021b742b36072b2313240213072b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031
private theorem box12133_14_gram105_checked : box12133_14_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram105_run (by decide +kernel)

private def box12133_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram104_right.bind (run row12133Orientation.signs 26 0xb062603232b1b2312130321021b33240421042b33240213042b332404210b3984031b198b09893849184b4819381438140818031))).map Grid.toRows)
private def box12133_14_gram106_run0 : Option (Grid 12) := box12133_14_gram106_run0Rows.map Grid.ofRows
private theorem box12133_14_gram106_run0_eq : (box12133_14_gram104_right.bind (run row12133Orientation.signs 26 0xb062603232b1b2312130321021b33240421042b33240213042b332404210b3984031b198b09893849184b4819381438140818031)) = box12133_14_gram106_run0 := by decide +kernel

private theorem box12133_14_gram106_run : box12133_14_gram104_right.bind (run row12133Orientation.signs 26 0xb062603232b1b2312130321021b33240421042b33240213042b332404210b3984031b198b09893849184b4819381438140818031) = box12133_14_gram106_run0 :=
  box12133_14_gram106_run0_eq

def box12133_14_gram106 : Tree 12 := .close 26 0xb062603232b1b2312130321021b33240421042b33240213042b332404210b3984031b198b09893849184b4819381438140818031
private theorem box12133_14_gram106_checked : box12133_14_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram106_run (by decide +kernel)

def box12133_14_gram104 : Tree 12 := .split 3 0x42a1ba81a841 1 8 (154138202082558) box12133_14_gram105 box12133_14_gram106
private theorem box12133_14_gram104_checked : box12133_14_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram104_run box12133_14_gram104_left_eq box12133_14_gram104_right_eq box12133_14_gram105_checked box12133_14_gram106_checked

private def box12133_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram103_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram107_run0 : Option (Grid 12) := box12133_14_gram107_run0Rows.map Grid.ofRows
private theorem box12133_14_gram107_run0_eq : (box12133_14_gram103_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram107_run0 := by decide +kernel

private theorem box12133_14_gram107_run : box12133_14_gram103_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram107_run0 :=
  box12133_14_gram107_run0_eq

private def box12133_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram107_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram107_left : Option (Grid 12) := box12133_14_gram107_leftRows.map Grid.ofRows
private theorem box12133_14_gram107_left_eq : splitChild? row12133Orientation.signs box12133_14_gram107_run0 0 0 1 8 (154138202082558) false = box12133_14_gram107_left := by decide +kernel

private def box12133_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram107_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram107_right : Option (Grid 12) := box12133_14_gram107_rightRows.map Grid.ofRows
private theorem box12133_14_gram107_right_eq : splitChild? row12133Orientation.signs box12133_14_gram107_run0 0 0 1 8 (154138202082558) true = box12133_14_gram107_right := by decide +kernel

private def box12133_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram107_left.bind (run row12133Orientation.signs 21 0xb3212130321021b3324042b33240421042b342a1b2312130b48132404210b398b1989381438140818031))).map Grid.toRows)
private def box12133_14_gram108_run0 : Option (Grid 12) := box12133_14_gram108_run0Rows.map Grid.ofRows
private theorem box12133_14_gram108_run0_eq : (box12133_14_gram107_left.bind (run row12133Orientation.signs 21 0xb3212130321021b3324042b33240421042b342a1b2312130b48132404210b398b1989381438140818031)) = box12133_14_gram108_run0 := by decide +kernel

private theorem box12133_14_gram108_run : box12133_14_gram107_left.bind (run row12133Orientation.signs 21 0xb3212130321021b3324042b33240421042b342a1b2312130b48132404210b398b1989381438140818031) = box12133_14_gram108_run0 :=
  box12133_14_gram108_run0_eq

def box12133_14_gram108 : Tree 12 := .close 21 0xb3212130321021b3324042b33240421042b342a1b2312130b48132404210b398b1989381438140818031
private theorem box12133_14_gram108_checked : box12133_14_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram108_run (by decide +kernel)

private def box12133_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram107_right.bind (run row12133Orientation.signs 25 0xb0626032b231b0312130321021b3324042b33240421042a1213032404210b398b48193814031b19893849184438140818031))).map Grid.toRows)
private def box12133_14_gram109_run0 : Option (Grid 12) := box12133_14_gram109_run0Rows.map Grid.ofRows
private theorem box12133_14_gram109_run0_eq : (box12133_14_gram107_right.bind (run row12133Orientation.signs 25 0xb0626032b231b0312130321021b3324042b33240421042a1213032404210b398b48193814031b19893849184438140818031)) = box12133_14_gram109_run0 := by decide +kernel

private theorem box12133_14_gram109_run : box12133_14_gram107_right.bind (run row12133Orientation.signs 25 0xb0626032b231b0312130321021b3324042b33240421042a1213032404210b398b48193814031b19893849184438140818031) = box12133_14_gram109_run0 :=
  box12133_14_gram109_run0_eq

def box12133_14_gram109 : Tree 12 := .close 25 0xb0626032b231b0312130321021b3324042b33240421042a1213032404210b398b48193814031b19893849184438140818031
private theorem box12133_14_gram109_checked : box12133_14_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram109_run (by decide +kernel)

def box12133_14_gram107 : Tree 12 := .split 1 0x42a1 1 8 (154138202082558) box12133_14_gram108 box12133_14_gram109
private theorem box12133_14_gram107_checked : box12133_14_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram107_run box12133_14_gram107_left_eq box12133_14_gram107_right_eq box12133_14_gram108_checked box12133_14_gram109_checked

def box12133_14_gram103 : Tree 12 := .split 6 0x9031b498b198938491844381 1 10 (40062803476447) box12133_14_gram104 box12133_14_gram107
private theorem box12133_14_gram103_checked : box12133_14_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram103_run box12133_14_gram103_left_eq box12133_14_gram103_right_eq box12133_14_gram104_checked box12133_14_gram107_checked

private def box12133_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram102_right.bind (run row12133Orientation.signs 7 0x87b3b580b384b084b49843814081))).map Grid.toRows)
private def box12133_14_gram110_run0 : Option (Grid 12) := box12133_14_gram110_run0Rows.map Grid.ofRows
private theorem box12133_14_gram110_run0_eq : (box12133_14_gram102_right.bind (run row12133Orientation.signs 7 0x87b3b580b384b084b49843814081)) = box12133_14_gram110_run0 := by decide +kernel

private theorem box12133_14_gram110_run : box12133_14_gram102_right.bind (run row12133Orientation.signs 7 0x87b3b580b384b084b49843814081) = box12133_14_gram110_run0 :=
  box12133_14_gram110_run0_eq

private def box12133_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram110_run0 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram110_left : Option (Grid 12) := box12133_14_gram110_leftRows.map Grid.ofRows
private theorem box12133_14_gram110_left_eq : splitChild? row12133Orientation.signs box12133_14_gram110_run0 0 0 1 10 (40062803476447) false = box12133_14_gram110_left := by decide +kernel

private def box12133_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram110_run0 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram110_right : Option (Grid 12) := box12133_14_gram110_rightRows.map Grid.ofRows
private theorem box12133_14_gram110_right_eq : splitChild? row12133Orientation.signs box12133_14_gram110_run0 0 0 1 10 (40062803476447) true = box12133_14_gram110_right := by decide +kernel

private def box12133_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram110_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram111_run0 : Option (Grid 12) := box12133_14_gram111_run0Rows.map Grid.ofRows
private theorem box12133_14_gram111_run0_eq : (box12133_14_gram110_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram111_run0 := by decide +kernel

private theorem box12133_14_gram111_run : box12133_14_gram110_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram111_run0 :=
  box12133_14_gram111_run0_eq

private def box12133_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram111_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram111_left : Option (Grid 12) := box12133_14_gram111_leftRows.map Grid.ofRows
private theorem box12133_14_gram111_left_eq : splitChild? row12133Orientation.signs box12133_14_gram111_run0 0 0 1 8 (154138202082558) false = box12133_14_gram111_left := by decide +kernel

private def box12133_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram111_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram111_right : Option (Grid 12) := box12133_14_gram111_rightRows.map Grid.ofRows
private theorem box12133_14_gram111_right_eq : splitChild? row12133Orientation.signs box12133_14_gram111_run0 0 0 1 8 (154138202082558) true = box12133_14_gram111_right := by decide +kernel

private def box12133_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram111_left.bind (run row12133Orientation.signs 26 0xb07670836072b7a187a172b6ba8587b370b3b7a1b731b231b58032404210b198ba85ba84b3849184b08443814081a871a8418031))).map Grid.toRows)
private def box12133_14_gram112_run0 : Option (Grid 12) := box12133_14_gram112_run0Rows.map Grid.ofRows
private theorem box12133_14_gram112_run0_eq : (box12133_14_gram111_left.bind (run row12133Orientation.signs 26 0xb07670836072b7a187a172b6ba8587b370b3b7a1b731b231b58032404210b198ba85ba84b3849184b08443814081a871a8418031)) = box12133_14_gram112_run0 := by decide +kernel

private theorem box12133_14_gram112_run : box12133_14_gram111_left.bind (run row12133Orientation.signs 26 0xb07670836072b7a187a172b6ba8587b370b3b7a1b731b231b58032404210b198ba85ba84b3849184b08443814081a871a8418031) = box12133_14_gram112_run0 :=
  box12133_14_gram112_run0_eq

def box12133_14_gram112 : Tree 12 := .close 26 0xb07670836072b7a187a172b6ba8587b370b3b7a1b731b231b58032404210b198ba85ba84b3849184b08443814081a871a8418031
private theorem box12133_14_gram112_checked : box12133_14_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram111_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram112_run (by decide +kernel)

private def box12133_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram111_right.bind (run row12133Orientation.signs 18 0xb0626032b2312130321021b33240421042b3213032404210b198b384b184438140818031))).map Grid.toRows)
private def box12133_14_gram113_run0 : Option (Grid 12) := box12133_14_gram113_run0Rows.map Grid.ofRows
private theorem box12133_14_gram113_run0_eq : (box12133_14_gram111_right.bind (run row12133Orientation.signs 18 0xb0626032b2312130321021b33240421042b3213032404210b198b384b184438140818031)) = box12133_14_gram113_run0 := by decide +kernel

private theorem box12133_14_gram113_run : box12133_14_gram111_right.bind (run row12133Orientation.signs 18 0xb0626032b2312130321021b33240421042b3213032404210b198b384b184438140818031) = box12133_14_gram113_run0 :=
  box12133_14_gram113_run0_eq

def box12133_14_gram113 : Tree 12 := .close 18 0xb0626032b2312130321021b33240421042b3213032404210b198b384b184438140818031
private theorem box12133_14_gram113_checked : box12133_14_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram111_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram113_run (by decide +kernel)

def box12133_14_gram111 : Tree 12 := .split 1 0x42a1 1 8 (154138202082558) box12133_14_gram112 box12133_14_gram113
private theorem box12133_14_gram111_checked : box12133_14_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram110_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram111_run box12133_14_gram111_left_eq box12133_14_gram111_right_eq box12133_14_gram112_checked box12133_14_gram113_checked

private def box12133_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram110_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram114_run0 : Option (Grid 12) := box12133_14_gram114_run0Rows.map Grid.ofRows
private theorem box12133_14_gram114_run0_eq : (box12133_14_gram110_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram114_run0 := by decide +kernel

private theorem box12133_14_gram114_run : box12133_14_gram110_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram114_run0 :=
  box12133_14_gram114_run0_eq

private def box12133_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram114_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram114_left : Option (Grid 12) := box12133_14_gram114_leftRows.map Grid.ofRows
private theorem box12133_14_gram114_left_eq : splitChild? row12133Orientation.signs box12133_14_gram114_run0 0 0 1 8 (154138202082558) false = box12133_14_gram114_left := by decide +kernel

private def box12133_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram114_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram114_right : Option (Grid 12) := box12133_14_gram114_rightRows.map Grid.ofRows
private theorem box12133_14_gram114_right_eq : splitChild? row12133Orientation.signs box12133_14_gram114_run0 0 0 1 8 (154138202082558) true = box12133_14_gram114_right := by decide +kernel

private def box12133_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram114_left.bind (run row12133Orientation.signs 15 0xb3212130321021b332402140213042b332404210b1989184438140818031))).map Grid.toRows)
private def box12133_14_gram115_run0 : Option (Grid 12) := box12133_14_gram115_run0Rows.map Grid.ofRows
private theorem box12133_14_gram115_run0_eq : (box12133_14_gram114_left.bind (run row12133Orientation.signs 15 0xb3212130321021b332402140213042b332404210b1989184438140818031)) = box12133_14_gram115_run0 := by decide +kernel

private theorem box12133_14_gram115_run : box12133_14_gram114_left.bind (run row12133Orientation.signs 15 0xb3212130321021b332402140213042b332404210b1989184438140818031) = box12133_14_gram115_run0 :=
  box12133_14_gram115_run0_eq

def box12133_14_gram115 : Tree 12 := .close 15 0xb3212130321021b332402140213042b332404210b1989184438140818031
private theorem box12133_14_gram115_checked : box12133_14_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram115_run (by decide +kernel)

private def box12133_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram114_right.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b332402140421042b33240213042b332404210b198b384b184438140818031))).map Grid.toRows)
private def box12133_14_gram116_run0 : Option (Grid 12) := box12133_14_gram116_run0Rows.map Grid.ofRows
private theorem box12133_14_gram116_run0_eq : (box12133_14_gram114_right.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b332402140421042b33240213042b332404210b198b384b184438140818031)) = box12133_14_gram116_run0 := by decide +kernel

private theorem box12133_14_gram116_run : box12133_14_gram114_right.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b332402140421042b33240213042b332404210b198b384b184438140818031) = box12133_14_gram116_run0 :=
  box12133_14_gram116_run0_eq

def box12133_14_gram116 : Tree 12 := .close 21 0xb0626032b2312130321021b332402140421042b33240213042b332404210b198b384b184438140818031
private theorem box12133_14_gram116_checked : box12133_14_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram116_run (by decide +kernel)

def box12133_14_gram114 : Tree 12 := .split 1 0x42a1 1 8 (154138202082558) box12133_14_gram115 box12133_14_gram116
private theorem box12133_14_gram114_checked : box12133_14_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram114_run box12133_14_gram114_left_eq box12133_14_gram114_right_eq box12133_14_gram115_checked box12133_14_gram116_checked

def box12133_14_gram110 : Tree 12 := .split 7 0x87b3b580b384b084b49843814081 1 10 (40062803476447) box12133_14_gram111 box12133_14_gram114
private theorem box12133_14_gram110_checked : box12133_14_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram110_run box12133_14_gram110_left_eq box12133_14_gram110_right_eq box12133_14_gram111_checked box12133_14_gram114_checked

def box12133_14_gram102 : Tree 12 := .split 1 0x8031 4 8 (47559797576208) box12133_14_gram103 box12133_14_gram110
private theorem box12133_14_gram102_checked : box12133_14_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram102_run box12133_14_gram102_left_eq box12133_14_gram102_right_eq box12133_14_gram103_checked box12133_14_gram110_checked

def box12133_14_gram94 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram95 box12133_14_gram102
private theorem box12133_14_gram94_checked : box12133_14_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram94_run box12133_14_gram94_left_eq box12133_14_gram94_right_eq box12133_14_gram95_checked box12133_14_gram102_checked

private theorem box12133_14_gram117_run : box12133_14_gram93_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram93_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram93_right

private def box12133_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram93_right 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram117_left : Option (Grid 12) := box12133_14_gram117_leftRows.map Grid.ofRows
private theorem box12133_14_gram117_left_eq : splitChild? row12133Orientation.signs box12133_14_gram93_right 0 0 1 8 (143099958150569) false = box12133_14_gram117_left := by decide +kernel

private def box12133_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram93_right 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram117_right : Option (Grid 12) := box12133_14_gram117_rightRows.map Grid.ofRows
private theorem box12133_14_gram117_right_eq : splitChild? row12133Orientation.signs box12133_14_gram93_right 0 0 1 8 (143099958150569) true = box12133_14_gram117_right := by decide +kernel

private def box12133_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram117_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031))).map Grid.toRows)
private def box12133_14_gram118_run0 : Option (Grid 12) := box12133_14_gram118_run0Rows.map Grid.ofRows
private theorem box12133_14_gram118_run0_eq : (box12133_14_gram117_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031)) = box12133_14_gram118_run0 := by decide +kernel

private theorem box12133_14_gram118_run : box12133_14_gram117_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031) = box12133_14_gram118_run0 :=
  box12133_14_gram118_run0_eq

private def box12133_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram118_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram118_left : Option (Grid 12) := box12133_14_gram118_leftRows.map Grid.ofRows
private theorem box12133_14_gram118_left_eq : splitChild? row12133Orientation.signs box12133_14_gram118_run0 0 0 4 8 (47559797576208) false = box12133_14_gram118_left := by decide +kernel

private def box12133_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram118_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram118_right : Option (Grid 12) := box12133_14_gram118_rightRows.map Grid.ofRows
private theorem box12133_14_gram118_right_eq : splitChild? row12133Orientation.signs box12133_14_gram118_run0 0 0 4 8 (47559797576208) true = box12133_14_gram118_right := by decide +kernel

private def box12133_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram118_left.bind (run row12133Orientation.signs 9 0x54b8b580b498b198b0989184908443814081))).map Grid.toRows)
private def box12133_14_gram119_run0 : Option (Grid 12) := box12133_14_gram119_run0Rows.map Grid.ofRows
private theorem box12133_14_gram119_run0_eq : (box12133_14_gram118_left.bind (run row12133Orientation.signs 9 0x54b8b580b498b198b0989184908443814081)) = box12133_14_gram119_run0 := by decide +kernel

private theorem box12133_14_gram119_run : box12133_14_gram118_left.bind (run row12133Orientation.signs 9 0x54b8b580b498b198b0989184908443814081) = box12133_14_gram119_run0 :=
  box12133_14_gram119_run0_eq

private def box12133_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram119_run0 0 0 1 10 (62631685911921) false).map Grid.toRows)
private def box12133_14_gram119_left : Option (Grid 12) := box12133_14_gram119_leftRows.map Grid.ofRows
private theorem box12133_14_gram119_left_eq : splitChild? row12133Orientation.signs box12133_14_gram119_run0 0 0 1 10 (62631685911921) false = box12133_14_gram119_left := by decide +kernel

private def box12133_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram119_run0 0 0 1 10 (62631685911921) true).map Grid.toRows)
private def box12133_14_gram119_right : Option (Grid 12) := box12133_14_gram119_rightRows.map Grid.ofRows
private theorem box12133_14_gram119_right_eq : splitChild? row12133Orientation.signs box12133_14_gram119_run0 0 0 1 10 (62631685911921) true = box12133_14_gram119_right := by decide +kernel

private def box12133_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram119_left.bind (run row12133Orientation.signs 9 0x3240421021303240421021303240421042a1))).map Grid.toRows)
private def box12133_14_gram120_run0 : Option (Grid 12) := box12133_14_gram120_run0Rows.map Grid.ofRows
private theorem box12133_14_gram120_run0_eq : (box12133_14_gram119_left.bind (run row12133Orientation.signs 9 0x3240421021303240421021303240421042a1)) = box12133_14_gram120_run0 := by decide +kernel

private theorem box12133_14_gram120_run : box12133_14_gram119_left.bind (run row12133Orientation.signs 9 0x3240421021303240421021303240421042a1) = box12133_14_gram120_run0 :=
  box12133_14_gram120_run0_eq

private def box12133_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram120_run0 0 0 1 8 (132061714218579) false).map Grid.toRows)
private def box12133_14_gram120_left : Option (Grid 12) := box12133_14_gram120_leftRows.map Grid.ofRows
private theorem box12133_14_gram120_left_eq : splitChild? row12133Orientation.signs box12133_14_gram120_run0 0 0 1 8 (132061714218579) false = box12133_14_gram120_left := by decide +kernel

private def box12133_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram120_run0 0 0 1 8 (132061714218579) true).map Grid.toRows)
private def box12133_14_gram120_right : Option (Grid 12) := box12133_14_gram120_rightRows.map Grid.ofRows
private theorem box12133_14_gram120_right_eq : splitChild? row12133Orientation.signs box12133_14_gram120_run0 0 0 1 8 (132061714218579) true = box12133_14_gram120_right := by decide +kernel

private def box12133_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram120_left.bind (run row12133Orientation.signs 23 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b09842a1ba8190814081a84180312130))).map Grid.toRows)
private def box12133_14_gram121_run0 : Option (Grid 12) := box12133_14_gram121_run0Rows.map Grid.ofRows
private theorem box12133_14_gram121_run0_eq : (box12133_14_gram120_left.bind (run row12133Orientation.signs 23 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b09842a1ba8190814081a84180312130)) = box12133_14_gram121_run0 := by decide +kernel

private theorem box12133_14_gram121_run : box12133_14_gram120_left.bind (run row12133Orientation.signs 23 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b09842a1ba8190814081a84180312130) = box12133_14_gram121_run0 :=
  box12133_14_gram121_run0_eq

def box12133_14_gram121 : Tree 12 := .close 23 0xba71b731ba21b3212130321021baba85a285ba71b731b58082404210b198b09842a1ba8190814081a84180312130
private theorem box12133_14_gram121_checked : box12133_14_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram121_run (by decide +kernel)

private def box12133_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram120_right.bind (run row12133Orientation.signs 28 0x21b0b1802130b210321021b3b0626032b2313240213042b332404210b398b198b09893849184908442a1b481938143819081408180312130))).map Grid.toRows)
private def box12133_14_gram122_run0 : Option (Grid 12) := box12133_14_gram122_run0Rows.map Grid.ofRows
private theorem box12133_14_gram122_run0_eq : (box12133_14_gram120_right.bind (run row12133Orientation.signs 28 0x21b0b1802130b210321021b3b0626032b2313240213042b332404210b398b198b09893849184908442a1b481938143819081408180312130)) = box12133_14_gram122_run0 := by decide +kernel

private theorem box12133_14_gram122_run : box12133_14_gram120_right.bind (run row12133Orientation.signs 28 0x21b0b1802130b210321021b3b0626032b2313240213042b332404210b398b198b09893849184908442a1b481938143819081408180312130) = box12133_14_gram122_run0 :=
  box12133_14_gram122_run0_eq

def box12133_14_gram122 : Tree 12 := .close 28 0x21b0b1802130b210321021b3b0626032b2313240213042b332404210b398b198b09893849184908442a1b481938143819081408180312130
private theorem box12133_14_gram122_checked : box12133_14_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram122_run (by decide +kernel)

def box12133_14_gram120 : Tree 12 := .split 9 0x3240421021303240421021303240421042a1 1 8 (132061714218579) box12133_14_gram121 box12133_14_gram122
private theorem box12133_14_gram120_checked : box12133_14_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram120_run box12133_14_gram120_left_eq box12133_14_gram120_right_eq box12133_14_gram121_checked box12133_14_gram122_checked

private def box12133_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram119_right.bind (run row12133Orientation.signs 8 0x3240421042a121303240421051a442a1))).map Grid.toRows)
private def box12133_14_gram123_run0 : Option (Grid 12) := box12133_14_gram123_run0Rows.map Grid.ofRows
private theorem box12133_14_gram123_run0_eq : (box12133_14_gram119_right.bind (run row12133Orientation.signs 8 0x3240421042a121303240421051a442a1)) = box12133_14_gram123_run0 := by decide +kernel

private theorem box12133_14_gram123_run : box12133_14_gram119_right.bind (run row12133Orientation.signs 8 0x3240421042a121303240421051a442a1) = box12133_14_gram123_run0 :=
  box12133_14_gram123_run0_eq

private def box12133_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram123_run0 0 0 1 8 (132061714218579) false).map Grid.toRows)
private def box12133_14_gram123_left : Option (Grid 12) := box12133_14_gram123_leftRows.map Grid.ofRows
private theorem box12133_14_gram123_left_eq : splitChild? row12133Orientation.signs box12133_14_gram123_run0 0 0 1 8 (132061714218579) false = box12133_14_gram123_left := by decide +kernel

private def box12133_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram123_run0 0 0 1 8 (132061714218579) true).map Grid.toRows)
private def box12133_14_gram123_right : Option (Grid 12) := box12133_14_gram123_rightRows.map Grid.ofRows
private theorem box12133_14_gram123_right_eq : splitChild? row12133Orientation.signs box12133_14_gram123_run0 0 0 1 8 (132061714218579) true = box12133_14_gram123_right := by decide +kernel

private def box12133_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram123_left.bind (run row12133Orientation.signs 25 0x821082a521b3b1a2a2b12130321021baba85a285ba81b58082404210b398b198b0989384908442a190814081a84180312130))).map Grid.toRows)
private def box12133_14_gram124_run0 : Option (Grid 12) := box12133_14_gram124_run0Rows.map Grid.ofRows
private theorem box12133_14_gram124_run0_eq : (box12133_14_gram123_left.bind (run row12133Orientation.signs 25 0x821082a521b3b1a2a2b12130321021baba85a285ba81b58082404210b398b198b0989384908442a190814081a84180312130)) = box12133_14_gram124_run0 := by decide +kernel

private theorem box12133_14_gram124_run : box12133_14_gram123_left.bind (run row12133Orientation.signs 25 0x821082a521b3b1a2a2b12130321021baba85a285ba81b58082404210b398b198b0989384908442a190814081a84180312130) = box12133_14_gram124_run0 :=
  box12133_14_gram124_run0_eq

def box12133_14_gram124 : Tree 12 := .close 25 0x821082a521b3b1a2a2b12130321021baba85a285ba81b58082404210b398b198b0989384908442a190814081a84180312130
private theorem box12133_14_gram124_checked : box12133_14_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram124_run (by decide +kernel)

private def box12133_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram123_right.bind (run row12133Orientation.signs 32 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2b052b5a1b2a1a251a890213051a950a9b398ba85b5a1ba81b4819381a941a041324051b8b198b0985098ba8593849184908442a1438190814081a84180312130))).map Grid.toRows)
private def box12133_14_gram125_run0 : Option (Grid 12) := box12133_14_gram125_run0Rows.map Grid.ofRows
private theorem box12133_14_gram125_run0_eq : (box12133_14_gram123_right.bind (run row12133Orientation.signs 32 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2b052b5a1b2a1a251a890213051a950a9b398ba85b5a1ba81b4819381a941a041324051b8b198b0985098ba8593849184908442a1438190814081a84180312130)) = box12133_14_gram125_run0 := by decide +kernel

private def box12133_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram125_run0.bind (run row12133Orientation.signs 31 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2))).map Grid.toRows)
private def box12133_14_gram125_run32 : Option (Grid 12) := box12133_14_gram125_run32Rows.map Grid.ofRows
private theorem box12133_14_gram125_run32_eq : (box12133_14_gram125_run0.bind (run row12133Orientation.signs 31 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2)) = box12133_14_gram125_run32 := by decide +kernel

private theorem box12133_14_gram125_run : box12133_14_gram123_right.bind (run row12133Orientation.signs 63 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2b052b5a1b2a1a251a890213051a950a9b398ba85b5a1ba81b4819381a941a041324051b8b198b0985098ba8593849184908442a1438190814081a84180312130) = box12133_14_gram125_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2b052b5a1b2a1a251a890213051a950a9b398ba85b5a1ba81b4819381a941a041324051b8b198b0985098ba8593849184908442a1438190814081a84180312130 box12133_14_gram125_run0_eq (box12133_14_gram125_run32_eq)

def box12133_14_gram125 : Tree 12 := .close 63 0x6073706363b260b2b062603270a1b231b180324021304210321021baba85a08542b370b350b2b052b5a1b2a1a251a8902130321021ba50a9a095ba8550b2b052b5a1b2a1a251a890213051a950a9b398ba85b5a1ba81b4819381a941a041324051b8b198b0985098ba8593849184908442a1438190814081a84180312130
private theorem box12133_14_gram125_checked : box12133_14_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram125_run (by decide +kernel)

def box12133_14_gram123 : Tree 12 := .split 8 0x3240421042a121303240421051a442a1 1 8 (132061714218579) box12133_14_gram124 box12133_14_gram125
private theorem box12133_14_gram123_checked : box12133_14_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram123_run box12133_14_gram123_left_eq box12133_14_gram123_right_eq box12133_14_gram124_checked box12133_14_gram125_checked

def box12133_14_gram119 : Tree 12 := .split 9 0x54b8b580b498b198b0989184908443814081 1 10 (62631685911921) box12133_14_gram120 box12133_14_gram123
private theorem box12133_14_gram119_checked : box12133_14_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram119_run box12133_14_gram119_left_eq box12133_14_gram119_right_eq box12133_14_gram120_checked box12133_14_gram123_checked

private def box12133_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram118_right.bind (run row12133Orientation.signs 26 0xb32121303210b38421b3b24332402140432042b3324042a5421054b8b5802130b384b184b08432404210b498b19842a143814081))).map Grid.toRows)
private def box12133_14_gram126_run0 : Option (Grid 12) := box12133_14_gram126_run0Rows.map Grid.ofRows
private theorem box12133_14_gram126_run0_eq : (box12133_14_gram118_right.bind (run row12133Orientation.signs 26 0xb32121303210b38421b3b24332402140432042b3324042a5421054b8b5802130b384b184b08432404210b498b19842a143814081)) = box12133_14_gram126_run0 := by decide +kernel

private theorem box12133_14_gram126_run : box12133_14_gram118_right.bind (run row12133Orientation.signs 26 0xb32121303210b38421b3b24332402140432042b3324042a5421054b8b5802130b384b184b08432404210b498b19842a143814081) = box12133_14_gram126_run0 :=
  box12133_14_gram126_run0_eq

def box12133_14_gram126 : Tree 12 := .close 26 0xb32121303210b38421b3b24332402140432042b3324042a5421054b8b5802130b384b184b08432404210b498b19842a143814081
private theorem box12133_14_gram126_checked : box12133_14_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram126_run (by decide +kernel)

def box12133_14_gram118 : Tree 12 := .split 6 0x908190319384938143818031 4 8 (47559797576208) box12133_14_gram119 box12133_14_gram126
private theorem box12133_14_gram118_checked : box12133_14_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram118_run box12133_14_gram118_left_eq box12133_14_gram118_right_eq box12133_14_gram119_checked box12133_14_gram126_checked

private def box12133_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram117_right.bind (run row12133Orientation.signs 6 0x908190319384918443818031))).map Grid.toRows)
private def box12133_14_gram127_run0 : Option (Grid 12) := box12133_14_gram127_run0Rows.map Grid.ofRows
private theorem box12133_14_gram127_run0_eq : (box12133_14_gram117_right.bind (run row12133Orientation.signs 6 0x908190319384918443818031)) = box12133_14_gram127_run0 := by decide +kernel

private theorem box12133_14_gram127_run : box12133_14_gram117_right.bind (run row12133Orientation.signs 6 0x908190319384918443818031) = box12133_14_gram127_run0 :=
  box12133_14_gram127_run0_eq

private def box12133_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram127_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram127_left : Option (Grid 12) := box12133_14_gram127_leftRows.map Grid.ofRows
private theorem box12133_14_gram127_left_eq : splitChild? row12133Orientation.signs box12133_14_gram127_run0 0 0 4 8 (47559797576208) false = box12133_14_gram127_left := by decide +kernel

private def box12133_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram127_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram127_right : Option (Grid 12) := box12133_14_gram127_rightRows.map Grid.ofRows
private theorem box12133_14_gram127_right_eq : splitChild? row12133Orientation.signs box12133_14_gram127_run0 0 0 4 8 (47559797576208) true = box12133_14_gram127_right := by decide +kernel

private def box12133_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram127_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b098518390315398b4819381b19893849184))).map Grid.toRows)
private def box12133_14_gram128_run0 : Option (Grid 12) := box12133_14_gram128_run0Rows.map Grid.ofRows
private theorem box12133_14_gram128_run0_eq : (box12133_14_gram127_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b098518390315398b4819381b19893849184)) = box12133_14_gram128_run0 := by decide +kernel

private theorem box12133_14_gram128_run : box12133_14_gram127_left.bind (run row12133Orientation.signs 12 0x51a454b8b580b098518390315398b4819381b19893849184) = box12133_14_gram128_run0 :=
  box12133_14_gram128_run0_eq

private def box12133_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram128_run0 0 0 1 10 (62631685911921) false).map Grid.toRows)
private def box12133_14_gram128_left : Option (Grid 12) := box12133_14_gram128_leftRows.map Grid.ofRows
private theorem box12133_14_gram128_left_eq : splitChild? row12133Orientation.signs box12133_14_gram128_run0 0 0 1 10 (62631685911921) false = box12133_14_gram128_left := by decide +kernel

private def box12133_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram128_run0 0 0 1 10 (62631685911921) true).map Grid.toRows)
private def box12133_14_gram128_right : Option (Grid 12) := box12133_14_gram128_rightRows.map Grid.ofRows
private theorem box12133_14_gram128_right_eq : splitChild? row12133Orientation.signs box12133_14_gram128_run0 0 0 1 10 (62631685911921) true = box12133_14_gram128_right := by decide +kernel

private def box12133_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram128_left.bind (run row12133Orientation.signs 3 0x51a942a1a941))).map Grid.toRows)
private def box12133_14_gram129_run0 : Option (Grid 12) := box12133_14_gram129_run0Rows.map Grid.ofRows
private theorem box12133_14_gram129_run0_eq : (box12133_14_gram128_left.bind (run row12133Orientation.signs 3 0x51a942a1a941)) = box12133_14_gram129_run0 := by decide +kernel

private theorem box12133_14_gram129_run : box12133_14_gram128_left.bind (run row12133Orientation.signs 3 0x51a942a1a941) = box12133_14_gram129_run0 :=
  box12133_14_gram129_run0_eq

private def box12133_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram129_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram129_left : Option (Grid 12) := box12133_14_gram129_leftRows.map Grid.ofRows
private theorem box12133_14_gram129_left_eq : splitChild? row12133Orientation.signs box12133_14_gram129_run0 0 0 1 8 (154138202082558) false = box12133_14_gram129_left := by decide +kernel

private def box12133_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram129_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram129_right : Option (Grid 12) := box12133_14_gram129_rightRows.map Grid.ofRows
private theorem box12133_14_gram129_right_eq : splitChild? row12133Orientation.signs box12133_14_gram129_run0 0 0 1 8 (154138202082558) true = box12133_14_gram129_right := by decide +kernel

private def box12133_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram129_left.bind (run row12133Orientation.signs 24 0xb3212130321021b3321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b398b198938190814081a8418031))).map Grid.toRows)
private def box12133_14_gram130_run0 : Option (Grid 12) := box12133_14_gram130_run0Rows.map Grid.ofRows
private theorem box12133_14_gram130_run0_eq : (box12133_14_gram129_left.bind (run row12133Orientation.signs 24 0xb3212130321021b3321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b398b198938190814081a8418031)) = box12133_14_gram130_run0 := by decide +kernel

private theorem box12133_14_gram130_run : box12133_14_gram129_left.bind (run row12133Orientation.signs 24 0xb3212130321021b3321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b398b198938190814081a8418031) = box12133_14_gram130_run0 :=
  box12133_14_gram130_run0_eq

def box12133_14_gram130 : Tree 12 := .close 24 0xb3212130321021b3321021baba85b5a1a251a8902130ba85ba81a0413240421051b8b398b198938190814081a8418031
private theorem box12133_14_gram130_checked : box12133_14_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram130_run (by decide +kernel)

private def box12133_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram129_right.bind (run row12133Orientation.signs 19 0x931090b8b052b5a1b2a150a1ba819381ba51a04151b8b1985098ba85918490814081a8418031))).map Grid.toRows)
private def box12133_14_gram131_run0 : Option (Grid 12) := box12133_14_gram131_run0Rows.map Grid.ofRows
private theorem box12133_14_gram131_run0_eq : (box12133_14_gram129_right.bind (run row12133Orientation.signs 19 0x931090b8b052b5a1b2a150a1ba819381ba51a04151b8b1985098ba85918490814081a8418031)) = box12133_14_gram131_run0 := by decide +kernel

private theorem box12133_14_gram131_run : box12133_14_gram129_right.bind (run row12133Orientation.signs 19 0x931090b8b052b5a1b2a150a1ba819381ba51a04151b8b1985098ba85918490814081a8418031) = box12133_14_gram131_run0 :=
  box12133_14_gram131_run0_eq

def box12133_14_gram131 : Tree 12 := .close 19 0x931090b8b052b5a1b2a150a1ba819381ba51a04151b8b1985098ba85918490814081a8418031
private theorem box12133_14_gram131_checked : box12133_14_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram131_run (by decide +kernel)

def box12133_14_gram129 : Tree 12 := .split 3 0x51a942a1a941 1 8 (154138202082558) box12133_14_gram130 box12133_14_gram131
private theorem box12133_14_gram129_checked : box12133_14_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram129_run box12133_14_gram129_left_eq box12133_14_gram129_right_eq box12133_14_gram130_checked box12133_14_gram131_checked

private def box12133_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram128_right.bind (run row12133Orientation.signs 5 0xb581a25151a951a4a941))).map Grid.toRows)
private def box12133_14_gram132_run0 : Option (Grid 12) := box12133_14_gram132_run0Rows.map Grid.ofRows
private theorem box12133_14_gram132_run0_eq : (box12133_14_gram128_right.bind (run row12133Orientation.signs 5 0xb581a25151a951a4a941)) = box12133_14_gram132_run0 := by decide +kernel

private theorem box12133_14_gram132_run : box12133_14_gram128_right.bind (run row12133Orientation.signs 5 0xb581a25151a951a4a941) = box12133_14_gram132_run0 :=
  box12133_14_gram132_run0_eq

private def box12133_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram132_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram132_left : Option (Grid 12) := box12133_14_gram132_leftRows.map Grid.ofRows
private theorem box12133_14_gram132_left_eq : splitChild? row12133Orientation.signs box12133_14_gram132_run0 0 0 1 8 (154138202082558) false = box12133_14_gram132_left := by decide +kernel

private def box12133_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram132_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram132_right : Option (Grid 12) := box12133_14_gram132_rightRows.map Grid.ofRows
private theorem box12133_14_gram132_right_eq : splitChild? row12133Orientation.signs box12133_14_gram132_run0 0 0 1 8 (154138202082558) true = box12133_14_gram132_right := by decide +kernel

private def box12133_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram132_left.bind (run row12133Orientation.signs 20 0xb052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba85ba8190814081a8418031))).map Grid.toRows)
private def box12133_14_gram133_run0 : Option (Grid 12) := box12133_14_gram133_run0Rows.map Grid.ofRows
private theorem box12133_14_gram133_run0_eq : (box12133_14_gram132_left.bind (run row12133Orientation.signs 20 0xb052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba85ba8190814081a8418031)) = box12133_14_gram133_run0 := by decide +kernel

private theorem box12133_14_gram133_run : box12133_14_gram132_left.bind (run row12133Orientation.signs 20 0xb052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba85ba8190814081a8418031) = box12133_14_gram133_run0 :=
  box12133_14_gram133_run0_eq

def box12133_14_gram133 : Tree 12 := .close 20 0xb052b5a1b2a150a1ba81a251a0412130321021ba51b8b198b0985098ba85ba8190814081a8418031
private theorem box12133_14_gram133_checked : box12133_14_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram133_run (by decide +kernel)

private def box12133_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram132_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a04151b8b1985098ba854081a8418031))).map Grid.toRows)
private def box12133_14_gram134_run0 : Option (Grid 12) := box12133_14_gram134_run0Rows.map Grid.ofRows
private theorem box12133_14_gram134_run0_eq : (box12133_14_gram132_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a04151b8b1985098ba854081a8418031)) = box12133_14_gram134_run0 := by decide +kernel

private theorem box12133_14_gram134_run : box12133_14_gram132_right.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a04151b8b1985098ba854081a8418031) = box12133_14_gram134_run0 :=
  box12133_14_gram134_run0_eq

def box12133_14_gram134 : Tree 12 := .close 14 0xb052b5a1b2a150a1ba81ba51a04151b8b1985098ba854081a8418031
private theorem box12133_14_gram134_checked : box12133_14_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram134_run (by decide +kernel)

def box12133_14_gram132 : Tree 12 := .split 5 0xb581a25151a951a4a941 1 8 (154138202082558) box12133_14_gram133 box12133_14_gram134
private theorem box12133_14_gram132_checked : box12133_14_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram128_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram132_run box12133_14_gram132_left_eq box12133_14_gram132_right_eq box12133_14_gram133_checked box12133_14_gram134_checked

def box12133_14_gram128 : Tree 12 := .split 12 0x51a454b8b580b098518390315398b4819381b19893849184 1 10 (62631685911921) box12133_14_gram129 box12133_14_gram132
private theorem box12133_14_gram128_checked : box12133_14_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram128_run box12133_14_gram128_left_eq box12133_14_gram128_right_eq box12133_14_gram129_checked box12133_14_gram132_checked

private def box12133_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram127_right.bind (run row12133Orientation.signs 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841))).map Grid.toRows)
private def box12133_14_gram135_run0 : Option (Grid 12) := box12133_14_gram135_run0Rows.map Grid.ofRows
private theorem box12133_14_gram135_run0_eq : (box12133_14_gram127_right.bind (run row12133Orientation.signs 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841)) = box12133_14_gram135_run0 := by decide +kernel

private theorem box12133_14_gram135_run : box12133_14_gram127_right.bind (run row12133Orientation.signs 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841) = box12133_14_gram135_run0 :=
  box12133_14_gram135_run0_eq

private def box12133_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram135_run0 0 0 1 10 (62631685911921) false).map Grid.toRows)
private def box12133_14_gram135_left : Option (Grid 12) := box12133_14_gram135_leftRows.map Grid.ofRows
private theorem box12133_14_gram135_left_eq : splitChild? row12133Orientation.signs box12133_14_gram135_run0 0 0 1 10 (62631685911921) false = box12133_14_gram135_left := by decide +kernel

private def box12133_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram135_run0 0 0 1 10 (62631685911921) true).map Grid.toRows)
private def box12133_14_gram135_right : Option (Grid 12) := box12133_14_gram135_rightRows.map Grid.ofRows
private theorem box12133_14_gram135_right_eq : splitChild? row12133Orientation.signs box12133_14_gram135_run0 0 0 1 10 (62631685911921) true = box12133_14_gram135_right := by decide +kernel

private def box12133_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram135_left.bind (run row12133Orientation.signs 8 0xa25151a454b8b5a1ba41ba85ba84a841))).map Grid.toRows)
private def box12133_14_gram136_run0 : Option (Grid 12) := box12133_14_gram136_run0Rows.map Grid.ofRows
private theorem box12133_14_gram136_run0_eq : (box12133_14_gram135_left.bind (run row12133Orientation.signs 8 0xa25151a454b8b5a1ba41ba85ba84a841)) = box12133_14_gram136_run0 := by decide +kernel

private theorem box12133_14_gram136_run : box12133_14_gram135_left.bind (run row12133Orientation.signs 8 0xa25151a454b8b5a1ba41ba85ba84a841) = box12133_14_gram136_run0 :=
  box12133_14_gram136_run0_eq

private def box12133_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram136_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box12133_14_gram136_left : Option (Grid 12) := box12133_14_gram136_leftRows.map Grid.ofRows
private theorem box12133_14_gram136_left_eq : splitChild? row12133Orientation.signs box12133_14_gram136_run0 0 0 1 8 (154138202082558) false = box12133_14_gram136_left := by decide +kernel

private def box12133_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram136_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box12133_14_gram136_right : Option (Grid 12) := box12133_14_gram136_rightRows.map Grid.ofRows
private theorem box12133_14_gram136_right_eq : splitChild? row12133Orientation.signs box12133_14_gram136_run0 0 0 1 8 (154138202082558) true = box12133_14_gram136_right := by decide +kernel

private def box12133_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram136_left.bind (run row12133Orientation.signs 15 0xb3212130321021b3b1a2b2a1a2512130321021baba85b384b1844381a841))).map Grid.toRows)
private def box12133_14_gram137_run0 : Option (Grid 12) := box12133_14_gram137_run0Rows.map Grid.ofRows
private theorem box12133_14_gram137_run0_eq : (box12133_14_gram136_left.bind (run row12133Orientation.signs 15 0xb3212130321021b3b1a2b2a1a2512130321021baba85b384b1844381a841)) = box12133_14_gram137_run0 := by decide +kernel

private theorem box12133_14_gram137_run : box12133_14_gram136_left.bind (run row12133Orientation.signs 15 0xb3212130321021b3b1a2b2a1a2512130321021baba85b384b1844381a841) = box12133_14_gram137_run0 :=
  box12133_14_gram137_run0_eq

def box12133_14_gram137 : Tree 12 := .close 15 0xb3212130321021b3b1a2b2a1a2512130321021baba85b384b1844381a841
private theorem box12133_14_gram137_checked : box12133_14_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram136_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram137_run (by decide +kernel)

private def box12133_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram136_right.bind (run row12133Orientation.signs 16 0xa152a2b12130321021baa251ba412130321021bab198ba8591845183b581a841))).map Grid.toRows)
private def box12133_14_gram138_run0 : Option (Grid 12) := box12133_14_gram138_run0Rows.map Grid.ofRows
private theorem box12133_14_gram138_run0_eq : (box12133_14_gram136_right.bind (run row12133Orientation.signs 16 0xa152a2b12130321021baa251ba412130321021bab198ba8591845183b581a841)) = box12133_14_gram138_run0 := by decide +kernel

private theorem box12133_14_gram138_run : box12133_14_gram136_right.bind (run row12133Orientation.signs 16 0xa152a2b12130321021baa251ba412130321021bab198ba8591845183b581a841) = box12133_14_gram138_run0 :=
  box12133_14_gram138_run0_eq

def box12133_14_gram138 : Tree 12 := .close 16 0xa152a2b12130321021baa251ba412130321021bab198ba8591845183b581a841
private theorem box12133_14_gram138_checked : box12133_14_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram136_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram138_run (by decide +kernel)

def box12133_14_gram136 : Tree 12 := .split 8 0xa25151a454b8b5a1ba41ba85ba84a841 1 8 (154138202082558) box12133_14_gram137 box12133_14_gram138
private theorem box12133_14_gram136_checked : box12133_14_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram136_run box12133_14_gram136_left_eq box12133_14_gram136_right_eq box12133_14_gram137_checked box12133_14_gram138_checked

private def box12133_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram135_right.bind (run row12133Orientation.signs 25 0x841080b990b840b880b4908440b3b052b2a1b5815081a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a1ba41a841))).map Grid.toRows)
private def box12133_14_gram139_run0 : Option (Grid 12) := box12133_14_gram139_run0Rows.map Grid.ofRows
private theorem box12133_14_gram139_run0_eq : (box12133_14_gram135_right.bind (run row12133Orientation.signs 25 0x841080b990b840b880b4908440b3b052b2a1b5815081a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a1ba41a841)) = box12133_14_gram139_run0 := by decide +kernel

private theorem box12133_14_gram139_run : box12133_14_gram135_right.bind (run row12133Orientation.signs 25 0x841080b990b840b880b4908440b3b052b2a1b5815081a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a1ba41a841) = box12133_14_gram139_run0 :=
  box12133_14_gram139_run0_eq

def box12133_14_gram139 : Tree 12 := .close 25 0x841080b990b840b880b4908440b3b052b2a1b5815081a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a1ba41a841
private theorem box12133_14_gram139_checked : box12133_14_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram139_run (by decide +kernel)

def box12133_14_gram135 : Tree 12 := .split 17 0x51a454b8ba85b580ba84b384b184b0845183b4985398b1985098938443814081a841 1 10 (62631685911921) box12133_14_gram136 box12133_14_gram139
private theorem box12133_14_gram135_checked : box12133_14_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram135_run box12133_14_gram135_left_eq box12133_14_gram135_right_eq box12133_14_gram136_checked box12133_14_gram139_checked

def box12133_14_gram127 : Tree 12 := .split 6 0x908190319384918443818031 4 8 (47559797576208) box12133_14_gram128 box12133_14_gram135
private theorem box12133_14_gram127_checked : box12133_14_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram127_run box12133_14_gram127_left_eq box12133_14_gram127_right_eq box12133_14_gram128_checked box12133_14_gram135_checked

def box12133_14_gram117 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram118 box12133_14_gram127
private theorem box12133_14_gram117_checked : box12133_14_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram117_run box12133_14_gram117_left_eq box12133_14_gram117_right_eq box12133_14_gram118_checked box12133_14_gram127_checked

def box12133_14_gram93 : Tree 12 := .split 1 0x9184 1 10 (51347244694184) box12133_14_gram94 box12133_14_gram117
theorem box12133_14_gram93_checked : box12133_14_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram93_run box12133_14_gram93_left_eq box12133_14_gram93_right_eq box12133_14_gram94_checked box12133_14_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
