module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds

/-! # Gram checks for row 27702 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_1_gram2_run0 : Option (Grid 12) := box27702_1_gram2_run0Rows.map Grid.ofRows
private theorem box27702_1_gram2_run0_eq : (box27702_1_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_1_gram2_run0 := by decide +kernel

private theorem box27702_1_gram2_run : box27702_1_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_1_gram2_run0 :=
  box27702_1_gram2_run0_eq

private def box27702_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram2_run0 0 0 1 11 (59768838358014) false).map Grid.toRows)
private def box27702_1_gram2_left : Option (Grid 12) := box27702_1_gram2_leftRows.map Grid.ofRows
private theorem box27702_1_gram2_left_eq : splitChild? row27702Orientation.signs box27702_1_gram2_run0 0 0 1 11 (59768838358014) false = box27702_1_gram2_left := by decide +kernel

private def box27702_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram2_run0 0 0 1 11 (59768838358014) true).map Grid.toRows)
private def box27702_1_gram2_right : Option (Grid 12) := box27702_1_gram2_rightRows.map Grid.ofRows
private theorem box27702_1_gram2_right_eq : splitChild? row27702Orientation.signs box27702_1_gram2_run0 0 0 1 11 (59768838358014) true = box27702_1_gram2_right := by decide +kernel

private theorem box27702_1_gram3_run : box27702_1_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_1_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_1_gram2_left

private def box27702_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram2_left 0 0 3 11 (-163772071847991) false).map Grid.toRows)
private def box27702_1_gram3_left : Option (Grid 12) := box27702_1_gram3_leftRows.map Grid.ofRows
private theorem box27702_1_gram3_left_eq : splitChild? row27702Orientation.signs box27702_1_gram2_left 0 0 3 11 (-163772071847991) false = box27702_1_gram3_left := by decide +kernel

private def box27702_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram2_left 0 0 3 11 (-163772071847991) true).map Grid.toRows)
private def box27702_1_gram3_right : Option (Grid 12) := box27702_1_gram3_rightRows.map Grid.ofRows
private theorem box27702_1_gram3_right_eq : splitChild? row27702Orientation.signs box27702_1_gram2_left 0 0 3 11 (-163772071847991) true = box27702_1_gram3_right := by decide +kernel

private def box27702_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram3_left.bind (run row27702Orientation.signs 32 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863b06285baa3b8b3a58093ba83608363b9a3b842a7b3a598b386b3a4938093ba83a98363b9a3b8b3a598b3ba83a3b8b3a5ba83a953a3b8b3a8ba83ba5343b1b031))).map Grid.toRows)
private def box27702_1_gram4_run0 : Option (Grid 12) := box27702_1_gram4_run0Rows.map Grid.ofRows
private theorem box27702_1_gram4_run0_eq : (box27702_1_gram3_left.bind (run row27702Orientation.signs 32 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863b06285baa3b8b3a58093ba83608363b9a3b842a7b3a598b386b3a4938093ba83a98363b9a3b8b3a598b3ba83a3b8b3a5ba83a953a3b8b3a8ba83ba5343b1b031)) = box27702_1_gram4_run0 := by decide +kernel

private def box27702_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram4_run0.bind (run row27702Orientation.signs 32 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863))).map Grid.toRows)
private def box27702_1_gram4_run32 : Option (Grid 12) := box27702_1_gram4_run32Rows.map Grid.ofRows
private theorem box27702_1_gram4_run32_eq : (box27702_1_gram4_run0.bind (run row27702Orientation.signs 32 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863)) = box27702_1_gram4_run32 := by decide +kernel

private def box27702_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram4_run32.bind (run row27702Orientation.signs 3 0xa294a274a472))).map Grid.toRows)
private def box27702_1_gram4_run64 : Option (Grid 12) := box27702_1_gram4_run64Rows.map Grid.ofRows
private theorem box27702_1_gram4_run64_eq : (box27702_1_gram4_run32.bind (run row27702Orientation.signs 3 0xa294a274a472)) = box27702_1_gram4_run64 := by decide +kernel

private theorem box27702_1_gram4_run : box27702_1_gram3_left.bind (run row27702Orientation.signs 67 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863b06285baa3b8b3a58093ba83608363b9a3b842a7b3a598b386b3a4938093ba83a98363b9a3b8b3a598b3ba83a3b8b3a5ba83a953a3b8b3a8ba83ba5343b1b031) = box27702_1_gram4_run64 :=
  run_from_eq row27702Orientation.signs 32 35 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863b06285baa3b8b3a58093ba83608363b9a3b842a7b3a598b386b3a4938093ba83a98363b9a3b8b3a598b3ba83a3b8b3a5ba83a953a3b8b3a8ba83ba5343b1b031 box27702_1_gram4_run0_eq (run_from_eq row27702Orientation.signs 32 3 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863 box27702_1_gram4_run32_eq (box27702_1_gram4_run64_eq))

def box27702_1_gram4 : Tree 12 := .close 67 0xa294a274a472a4b0a2b092b042b0b490b260a0b360b2b062b26121606183608360b2b0a380a3a09461b3a493a983a953a0b186b963b9a3b853b8a1b8b3a598b3ba83a0839863b06285baa3b8b3a58093ba83608363b9a3b842a7b3a598b386b3a4938093ba83a98363b9a3b8b3a598b3ba83a3b8b3a5ba83a953a3b8b3a8ba83ba5343b1b031
private theorem box27702_1_gram4_checked : box27702_1_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram4_run (by decide +kernel)

private def box27702_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram3_right.bind (run row27702Orientation.signs 7 0xb08382a38093986363b9a3b898b3))).map Grid.toRows)
private def box27702_1_gram5_run0 : Option (Grid 12) := box27702_1_gram5_run0Rows.map Grid.ofRows
private theorem box27702_1_gram5_run0_eq : (box27702_1_gram3_right.bind (run row27702Orientation.signs 7 0xb08382a38093986363b9a3b898b3)) = box27702_1_gram5_run0 := by decide +kernel

private theorem box27702_1_gram5_run : box27702_1_gram3_right.bind (run row27702Orientation.signs 7 0xb08382a38093986363b9a3b898b3) = box27702_1_gram5_run0 :=
  box27702_1_gram5_run0_eq

private def box27702_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram5_run0 0 0 1 11 (37224786293827) false).map Grid.toRows)
private def box27702_1_gram5_left : Option (Grid 12) := box27702_1_gram5_leftRows.map Grid.ofRows
private theorem box27702_1_gram5_left_eq : splitChild? row27702Orientation.signs box27702_1_gram5_run0 0 0 1 11 (37224786293827) false = box27702_1_gram5_left := by decide +kernel

private def box27702_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram5_run0 0 0 1 11 (37224786293827) true).map Grid.toRows)
private def box27702_1_gram5_right : Option (Grid 12) := box27702_1_gram5_rightRows.map Grid.ofRows
private theorem box27702_1_gram5_right_eq : splitChild? row27702Orientation.signs box27702_1_gram5_run0 0 0 1 11 (37224786293827) true = box27702_1_gram5_right := by decide +kernel

private def box27702_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram5_left.bind (run row27702Orientation.signs 1 0x91b8))).map Grid.toRows)
private def box27702_1_gram6_run0 : Option (Grid 12) := box27702_1_gram6_run0Rows.map Grid.ofRows
private theorem box27702_1_gram6_run0_eq : (box27702_1_gram5_left.bind (run row27702Orientation.signs 1 0x91b8)) = box27702_1_gram6_run0 := by decide +kernel

private theorem box27702_1_gram6_run : box27702_1_gram5_left.bind (run row27702Orientation.signs 1 0x91b8) = box27702_1_gram6_run0 :=
  box27702_1_gram6_run0_eq

private def box27702_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram6_run0 0 0 3 11 (-143394730295797) false).map Grid.toRows)
private def box27702_1_gram6_left : Option (Grid 12) := box27702_1_gram6_leftRows.map Grid.ofRows
private theorem box27702_1_gram6_left_eq : splitChild? row27702Orientation.signs box27702_1_gram6_run0 0 0 3 11 (-143394730295797) false = box27702_1_gram6_left := by decide +kernel

private def box27702_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram6_run0 0 0 3 11 (-143394730295797) true).map Grid.toRows)
private def box27702_1_gram6_right : Option (Grid 12) := box27702_1_gram6_rightRows.map Grid.ofRows
private theorem box27702_1_gram6_right_eq : splitChild? row27702Orientation.signs box27702_1_gram6_run0 0 0 3 11 (-143394730295797) true = box27702_1_gram6_right := by decide +kernel

private def box27702_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram6_left.bind (run row27702Orientation.signs 18 0xb0626083a65386b9a3b891b861b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53))).map Grid.toRows)
private def box27702_1_gram7_run0 : Option (Grid 12) := box27702_1_gram7_run0Rows.map Grid.ofRows
private theorem box27702_1_gram7_run0_eq : (box27702_1_gram6_left.bind (run row27702Orientation.signs 18 0xb0626083a65386b9a3b891b861b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53)) = box27702_1_gram7_run0 := by decide +kernel

private theorem box27702_1_gram7_run : box27702_1_gram6_left.bind (run row27702Orientation.signs 18 0xb0626083a65386b9a3b891b861b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53) = box27702_1_gram7_run0 :=
  box27702_1_gram7_run0_eq

private def box27702_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram7_run0 0 0 1 11 (25952760261733) false).map Grid.toRows)
private def box27702_1_gram7_left : Option (Grid 12) := box27702_1_gram7_leftRows.map Grid.ofRows
private theorem box27702_1_gram7_left_eq : splitChild? row27702Orientation.signs box27702_1_gram7_run0 0 0 1 11 (25952760261733) false = box27702_1_gram7_left := by decide +kernel

private def box27702_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram7_run0 0 0 1 11 (25952760261733) true).map Grid.toRows)
private def box27702_1_gram7_right : Option (Grid 12) := box27702_1_gram7_rightRows.map Grid.ofRows
private theorem box27702_1_gram7_right_eq : splitChild? row27702Orientation.signs box27702_1_gram7_run0 0 0 1 11 (25952760261733) true = box27702_1_gram7_right := by decide +kernel

private def box27702_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram7_left.bind (run row27702Orientation.signs 16 0x42a7a26342b1b26121b03210b26121b0a49061b9a09591b3a08380b150b1b031))).map Grid.toRows)
private def box27702_1_gram8_run0 : Option (Grid 12) := box27702_1_gram8_run0Rows.map Grid.ofRows
private theorem box27702_1_gram8_run0_eq : (box27702_1_gram7_left.bind (run row27702Orientation.signs 16 0x42a7a26342b1b26121b03210b26121b0a49061b9a09591b3a08380b150b1b031)) = box27702_1_gram8_run0 := by decide +kernel

private theorem box27702_1_gram8_run : box27702_1_gram7_left.bind (run row27702Orientation.signs 16 0x42a7a26342b1b26121b03210b26121b0a49061b9a09591b3a08380b150b1b031) = box27702_1_gram8_run0 :=
  box27702_1_gram8_run0_eq

def box27702_1_gram8 : Tree 12 := .close 16 0x42a7a26342b1b26121b03210b26121b0a49061b9a09591b3a08380b150b1b031
private theorem box27702_1_gram8_checked : box27702_1_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram8_run (by decide +kernel)

private def box27702_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram7_right.bind (run row27702Orientation.signs 20 0xb42042a7a493a263b2614310321021b040b1b261619391b021b0b490b06261b3608343b180b1b031))).map Grid.toRows)
private def box27702_1_gram9_run0 : Option (Grid 12) := box27702_1_gram9_run0Rows.map Grid.ofRows
private theorem box27702_1_gram9_run0_eq : (box27702_1_gram7_right.bind (run row27702Orientation.signs 20 0xb42042a7a493a263b2614310321021b040b1b261619391b021b0b490b06261b3608343b180b1b031)) = box27702_1_gram9_run0 := by decide +kernel

private theorem box27702_1_gram9_run : box27702_1_gram7_right.bind (run row27702Orientation.signs 20 0xb42042a7a493a263b2614310321021b040b1b261619391b021b0b490b06261b3608343b180b1b031) = box27702_1_gram9_run0 :=
  box27702_1_gram9_run0_eq

def box27702_1_gram9 : Tree 12 := .close 20 0xb42042a7a493a263b2614310321021b040b1b261619391b021b0b490b06261b3608343b180b1b031
private theorem box27702_1_gram9_checked : box27702_1_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram9_run (by decide +kernel)

def box27702_1_gram7 : Tree 12 := .split 18 0xb0626083a65386b9a3b891b861b38093ba83a9839863a95363b9a3b8a6b598b365b3ba53 1 11 (25952760261733) box27702_1_gram8 box27702_1_gram9
private theorem box27702_1_gram7_checked : box27702_1_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram7_run box27702_1_gram7_left_eq box27702_1_gram7_right_eq box27702_1_gram8_checked box27702_1_gram9_checked

private def box27702_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram6_right.bind (run row27702Orientation.signs 24 0x42a7a4b3a28382b142b1b261213032b992b6b2636132b2613261321061b381936193986321b063b991b3ba8343b1b031))).map Grid.toRows)
private def box27702_1_gram10_run0 : Option (Grid 12) := box27702_1_gram10_run0Rows.map Grid.ofRows
private theorem box27702_1_gram10_run0_eq : (box27702_1_gram6_right.bind (run row27702Orientation.signs 24 0x42a7a4b3a28382b142b1b261213032b992b6b2636132b2613261321061b381936193986321b063b991b3ba8343b1b031)) = box27702_1_gram10_run0 := by decide +kernel

private theorem box27702_1_gram10_run : box27702_1_gram6_right.bind (run row27702Orientation.signs 24 0x42a7a4b3a28382b142b1b261213032b992b6b2636132b2613261321061b381936193986321b063b991b3ba8343b1b031) = box27702_1_gram10_run0 :=
  box27702_1_gram10_run0_eq

def box27702_1_gram10 : Tree 12 := .close 24 0x42a7a4b3a28382b142b1b261213032b992b6b2636132b2613261321061b381936193986321b063b991b3ba8343b1b031
private theorem box27702_1_gram10_checked : box27702_1_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram10_run (by decide +kernel)

def box27702_1_gram6 : Tree 12 := .split 1 0x91b8 3 11 (-143394730295797) box27702_1_gram7 box27702_1_gram10
private theorem box27702_1_gram6_checked : box27702_1_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram6_run box27702_1_gram6_left_eq box27702_1_gram6_right_eq box27702_1_gram7_checked box27702_1_gram10_checked

private theorem box27702_1_gram11_run : box27702_1_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_1_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_1_gram5_right

private def box27702_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram5_right 0 0 3 11 (-143394730295797) false).map Grid.toRows)
private def box27702_1_gram11_left : Option (Grid 12) := box27702_1_gram11_leftRows.map Grid.ofRows
private theorem box27702_1_gram11_left_eq : splitChild? row27702Orientation.signs box27702_1_gram5_right 0 0 3 11 (-143394730295797) false = box27702_1_gram11_left := by decide +kernel

private def box27702_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram5_right 0 0 3 11 (-143394730295797) true).map Grid.toRows)
private def box27702_1_gram11_right : Option (Grid 12) := box27702_1_gram11_rightRows.map Grid.ofRows
private theorem box27702_1_gram11_right_eq : splitChild? row27702Orientation.signs box27702_1_gram5_right 0 0 3 11 (-143394730295797) true = box27702_1_gram11_right := by decide +kernel

private def box27702_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram11_left.bind (run row27702Orientation.signs 32 0x6083b06280b16083b06280b16083b06280b150b16083b06280b16183b083608380b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b391b3ba83ba53b031))).map Grid.toRows)
private def box27702_1_gram12_run0 : Option (Grid 12) := box27702_1_gram12_run0Rows.map Grid.ofRows
private theorem box27702_1_gram12_run0_eq : (box27702_1_gram11_left.bind (run row27702Orientation.signs 32 0x6083b06280b16083b06280b16083b06280b150b16083b06280b16183b083608380b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b391b3ba83ba53b031)) = box27702_1_gram12_run0 := by decide +kernel

private def box27702_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram12_run0.bind (run row27702Orientation.signs 2 0x6083b062))).map Grid.toRows)
private def box27702_1_gram12_run32 : Option (Grid 12) := box27702_1_gram12_run32Rows.map Grid.ofRows
private theorem box27702_1_gram12_run32_eq : (box27702_1_gram12_run0.bind (run row27702Orientation.signs 2 0x6083b062)) = box27702_1_gram12_run32 := by decide +kernel

private theorem box27702_1_gram12_run : box27702_1_gram11_left.bind (run row27702Orientation.signs 34 0x6083b06280b16083b06280b16083b06280b150b16083b06280b16183b083608380b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b391b3ba83ba53b031) = box27702_1_gram12_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x6083b06280b16083b06280b16083b06280b150b16083b06280b16183b083608380b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b391b3ba83ba53b031 box27702_1_gram12_run0_eq (box27702_1_gram12_run32_eq)

private def box27702_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram12_run32 0 0 1 11 (48496812325920) false).map Grid.toRows)
private def box27702_1_gram12_left : Option (Grid 12) := box27702_1_gram12_leftRows.map Grid.ofRows
private theorem box27702_1_gram12_left_eq : splitChild? row27702Orientation.signs box27702_1_gram12_run32 0 0 1 11 (48496812325920) false = box27702_1_gram12_left := by decide +kernel

private def box27702_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram12_run32 0 0 1 11 (48496812325920) true).map Grid.toRows)
private def box27702_1_gram12_right : Option (Grid 12) := box27702_1_gram12_rightRows.map Grid.ofRows
private theorem box27702_1_gram12_right_eq : splitChild? row27702Orientation.signs box27702_1_gram12_run32 0 0 1 11 (48496812325920) true = box27702_1_gram12_right := by decide +kernel

private def box27702_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram12_left.bind (run row27702Orientation.signs 24 0xb261b2406140642042a7a493a263a953a653a253534152b042b0321060b2b06254b143b150b140b1b261b03121b05490))).map Grid.toRows)
private def box27702_1_gram13_run0 : Option (Grid 12) := box27702_1_gram13_run0Rows.map Grid.ofRows
private theorem box27702_1_gram13_run0_eq : (box27702_1_gram12_left.bind (run row27702Orientation.signs 24 0xb261b2406140642042a7a493a263a953a653a253534152b042b0321060b2b06254b143b150b140b1b261b03121b05490)) = box27702_1_gram13_run0 := by decide +kernel

private theorem box27702_1_gram13_run : box27702_1_gram12_left.bind (run row27702Orientation.signs 24 0xb261b2406140642042a7a493a263a953a653a253534152b042b0321060b2b06254b143b150b140b1b261b03121b05490) = box27702_1_gram13_run0 :=
  box27702_1_gram13_run0_eq

def box27702_1_gram13 : Tree 12 := .close 24 0xb261b2406140642042a7a493a263a953a653a253534152b042b0321060b2b06254b143b150b140b1b261b03121b05490
private theorem box27702_1_gram13_checked : box27702_1_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram13_run (by decide +kernel)

private def box27702_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram12_right.bind (run row27702Orientation.signs 27 0xa274a493a263a953a653a472a63265b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b39083a65360b243b180b1b031))).map Grid.toRows)
private def box27702_1_gram14_run0 : Option (Grid 12) := box27702_1_gram14_run0Rows.map Grid.ofRows
private theorem box27702_1_gram14_run0_eq : (box27702_1_gram12_right.bind (run row27702Orientation.signs 27 0xa274a493a263a953a653a472a63265b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b39083a65360b243b180b1b031)) = box27702_1_gram14_run0 := by decide +kernel

private theorem box27702_1_gram14_run : box27702_1_gram12_right.bind (run row27702Orientation.signs 27 0xa274a493a263a953a653a472a63265b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b39083a65360b243b180b1b031) = box27702_1_gram14_run0 :=
  box27702_1_gram14_run0_eq

def box27702_1_gram14 : Tree 12 := .close 27 0xa274a493a263a953a653a472a63265b1a2b142b1ba81b26142b061b021b0b490b260321021b6a1b561b39083a65360b243b180b1b031
private theorem box27702_1_gram14_checked : box27702_1_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram14_run (by decide +kernel)

def box27702_1_gram12 : Tree 12 := .split 34 0x6083b06280b16083b06280b16083b06280b150b16083b06280b16183b083608380b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b391b3ba83ba53b031 1 11 (48496812325920) box27702_1_gram13 box27702_1_gram14
private theorem box27702_1_gram12_checked : box27702_1_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram12_run box27702_1_gram12_left_eq box27702_1_gram12_right_eq box27702_1_gram13_checked box27702_1_gram14_checked

private def box27702_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram11_right.bind (run row27702Orientation.signs 8 0xb08361b3809386b963b9a6b598b365b3))).map Grid.toRows)
private def box27702_1_gram15_run0 : Option (Grid 12) := box27702_1_gram15_run0Rows.map Grid.ofRows
private theorem box27702_1_gram15_run0_eq : (box27702_1_gram11_right.bind (run row27702Orientation.signs 8 0xb08361b3809386b963b9a6b598b365b3)) = box27702_1_gram15_run0 := by decide +kernel

private theorem box27702_1_gram15_run : box27702_1_gram11_right.bind (run row27702Orientation.signs 8 0xb08361b3809386b963b9a6b598b365b3) = box27702_1_gram15_run0 :=
  box27702_1_gram15_run0_eq

private def box27702_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram15_run0 0 0 1 11 (48496812325920) false).map Grid.toRows)
private def box27702_1_gram15_left : Option (Grid 12) := box27702_1_gram15_leftRows.map Grid.ofRows
private theorem box27702_1_gram15_left_eq : splitChild? row27702Orientation.signs box27702_1_gram15_run0 0 0 1 11 (48496812325920) false = box27702_1_gram15_left := by decide +kernel

private def box27702_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram15_run0 0 0 1 11 (48496812325920) true).map Grid.toRows)
private def box27702_1_gram15_right : Option (Grid 12) := box27702_1_gram15_rightRows.map Grid.ofRows
private theorem box27702_1_gram15_right_eq : splitChild? row27702Orientation.signs box27702_1_gram15_run0 0 0 1 11 (48496812325920) true = box27702_1_gram15_right := by decide +kernel

private def box27702_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram15_left.bind (run row27702Orientation.signs 17 0x42a7a25352b142b152b021b0b263b261321061b991b321b091b8a4b343b150b1b031))).map Grid.toRows)
private def box27702_1_gram16_run0 : Option (Grid 12) := box27702_1_gram16_run0Rows.map Grid.ofRows
private theorem box27702_1_gram16_run0_eq : (box27702_1_gram15_left.bind (run row27702Orientation.signs 17 0x42a7a25352b142b152b021b0b263b261321061b991b321b091b8a4b343b150b1b031)) = box27702_1_gram16_run0 := by decide +kernel

private theorem box27702_1_gram16_run : box27702_1_gram15_left.bind (run row27702Orientation.signs 17 0x42a7a25352b142b152b021b0b263b261321061b991b321b091b8a4b343b150b1b031) = box27702_1_gram16_run0 :=
  box27702_1_gram16_run0_eq

def box27702_1_gram16 : Tree 12 := .close 17 0x42a7a25352b142b152b021b0b263b261321061b991b321b091b8a4b343b150b1b031
private theorem box27702_1_gram16_checked : box27702_1_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram16_run (by decide +kernel)

private def box27702_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram15_right.bind (run row27702Orientation.signs 8 0x534154b15490b08343b180b150b1b031))).map Grid.toRows)
private def box27702_1_gram17_run0 : Option (Grid 12) := box27702_1_gram17_run0Rows.map Grid.ofRows
private theorem box27702_1_gram17_run0_eq : (box27702_1_gram15_right.bind (run row27702Orientation.signs 8 0x534154b15490b08343b180b150b1b031)) = box27702_1_gram17_run0 := by decide +kernel

private theorem box27702_1_gram17_run : box27702_1_gram15_right.bind (run row27702Orientation.signs 8 0x534154b15490b08343b180b150b1b031) = box27702_1_gram17_run0 :=
  box27702_1_gram17_run0_eq

private def box27702_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram17_run0 0 0 3 11 (-133206059519700) false).map Grid.toRows)
private def box27702_1_gram17_left : Option (Grid 12) := box27702_1_gram17_leftRows.map Grid.ofRows
private theorem box27702_1_gram17_left_eq : splitChild? row27702Orientation.signs box27702_1_gram17_run0 0 0 3 11 (-133206059519700) false = box27702_1_gram17_left := by decide +kernel

private def box27702_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram17_run0 0 0 3 11 (-133206059519700) true).map Grid.toRows)
private def box27702_1_gram17_right : Option (Grid 12) := box27702_1_gram17_rightRows.map Grid.ofRows
private theorem box27702_1_gram17_right_eq : splitChild? row27702Orientation.signs box27702_1_gram17_run0 0 0 3 11 (-133206059519700) true = box27702_1_gram17_right := by decide +kernel

private def box27702_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram17_left.bind (run row27702Orientation.signs 32 0x42a7a25352b1b26142b061b021b0b490a4b8ba85908360835263b06285b184b180b140b1b26152b0b4902160325052b686b365b361b3859384938193618390836083ba53b06252b086b963b998b391b3608380b150b1b031))).map Grid.toRows)
private def box27702_1_gram18_run0 : Option (Grid 12) := box27702_1_gram18_run0Rows.map Grid.ofRows
private theorem box27702_1_gram18_run0_eq : (box27702_1_gram17_left.bind (run row27702Orientation.signs 32 0x42a7a25352b1b26142b061b021b0b490a4b8ba85908360835263b06285b184b180b140b1b26152b0b4902160325052b686b365b361b3859384938193618390836083ba53b06252b086b963b998b391b3608380b150b1b031)) = box27702_1_gram18_run0 := by decide +kernel

private def box27702_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram18_run0.bind (run row27702Orientation.signs 12 0x42a7a25352b1b26142b061b021b0b490a4b8ba8590836083))).map Grid.toRows)
private def box27702_1_gram18_run32 : Option (Grid 12) := box27702_1_gram18_run32Rows.map Grid.ofRows
private theorem box27702_1_gram18_run32_eq : (box27702_1_gram18_run0.bind (run row27702Orientation.signs 12 0x42a7a25352b1b26142b061b021b0b490a4b8ba8590836083)) = box27702_1_gram18_run32 := by decide +kernel

private theorem box27702_1_gram18_run : box27702_1_gram17_left.bind (run row27702Orientation.signs 44 0x42a7a25352b1b26142b061b021b0b490a4b8ba85908360835263b06285b184b180b140b1b26152b0b4902160325052b686b365b361b3859384938193618390836083ba53b06252b086b963b998b391b3608380b150b1b031) = box27702_1_gram18_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0x42a7a25352b1b26142b061b021b0b490a4b8ba85908360835263b06285b184b180b140b1b26152b0b4902160325052b686b365b361b3859384938193618390836083ba53b06252b086b963b998b391b3608380b150b1b031 box27702_1_gram18_run0_eq (box27702_1_gram18_run32_eq)

def box27702_1_gram18 : Tree 12 := .close 44 0x42a7a25352b1b26142b061b021b0b490a4b8ba85908360835263b06285b184b180b140b1b26152b0b4902160325052b686b365b361b3859384938193618390836083ba53b06252b086b963b998b391b3608380b150b1b031
private theorem box27702_1_gram18_checked : box27702_1_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram18_run (by decide +kernel)

private def box27702_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram17_right.bind (run row27702Orientation.signs 24 0xa274a4b3a263a653a47243b1a2b142b1b26121b0b49063b942a7a1b561b565b3a4b3ba53905353b143b150b140b1b031))).map Grid.toRows)
private def box27702_1_gram19_run0 : Option (Grid 12) := box27702_1_gram19_run0Rows.map Grid.ofRows
private theorem box27702_1_gram19_run0_eq : (box27702_1_gram17_right.bind (run row27702Orientation.signs 24 0xa274a4b3a263a653a47243b1a2b142b1b26121b0b49063b942a7a1b561b565b3a4b3ba53905353b143b150b140b1b031)) = box27702_1_gram19_run0 := by decide +kernel

private theorem box27702_1_gram19_run : box27702_1_gram17_right.bind (run row27702Orientation.signs 24 0xa274a4b3a263a653a47243b1a2b142b1b26121b0b49063b942a7a1b561b565b3a4b3ba53905353b143b150b140b1b031) = box27702_1_gram19_run0 :=
  box27702_1_gram19_run0_eq

def box27702_1_gram19 : Tree 12 := .close 24 0xa274a4b3a263a653a47243b1a2b142b1b26121b0b49063b942a7a1b561b565b3a4b3ba53905353b143b150b140b1b031
private theorem box27702_1_gram19_checked : box27702_1_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram19_run (by decide +kernel)

def box27702_1_gram17 : Tree 12 := .split 8 0x534154b15490b08343b180b150b1b031 3 11 (-133206059519700) box27702_1_gram18 box27702_1_gram19
private theorem box27702_1_gram17_checked : box27702_1_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram17_run box27702_1_gram17_left_eq box27702_1_gram17_right_eq box27702_1_gram18_checked box27702_1_gram19_checked

def box27702_1_gram15 : Tree 12 := .split 8 0xb08361b3809386b963b9a6b598b365b3 1 11 (48496812325920) box27702_1_gram16 box27702_1_gram17
private theorem box27702_1_gram15_checked : box27702_1_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram15_run box27702_1_gram15_left_eq box27702_1_gram15_right_eq box27702_1_gram16_checked box27702_1_gram17_checked

def box27702_1_gram11 : Tree 12 := .split 0 0x0 3 11 (-143394730295797) box27702_1_gram12 box27702_1_gram15
private theorem box27702_1_gram11_checked : box27702_1_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram11_run box27702_1_gram11_left_eq box27702_1_gram11_right_eq box27702_1_gram12_checked box27702_1_gram15_checked

def box27702_1_gram5 : Tree 12 := .split 7 0xb08382a38093986363b9a3b898b3 1 11 (37224786293827) box27702_1_gram6 box27702_1_gram11
private theorem box27702_1_gram5_checked : box27702_1_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram5_run box27702_1_gram5_left_eq box27702_1_gram5_right_eq box27702_1_gram6_checked box27702_1_gram11_checked

def box27702_1_gram3 : Tree 12 := .split 0 0x0 3 11 (-163772071847991) box27702_1_gram4 box27702_1_gram5
private theorem box27702_1_gram3_checked : box27702_1_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram3_run box27702_1_gram3_left_eq box27702_1_gram3_right_eq box27702_1_gram4_checked box27702_1_gram5_checked

private def box27702_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram2_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_1_gram20_run0 : Option (Grid 12) := box27702_1_gram20_run0Rows.map Grid.ofRows
private theorem box27702_1_gram20_run0_eq : (box27702_1_gram2_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_1_gram20_run0 := by decide +kernel

private theorem box27702_1_gram20_run : box27702_1_gram2_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_1_gram20_run0 :=
  box27702_1_gram20_run0_eq

private def box27702_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram20_run0 0 0 3 11 (-159842897653679) false).map Grid.toRows)
private def box27702_1_gram20_left : Option (Grid 12) := box27702_1_gram20_leftRows.map Grid.ofRows
private theorem box27702_1_gram20_left_eq : splitChild? row27702Orientation.signs box27702_1_gram20_run0 0 0 3 11 (-159842897653679) false = box27702_1_gram20_left := by decide +kernel

private def box27702_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram20_run0 0 0 3 11 (-159842897653679) true).map Grid.toRows)
private def box27702_1_gram20_right : Option (Grid 12) := box27702_1_gram20_rightRows.map Grid.ofRows
private theorem box27702_1_gram20_right_eq : splitChild? row27702Orientation.signs box27702_1_gram20_run0 0 0 3 11 (-159842897653679) true = box27702_1_gram20_right := by decide +kernel

private def box27702_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram20_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_1_gram21_run0 : Option (Grid 12) := box27702_1_gram21_run0Rows.map Grid.ofRows
private theorem box27702_1_gram21_run0_eq : (box27702_1_gram20_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_1_gram21_run0 := by decide +kernel

private theorem box27702_1_gram21_run : box27702_1_gram20_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_1_gram21_run0 :=
  box27702_1_gram21_run0_eq

def box27702_1_gram21 : Tree 12 := .close 1 0xb031
private theorem box27702_1_gram21_checked : box27702_1_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram21_run (by decide +kernel)

private def box27702_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram20_right.bind (run row27702Orientation.signs 5 0x65b3986363b9a3b898b3))).map Grid.toRows)
private def box27702_1_gram22_run0 : Option (Grid 12) := box27702_1_gram22_run0Rows.map Grid.ofRows
private theorem box27702_1_gram22_run0_eq : (box27702_1_gram20_right.bind (run row27702Orientation.signs 5 0x65b3986363b9a3b898b3)) = box27702_1_gram22_run0 := by decide +kernel

private theorem box27702_1_gram22_run : box27702_1_gram20_right.bind (run row27702Orientation.signs 5 0x65b3986363b9a3b898b3) = box27702_1_gram22_run0 :=
  box27702_1_gram22_run0_eq

private def box27702_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram22_run0 0 0 1 11 (82312890422201) false).map Grid.toRows)
private def box27702_1_gram22_left : Option (Grid 12) := box27702_1_gram22_leftRows.map Grid.ofRows
private theorem box27702_1_gram22_left_eq : splitChild? row27702Orientation.signs box27702_1_gram22_run0 0 0 1 11 (82312890422201) false = box27702_1_gram22_left := by decide +kernel

private def box27702_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram22_run0 0 0 1 11 (82312890422201) true).map Grid.toRows)
private def box27702_1_gram22_right : Option (Grid 12) := box27702_1_gram22_rightRows.map Grid.ofRows
private theorem box27702_1_gram22_right_eq : splitChild? row27702Orientation.signs box27702_1_gram22_run0 0 0 1 11 (82312890422201) true = box27702_1_gram22_right := by decide +kernel

private def box27702_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram22_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_1_gram23_run0 : Option (Grid 12) := box27702_1_gram23_run0Rows.map Grid.ofRows
private theorem box27702_1_gram23_run0_eq : (box27702_1_gram22_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_1_gram23_run0 := by decide +kernel

private theorem box27702_1_gram23_run : box27702_1_gram22_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_1_gram23_run0 :=
  box27702_1_gram23_run0_eq

private def box27702_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram23_run0 0 0 3 11 (-141430143198641) false).map Grid.toRows)
private def box27702_1_gram23_left : Option (Grid 12) := box27702_1_gram23_leftRows.map Grid.ofRows
private theorem box27702_1_gram23_left_eq : splitChild? row27702Orientation.signs box27702_1_gram23_run0 0 0 3 11 (-141430143198641) false = box27702_1_gram23_left := by decide +kernel

private def box27702_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram23_run0 0 0 3 11 (-141430143198641) true).map Grid.toRows)
private def box27702_1_gram23_right : Option (Grid 12) := box27702_1_gram23_rightRows.map Grid.ofRows
private theorem box27702_1_gram23_right_eq : splitChild? row27702Orientation.signs box27702_1_gram23_run0 0 0 3 11 (-141430143198641) true = box27702_1_gram23_right := by decide +kernel

private def box27702_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram23_left.bind (run row27702Orientation.signs 8 0x32b992b6b29692b3b263321021b661b3))).map Grid.toRows)
private def box27702_1_gram24_run0 : Option (Grid 12) := box27702_1_gram24_run0Rows.map Grid.ofRows
private theorem box27702_1_gram24_run0_eq : (box27702_1_gram23_left.bind (run row27702Orientation.signs 8 0x32b992b6b29692b3b263321021b661b3)) = box27702_1_gram24_run0 := by decide +kernel

private theorem box27702_1_gram24_run : box27702_1_gram23_left.bind (run row27702Orientation.signs 8 0x32b992b6b29692b3b263321021b661b3) = box27702_1_gram24_run0 :=
  box27702_1_gram24_run0_eq

def box27702_1_gram24 : Tree 12 := .close 8 0x32b992b6b29692b3b263321021b661b3
private theorem box27702_1_gram24_checked : box27702_1_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram24_run (by decide +kernel)

private def box27702_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram23_right.bind (run row27702Orientation.signs 13 0xb0626083809186b38593849381939183986363b9a6b598b391b3))).map Grid.toRows)
private def box27702_1_gram25_run0 : Option (Grid 12) := box27702_1_gram25_run0Rows.map Grid.ofRows
private theorem box27702_1_gram25_run0_eq : (box27702_1_gram23_right.bind (run row27702Orientation.signs 13 0xb0626083809186b38593849381939183986363b9a6b598b391b3)) = box27702_1_gram25_run0 := by decide +kernel

private theorem box27702_1_gram25_run : box27702_1_gram23_right.bind (run row27702Orientation.signs 13 0xb0626083809186b38593849381939183986363b9a6b598b391b3) = box27702_1_gram25_run0 :=
  box27702_1_gram25_run0_eq

private def box27702_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram25_run0 0 0 1 11 (71040864390107) false).map Grid.toRows)
private def box27702_1_gram25_left : Option (Grid 12) := box27702_1_gram25_leftRows.map Grid.ofRows
private theorem box27702_1_gram25_left_eq : splitChild? row27702Orientation.signs box27702_1_gram25_run0 0 0 1 11 (71040864390107) false = box27702_1_gram25_left := by decide +kernel

private def box27702_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram25_run0 0 0 1 11 (71040864390107) true).map Grid.toRows)
private def box27702_1_gram25_right : Option (Grid 12) := box27702_1_gram25_rightRows.map Grid.ofRows
private theorem box27702_1_gram25_right_eq : splitChild? row27702Orientation.signs box27702_1_gram25_run0 0 0 1 11 (71040864390107) true = box27702_1_gram25_right := by decide +kernel

private def box27702_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram25_left.bind (run row27702Orientation.signs 13 0xb062608380b1ba85b06285b185415341608384b154b180b1b031))).map Grid.toRows)
private def box27702_1_gram26_run0 : Option (Grid 12) := box27702_1_gram26_run0Rows.map Grid.ofRows
private theorem box27702_1_gram26_run0_eq : (box27702_1_gram25_left.bind (run row27702Orientation.signs 13 0xb062608380b1ba85b06285b185415341608384b154b180b1b031)) = box27702_1_gram26_run0 := by decide +kernel

private theorem box27702_1_gram26_run : box27702_1_gram25_left.bind (run row27702Orientation.signs 13 0xb062608380b1ba85b06285b185415341608384b154b180b1b031) = box27702_1_gram26_run0 :=
  box27702_1_gram26_run0_eq

private def box27702_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram26_run0 0 0 3 11 (-132223765971122) false).map Grid.toRows)
private def box27702_1_gram26_left : Option (Grid 12) := box27702_1_gram26_leftRows.map Grid.ofRows
private theorem box27702_1_gram26_left_eq : splitChild? row27702Orientation.signs box27702_1_gram26_run0 0 0 3 11 (-132223765971122) false = box27702_1_gram26_left := by decide +kernel

private def box27702_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram26_run0 0 0 3 11 (-132223765971122) true).map Grid.toRows)
private def box27702_1_gram26_right : Option (Grid 12) := box27702_1_gram26_rightRows.map Grid.ofRows
private theorem box27702_1_gram26_right_eq : splitChild? row27702Orientation.signs box27702_1_gram26_run0 0 0 3 11 (-132223765971122) true = box27702_1_gram26_right := by decide +kernel

private def box27702_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram26_left.bind (run row27702Orientation.signs 19 0x42a7a4b3a263a65342b0b490b2603210a3b821b665b361b390836083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_1_gram27_run0 : Option (Grid 12) := box27702_1_gram27_run0Rows.map Grid.ofRows
private theorem box27702_1_gram27_run0_eq : (box27702_1_gram26_left.bind (run row27702Orientation.signs 19 0x42a7a4b3a263a65342b0b490b2603210a3b821b665b361b390836083ba5360b243b180b1b031)) = box27702_1_gram27_run0 := by decide +kernel

private theorem box27702_1_gram27_run : box27702_1_gram26_left.bind (run row27702Orientation.signs 19 0x42a7a4b3a263a65342b0b490b2603210a3b821b665b361b390836083ba5360b243b180b1b031) = box27702_1_gram27_run0 :=
  box27702_1_gram27_run0_eq

def box27702_1_gram27 : Tree 12 := .close 19 0x42a7a4b3a263a65342b0b490b2603210a3b821b665b361b390836083ba5360b243b180b1b031
private theorem box27702_1_gram27_checked : box27702_1_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram27_run (by decide +kernel)

private def box27702_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram26_right.bind (run row27702Orientation.signs 19 0xb42042a7a263a653a2533210a4b852b6ba8565b38593526352b021b063b998b365b350b1b031))).map Grid.toRows)
private def box27702_1_gram28_run0 : Option (Grid 12) := box27702_1_gram28_run0Rows.map Grid.ofRows
private theorem box27702_1_gram28_run0_eq : (box27702_1_gram26_right.bind (run row27702Orientation.signs 19 0xb42042a7a263a653a2533210a4b852b6ba8565b38593526352b021b063b998b365b350b1b031)) = box27702_1_gram28_run0 := by decide +kernel

private theorem box27702_1_gram28_run : box27702_1_gram26_right.bind (run row27702Orientation.signs 19 0xb42042a7a263a653a2533210a4b852b6ba8565b38593526352b021b063b998b365b350b1b031) = box27702_1_gram28_run0 :=
  box27702_1_gram28_run0_eq

def box27702_1_gram28 : Tree 12 := .close 19 0xb42042a7a263a653a2533210a4b852b6ba8565b38593526352b021b063b998b365b350b1b031
private theorem box27702_1_gram28_checked : box27702_1_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram28_run (by decide +kernel)

def box27702_1_gram26 : Tree 12 := .split 13 0xb062608380b1ba85b06285b185415341608384b154b180b1b031 3 11 (-132223765971122) box27702_1_gram27 box27702_1_gram28
private theorem box27702_1_gram26_checked : box27702_1_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram26_run box27702_1_gram26_left_eq box27702_1_gram26_right_eq box27702_1_gram27_checked box27702_1_gram28_checked

private def box27702_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram25_right.bind (run row27702Orientation.signs 32 0xb241b42142b021b02160b2406140b420642042a7a263a653a25352b042b0b4903250a4b852b665b39083b062ba815341403152b0b490a1b561b380b39083608360b284b154b143b180b150b140b1b031))).map Grid.toRows)
private def box27702_1_gram29_run0 : Option (Grid 12) := box27702_1_gram29_run0Rows.map Grid.ofRows
private theorem box27702_1_gram29_run0_eq : (box27702_1_gram25_right.bind (run row27702Orientation.signs 32 0xb241b42142b021b02160b2406140b420642042a7a263a653a25352b042b0b4903250a4b852b665b39083b062ba815341403152b0b490a1b561b380b39083608360b284b154b143b180b150b140b1b031)) = box27702_1_gram29_run0 := by decide +kernel

private def box27702_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram29_run0.bind (run row27702Orientation.signs 8 0xb241b42142b021b02160b2406140b420))).map Grid.toRows)
private def box27702_1_gram29_run32 : Option (Grid 12) := box27702_1_gram29_run32Rows.map Grid.ofRows
private theorem box27702_1_gram29_run32_eq : (box27702_1_gram29_run0.bind (run row27702Orientation.signs 8 0xb241b42142b021b02160b2406140b420)) = box27702_1_gram29_run32 := by decide +kernel

private theorem box27702_1_gram29_run : box27702_1_gram25_right.bind (run row27702Orientation.signs 40 0xb241b42142b021b02160b2406140b420642042a7a263a653a25352b042b0b4903250a4b852b665b39083b062ba815341403152b0b490a1b561b380b39083608360b284b154b143b180b150b140b1b031) = box27702_1_gram29_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb241b42142b021b02160b2406140b420642042a7a263a653a25352b042b0b4903250a4b852b665b39083b062ba815341403152b0b490a1b561b380b39083608360b284b154b143b180b150b140b1b031 box27702_1_gram29_run0_eq (box27702_1_gram29_run32_eq)

def box27702_1_gram29 : Tree 12 := .close 40 0xb241b42142b021b02160b2406140b420642042a7a263a653a25352b042b0b4903250a4b852b665b39083b062ba815341403152b0b490a1b561b380b39083608360b284b154b143b180b150b140b1b031
private theorem box27702_1_gram29_checked : box27702_1_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram29_run (by decide +kernel)

def box27702_1_gram25 : Tree 12 := .split 13 0xb0626083809186b38593849381939183986363b9a6b598b391b3 1 11 (71040864390107) box27702_1_gram26 box27702_1_gram29
private theorem box27702_1_gram25_checked : box27702_1_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram25_run box27702_1_gram25_left_eq box27702_1_gram25_right_eq box27702_1_gram26_checked box27702_1_gram29_checked

def box27702_1_gram23 : Tree 12 := .split 1 0x43b1 3 11 (-141430143198641) box27702_1_gram24 box27702_1_gram25
private theorem box27702_1_gram23_checked : box27702_1_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram23_run box27702_1_gram23_left_eq box27702_1_gram23_right_eq box27702_1_gram24_checked box27702_1_gram25_checked

private def box27702_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram22_right.bind (run row27702Orientation.signs 32 0x42a7a263a653a25365b042b0b490b260321063b9a4b852b6ba8390836083846360b252b0b490b26021306410b310321060b921b6a6b580b461b3b493849360b243b150b140b1b041b031))).map Grid.toRows)
private def box27702_1_gram30_run0 : Option (Grid 12) := box27702_1_gram30_run0Rows.map Grid.ofRows
private theorem box27702_1_gram30_run0_eq : (box27702_1_gram22_right.bind (run row27702Orientation.signs 32 0x42a7a263a653a25365b042b0b490b260321063b9a4b852b6ba8390836083846360b252b0b490b26021306410b310321060b921b6a6b580b461b3b493849360b243b150b140b1b041b031)) = box27702_1_gram30_run0 := by decide +kernel

private def box27702_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram30_run0.bind (run row27702Orientation.signs 5 0x42a7a263a653a25365b0))).map Grid.toRows)
private def box27702_1_gram30_run32 : Option (Grid 12) := box27702_1_gram30_run32Rows.map Grid.ofRows
private theorem box27702_1_gram30_run32_eq : (box27702_1_gram30_run0.bind (run row27702Orientation.signs 5 0x42a7a263a653a25365b0)) = box27702_1_gram30_run32 := by decide +kernel

private theorem box27702_1_gram30_run : box27702_1_gram22_right.bind (run row27702Orientation.signs 37 0x42a7a263a653a25365b042b0b490b260321063b9a4b852b6ba8390836083846360b252b0b490b26021306410b310321060b921b6a6b580b461b3b493849360b243b150b140b1b041b031) = box27702_1_gram30_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0x42a7a263a653a25365b042b0b490b260321063b9a4b852b6ba8390836083846360b252b0b490b26021306410b310321060b921b6a6b580b461b3b493849360b243b150b140b1b041b031 box27702_1_gram30_run0_eq (box27702_1_gram30_run32_eq)

def box27702_1_gram30 : Tree 12 := .close 37 0x42a7a263a653a25365b042b0b490b260321063b9a4b852b6ba8390836083846360b252b0b490b26021306410b310321060b921b6a6b580b461b3b493849360b243b150b140b1b041b031
private theorem box27702_1_gram30_checked : box27702_1_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram30_run (by decide +kernel)

def box27702_1_gram22 : Tree 12 := .split 5 0x65b3986363b9a3b898b3 1 11 (82312890422201) box27702_1_gram23 box27702_1_gram30
private theorem box27702_1_gram22_checked : box27702_1_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram22_run box27702_1_gram22_left_eq box27702_1_gram22_right_eq box27702_1_gram23_checked box27702_1_gram30_checked

def box27702_1_gram20 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-159842897653679) box27702_1_gram21 box27702_1_gram22
private theorem box27702_1_gram20_checked : box27702_1_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram20_run box27702_1_gram20_left_eq box27702_1_gram20_right_eq box27702_1_gram21_checked box27702_1_gram22_checked

def box27702_1_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (59768838358014) box27702_1_gram3 box27702_1_gram20
theorem box27702_1_gram2_checked : box27702_1_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram2_run box27702_1_gram2_left_eq box27702_1_gram2_right_eq box27702_1_gram3_checked box27702_1_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
