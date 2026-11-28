module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_7_gram2_run0 : Option (Grid 12) := box27702_7_gram2_run0Rows.map Grid.ofRows
private theorem box27702_7_gram2_run0_eq : (box27702_7_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_7_gram2_run0 := by decide +kernel

private theorem box27702_7_gram2_run : box27702_7_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_7_gram2_run0 :=
  box27702_7_gram2_run0_eq

private def box27702_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram2_run0 0 0 1 11 (63557044113740) false).map Grid.toRows)
private def box27702_7_gram2_left : Option (Grid 12) := box27702_7_gram2_leftRows.map Grid.ofRows
private theorem box27702_7_gram2_left_eq : splitChild? row27702Orientation.signs box27702_7_gram2_run0 0 0 1 11 (63557044113740) false = box27702_7_gram2_left := by decide +kernel

private def box27702_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram2_run0 0 0 1 11 (63557044113740) true).map Grid.toRows)
private def box27702_7_gram2_right : Option (Grid 12) := box27702_7_gram2_rightRows.map Grid.ofRows
private theorem box27702_7_gram2_right_eq : splitChild? row27702Orientation.signs box27702_7_gram2_run0 0 0 1 11 (63557044113740) true = box27702_7_gram2_right := by decide +kernel

private theorem box27702_7_gram3_run : box27702_7_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram2_left

private def box27702_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram2_left 0 0 3 11 (-166561237696087) false).map Grid.toRows)
private def box27702_7_gram3_left : Option (Grid 12) := box27702_7_gram3_leftRows.map Grid.ofRows
private theorem box27702_7_gram3_left_eq : splitChild? row27702Orientation.signs box27702_7_gram2_left 0 0 3 11 (-166561237696087) false = box27702_7_gram3_left := by decide +kernel

private def box27702_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram2_left 0 0 3 11 (-166561237696087) true).map Grid.toRows)
private def box27702_7_gram3_right : Option (Grid 12) := box27702_7_gram3_rightRows.map Grid.ofRows
private theorem box27702_7_gram3_right_eq : splitChild? row27702Orientation.signs box27702_7_gram2_left 0 0 3 11 (-166561237696087) true = box27702_7_gram3_right := by decide +kernel

private def box27702_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram3_left.bind (run row27702Orientation.signs 29 0x20b992b6b0839083b2638063805360b28091b0315031321085ba53ba21b6a386b1a598b3a6b386b391b361b3ba8363b9a3b8a1b8b3a8ba83ba53))).map Grid.toRows)
private def box27702_7_gram4_run0 : Option (Grid 12) := box27702_7_gram4_run0Rows.map Grid.ofRows
private theorem box27702_7_gram4_run0_eq : (box27702_7_gram3_left.bind (run row27702Orientation.signs 29 0x20b992b6b0839083b2638063805360b28091b0315031321085ba53ba21b6a386b1a598b3a6b386b391b361b3ba8363b9a3b8a1b8b3a8ba83ba53)) = box27702_7_gram4_run0 := by decide +kernel

private theorem box27702_7_gram4_run : box27702_7_gram3_left.bind (run row27702Orientation.signs 29 0x20b992b6b0839083b2638063805360b28091b0315031321085ba53ba21b6a386b1a598b3a6b386b391b361b3ba8363b9a3b8a1b8b3a8ba83ba53) = box27702_7_gram4_run0 :=
  box27702_7_gram4_run0_eq

def box27702_7_gram4 : Tree 12 := .close 29 0x20b992b6b0839083b2638063805360b28091b0315031321085ba53ba21b6a386b1a598b3a6b386b391b361b3ba8363b9a3b8a1b8b3a8ba83ba53
private theorem box27702_7_gram4_checked : box27702_7_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram4_run (by decide +kernel)

private def box27702_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram3_right.bind (run row27702Orientation.signs 6 0xa953a9b8a3b8a6b598b365b3))).map Grid.toRows)
private def box27702_7_gram5_run0 : Option (Grid 12) := box27702_7_gram5_run0Rows.map Grid.ofRows
private theorem box27702_7_gram5_run0_eq : (box27702_7_gram3_right.bind (run row27702Orientation.signs 6 0xa953a9b8a3b8a6b598b365b3)) = box27702_7_gram5_run0 := by decide +kernel

private theorem box27702_7_gram5_run : box27702_7_gram3_right.bind (run row27702Orientation.signs 6 0xa953a9b8a3b8a6b598b365b3) = box27702_7_gram5_run0 :=
  box27702_7_gram5_run0_eq

private def box27702_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram5_run0 0 0 1 11 (42351822793260) false).map Grid.toRows)
private def box27702_7_gram5_left : Option (Grid 12) := box27702_7_gram5_leftRows.map Grid.ofRows
private theorem box27702_7_gram5_left_eq : splitChild? row27702Orientation.signs box27702_7_gram5_run0 0 0 1 11 (42351822793260) false = box27702_7_gram5_left := by decide +kernel

private def box27702_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram5_run0 0 0 1 11 (42351822793260) true).map Grid.toRows)
private def box27702_7_gram5_right : Option (Grid 12) := box27702_7_gram5_rightRows.map Grid.ofRows
private theorem box27702_7_gram5_right_eq : splitChild? row27702Orientation.signs box27702_7_gram5_run0 0 0 1 11 (42351822793260) true = box27702_7_gram5_right := by decide +kernel

private theorem box27702_7_gram6_run : box27702_7_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram5_left

private def box27702_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram5_left 0 0 3 11 (-146470171347143) false).map Grid.toRows)
private def box27702_7_gram6_left : Option (Grid 12) := box27702_7_gram6_leftRows.map Grid.ofRows
private theorem box27702_7_gram6_left_eq : splitChild? row27702Orientation.signs box27702_7_gram5_left 0 0 3 11 (-146470171347143) false = box27702_7_gram6_left := by decide +kernel

private def box27702_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram5_left 0 0 3 11 (-146470171347143) true).map Grid.toRows)
private def box27702_7_gram6_right : Option (Grid 12) := box27702_7_gram6_rightRows.map Grid.ofRows
private theorem box27702_7_gram6_right_eq : splitChild? row27702Orientation.signs box27702_7_gram5_left 0 0 3 11 (-146470171347143) true = box27702_7_gram6_right := by decide +kernel

private def box27702_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram6_left.bind (run row27702Orientation.signs 17 0xb062608380b1b062608380b16183b08386b9a3b88093ba83986363b998b3ba53b031))).map Grid.toRows)
private def box27702_7_gram7_run0 : Option (Grid 12) := box27702_7_gram7_run0Rows.map Grid.ofRows
private theorem box27702_7_gram7_run0_eq : (box27702_7_gram6_left.bind (run row27702Orientation.signs 17 0xb062608380b1b062608380b16183b08386b9a3b88093ba83986363b998b3ba53b031)) = box27702_7_gram7_run0 := by decide +kernel

private theorem box27702_7_gram7_run : box27702_7_gram6_left.bind (run row27702Orientation.signs 17 0xb062608380b1b062608380b16183b08386b9a3b88093ba83986363b998b3ba53b031) = box27702_7_gram7_run0 :=
  box27702_7_gram7_run0_eq

private def box27702_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram7_run0 0 0 1 11 (31749212133020) false).map Grid.toRows)
private def box27702_7_gram7_left : Option (Grid 12) := box27702_7_gram7_leftRows.map Grid.ofRows
private theorem box27702_7_gram7_left_eq : splitChild? row27702Orientation.signs box27702_7_gram7_run0 0 0 1 11 (31749212133020) false = box27702_7_gram7_left := by decide +kernel

private def box27702_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram7_run0 0 0 1 11 (31749212133020) true).map Grid.toRows)
private def box27702_7_gram7_right : Option (Grid 12) := box27702_7_gram7_rightRows.map Grid.ofRows
private theorem box27702_7_gram7_right_eq : splitChild? row27702Orientation.signs box27702_7_gram7_run0 0 0 1 11 (31749212133020) true = box27702_7_gram7_right := by decide +kernel

private def box27702_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram7_left.bind (run row27702Orientation.signs 8 0x321040b191b021b0b062608380b1b031))).map Grid.toRows)
private def box27702_7_gram8_run0 : Option (Grid 12) := box27702_7_gram8_run0Rows.map Grid.ofRows
private theorem box27702_7_gram8_run0_eq : (box27702_7_gram7_left.bind (run row27702Orientation.signs 8 0x321040b191b021b0b062608380b1b031)) = box27702_7_gram8_run0 := by decide +kernel

private theorem box27702_7_gram8_run : box27702_7_gram7_left.bind (run row27702Orientation.signs 8 0x321040b191b021b0b062608380b1b031) = box27702_7_gram8_run0 :=
  box27702_7_gram8_run0_eq

private def box27702_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram8_run0 0 0 3 11 (-156515704521615) false).map Grid.toRows)
private def box27702_7_gram8_left : Option (Grid 12) := box27702_7_gram8_leftRows.map Grid.ofRows
private theorem box27702_7_gram8_left_eq : splitChild? row27702Orientation.signs box27702_7_gram8_run0 0 0 3 11 (-156515704521615) false = box27702_7_gram8_left := by decide +kernel

private def box27702_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram8_run0 0 0 3 11 (-156515704521615) true).map Grid.toRows)
private def box27702_7_gram8_right : Option (Grid 12) := box27702_7_gram8_rightRows.map Grid.ofRows
private theorem box27702_7_gram8_right_eq : splitChild? row27702Orientation.signs box27702_7_gram8_run0 0 0 3 11 (-156515704521615) true = box27702_7_gram8_right := by decide +kernel

private def box27702_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram8_left.bind (run row27702Orientation.signs 29 0x642042a7a274a493a9836083a26360b264b142b140b1b26161b021b0b490b26086b963b9a3b898b3a6b361b3ba839083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_7_gram9_run0 : Option (Grid 12) := box27702_7_gram9_run0Rows.map Grid.ofRows
private theorem box27702_7_gram9_run0_eq : (box27702_7_gram8_left.bind (run row27702Orientation.signs 29 0x642042a7a274a493a9836083a26360b264b142b140b1b26161b021b0b490b26086b963b9a3b898b3a6b361b3ba839083ba5360b243b180b1b031)) = box27702_7_gram9_run0 := by decide +kernel

private theorem box27702_7_gram9_run : box27702_7_gram8_left.bind (run row27702Orientation.signs 29 0x642042a7a274a493a9836083a26360b264b142b140b1b26161b021b0b490b26086b963b9a3b898b3a6b361b3ba839083ba5360b243b180b1b031) = box27702_7_gram9_run0 :=
  box27702_7_gram9_run0_eq

def box27702_7_gram9 : Tree 12 := .close 29 0x642042a7a274a493a9836083a26360b264b142b140b1b26161b021b0b490b26086b963b9a3b898b3a6b361b3ba839083ba5360b243b180b1b031
private theorem box27702_7_gram9_checked : box27702_7_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram9_run (by decide +kernel)

private def box27702_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram8_right.bind (run row27702Orientation.signs 14 0xb42042a7a493a983a26343b1b261216063b961b9a6b391b361b3ba83))).map Grid.toRows)
private def box27702_7_gram10_run0 : Option (Grid 12) := box27702_7_gram10_run0Rows.map Grid.ofRows
private theorem box27702_7_gram10_run0_eq : (box27702_7_gram8_right.bind (run row27702Orientation.signs 14 0xb42042a7a493a983a26343b1b261216063b961b9a6b391b361b3ba83)) = box27702_7_gram10_run0 := by decide +kernel

private theorem box27702_7_gram10_run : box27702_7_gram8_right.bind (run row27702Orientation.signs 14 0xb42042a7a493a983a26343b1b261216063b961b9a6b391b361b3ba83) = box27702_7_gram10_run0 :=
  box27702_7_gram10_run0_eq

def box27702_7_gram10 : Tree 12 := .close 14 0xb42042a7a493a983a26343b1b261216063b961b9a6b391b361b3ba83
private theorem box27702_7_gram10_checked : box27702_7_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram10_run (by decide +kernel)

def box27702_7_gram8 : Tree 12 := .split 8 0x321040b191b021b0b062608380b1b031 3 11 (-156515704521615) box27702_7_gram9 box27702_7_gram10
private theorem box27702_7_gram8_checked : box27702_7_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram8_run box27702_7_gram8_left_eq box27702_7_gram8_right_eq box27702_7_gram9_checked box27702_7_gram10_checked

private def box27702_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram7_right.bind (run row27702Orientation.signs 6 0xb062608360b243b180b1b031))).map Grid.toRows)
private def box27702_7_gram11_run0 : Option (Grid 12) := box27702_7_gram11_run0Rows.map Grid.ofRows
private theorem box27702_7_gram11_run0_eq : (box27702_7_gram7_right.bind (run row27702Orientation.signs 6 0xb062608360b243b180b1b031)) = box27702_7_gram11_run0 := by decide +kernel

private theorem box27702_7_gram11_run : box27702_7_gram7_right.bind (run row27702Orientation.signs 6 0xb062608360b243b180b1b031) = box27702_7_gram11_run0 :=
  box27702_7_gram11_run0_eq

private def box27702_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram11_run0 0 0 3 11 (-156515704521615) false).map Grid.toRows)
private def box27702_7_gram11_left : Option (Grid 12) := box27702_7_gram11_leftRows.map Grid.ofRows
private theorem box27702_7_gram11_left_eq : splitChild? row27702Orientation.signs box27702_7_gram11_run0 0 0 3 11 (-156515704521615) false = box27702_7_gram11_left := by decide +kernel

private def box27702_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram11_run0 0 0 3 11 (-156515704521615) true).map Grid.toRows)
private def box27702_7_gram11_right : Option (Grid 12) := box27702_7_gram11_rightRows.map Grid.ofRows
private theorem box27702_7_gram11_right_eq : splitChild? row27702Orientation.signs box27702_7_gram11_run0 0 0 3 11 (-156515704521615) true = box27702_7_gram11_right := by decide +kernel

private def box27702_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031))).map Grid.toRows)
private def box27702_7_gram12_run0 : Option (Grid 12) := box27702_7_gram12_run0Rows.map Grid.ofRows
private theorem box27702_7_gram12_run0_eq : (box27702_7_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031)) = box27702_7_gram12_run0 := by decide +kernel

private theorem box27702_7_gram12_run : box27702_7_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031) = box27702_7_gram12_run0 :=
  box27702_7_gram12_run0_eq

def box27702_7_gram12 : Tree 12 := .close 5 0xb062b21021b661b3b031
private theorem box27702_7_gram12_checked : box27702_7_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram12_run (by decide +kernel)

private def box27702_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram11_right.bind (run row27702Orientation.signs 28 0xb42142b021b0b260b240b42042a76083a26360b2b062b26121603210a6b386b361b3a493ba83a98361836083216086b963b9a3b898b361b3))).map Grid.toRows)
private def box27702_7_gram13_run0 : Option (Grid 12) := box27702_7_gram13_run0Rows.map Grid.ofRows
private theorem box27702_7_gram13_run0_eq : (box27702_7_gram11_right.bind (run row27702Orientation.signs 28 0xb42142b021b0b260b240b42042a76083a26360b2b062b26121603210a6b386b361b3a493ba83a98361836083216086b963b9a3b898b361b3)) = box27702_7_gram13_run0 := by decide +kernel

private theorem box27702_7_gram13_run : box27702_7_gram11_right.bind (run row27702Orientation.signs 28 0xb42142b021b0b260b240b42042a76083a26360b2b062b26121603210a6b386b361b3a493ba83a98361836083216086b963b9a3b898b361b3) = box27702_7_gram13_run0 :=
  box27702_7_gram13_run0_eq

def box27702_7_gram13 : Tree 12 := .close 28 0xb42142b021b0b260b240b42042a76083a26360b2b062b26121603210a6b386b361b3a493ba83a98361836083216086b963b9a3b898b361b3
private theorem box27702_7_gram13_checked : box27702_7_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram13_run (by decide +kernel)

def box27702_7_gram11 : Tree 12 := .split 6 0xb062608360b243b180b1b031 3 11 (-156515704521615) box27702_7_gram12 box27702_7_gram13
private theorem box27702_7_gram11_checked : box27702_7_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram11_run box27702_7_gram11_left_eq box27702_7_gram11_right_eq box27702_7_gram12_checked box27702_7_gram13_checked

def box27702_7_gram7 : Tree 12 := .split 17 0xb062608380b1b062608380b16183b08386b9a3b88093ba83986363b998b3ba53b031 1 11 (31749212133020) box27702_7_gram8 box27702_7_gram11
private theorem box27702_7_gram7_checked : box27702_7_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram7_run box27702_7_gram7_left_eq box27702_7_gram7_right_eq box27702_7_gram8_checked box27702_7_gram11_checked

private def box27702_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram6_right.bind (run row27702Orientation.signs 9 0x82a3b08391b861b38093a983986363b998b3))).map Grid.toRows)
private def box27702_7_gram14_run0 : Option (Grid 12) := box27702_7_gram14_run0Rows.map Grid.ofRows
private theorem box27702_7_gram14_run0_eq : (box27702_7_gram6_right.bind (run row27702Orientation.signs 9 0x82a3b08391b861b38093a983986363b998b3)) = box27702_7_gram14_run0 := by decide +kernel

private theorem box27702_7_gram14_run : box27702_7_gram6_right.bind (run row27702Orientation.signs 9 0x82a3b08391b861b38093a983986363b998b3) = box27702_7_gram14_run0 :=
  box27702_7_gram14_run0_eq

private def box27702_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram14_run0 0 0 1 11 (31749212133020) false).map Grid.toRows)
private def box27702_7_gram14_left : Option (Grid 12) := box27702_7_gram14_leftRows.map Grid.ofRows
private theorem box27702_7_gram14_left_eq : splitChild? row27702Orientation.signs box27702_7_gram14_run0 0 0 1 11 (31749212133020) false = box27702_7_gram14_left := by decide +kernel

private def box27702_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram14_run0 0 0 1 11 (31749212133020) true).map Grid.toRows)
private def box27702_7_gram14_right : Option (Grid 12) := box27702_7_gram14_rightRows.map Grid.ofRows
private theorem box27702_7_gram14_right_eq : splitChild? row27702Orientation.signs box27702_7_gram14_run0 0 0 1 11 (31749212133020) true = box27702_7_gram14_right := by decide +kernel

private def box27702_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram14_left.bind (run row27702Orientation.signs 23 0xb42121b0b24042a7a28382b1b26121b0a490321061b38193a083b26142b021b061b9a09591b380b150b140b1b031))).map Grid.toRows)
private def box27702_7_gram15_run0 : Option (Grid 12) := box27702_7_gram15_run0Rows.map Grid.ofRows
private theorem box27702_7_gram15_run0_eq : (box27702_7_gram14_left.bind (run row27702Orientation.signs 23 0xb42121b0b24042a7a28382b1b26121b0a490321061b38193a083b26142b021b061b9a09591b380b150b140b1b031)) = box27702_7_gram15_run0 := by decide +kernel

private theorem box27702_7_gram15_run : box27702_7_gram14_left.bind (run row27702Orientation.signs 23 0xb42121b0b24042a7a28382b1b26121b0a490321061b38193a083b26142b021b061b9a09591b380b150b140b1b031) = box27702_7_gram15_run0 :=
  box27702_7_gram15_run0_eq

def box27702_7_gram15 : Tree 12 := .close 23 0xb42121b0b24042a7a28382b1b26121b0a490321061b38193a083b26142b021b061b9a09591b380b150b140b1b031
private theorem box27702_7_gram15_checked : box27702_7_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram15_run (by decide +kernel)

private def box27702_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram14_right.bind (run row27702Orientation.signs 31 0xb42121b0b24042a7a263a253a4905230321032b992b6a65365b1b261a05152b021b0a1b861b381936193b26121b061b9a1b5a09591b361b350b140b1b031))).map Grid.toRows)
private def box27702_7_gram16_run0 : Option (Grid 12) := box27702_7_gram16_run0Rows.map Grid.ofRows
private theorem box27702_7_gram16_run0_eq : (box27702_7_gram14_right.bind (run row27702Orientation.signs 31 0xb42121b0b24042a7a263a253a4905230321032b992b6a65365b1b261a05152b021b0a1b861b381936193b26121b061b9a1b5a09591b361b350b140b1b031)) = box27702_7_gram16_run0 := by decide +kernel

private theorem box27702_7_gram16_run : box27702_7_gram14_right.bind (run row27702Orientation.signs 31 0xb42121b0b24042a7a263a253a4905230321032b992b6a65365b1b261a05152b021b0a1b861b381936193b26121b061b9a1b5a09591b361b350b140b1b031) = box27702_7_gram16_run0 :=
  box27702_7_gram16_run0_eq

def box27702_7_gram16 : Tree 12 := .close 31 0xb42121b0b24042a7a263a253a4905230321032b992b6a65365b1b261a05152b021b0a1b861b381936193b26121b061b9a1b5a09591b361b350b140b1b031
private theorem box27702_7_gram16_checked : box27702_7_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram16_run (by decide +kernel)

def box27702_7_gram14 : Tree 12 := .split 9 0x82a3b08391b861b38093a983986363b998b3 1 11 (31749212133020) box27702_7_gram15 box27702_7_gram16
private theorem box27702_7_gram14_checked : box27702_7_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram14_run box27702_7_gram14_left_eq box27702_7_gram14_right_eq box27702_7_gram15_checked box27702_7_gram16_checked

def box27702_7_gram6 : Tree 12 := .split 0 0x0 3 11 (-146470171347143) box27702_7_gram7 box27702_7_gram14
private theorem box27702_7_gram6_checked : box27702_7_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram6_run box27702_7_gram6_left_eq box27702_7_gram6_right_eq box27702_7_gram7_checked box27702_7_gram14_checked

private def box27702_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram5_right.bind (run row27702Orientation.signs 5 0xa051a1b550b1b041b031))).map Grid.toRows)
private def box27702_7_gram17_run0 : Option (Grid 12) := box27702_7_gram17_run0Rows.map Grid.ofRows
private theorem box27702_7_gram17_run0_eq : (box27702_7_gram5_right.bind (run row27702Orientation.signs 5 0xa051a1b550b1b041b031)) = box27702_7_gram17_run0 := by decide +kernel

private theorem box27702_7_gram17_run : box27702_7_gram5_right.bind (run row27702Orientation.signs 5 0xa051a1b550b1b041b031) = box27702_7_gram17_run0 :=
  box27702_7_gram17_run0_eq

private def box27702_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram17_run0 0 0 3 11 (-146470171347143) false).map Grid.toRows)
private def box27702_7_gram17_left : Option (Grid 12) := box27702_7_gram17_leftRows.map Grid.ofRows
private theorem box27702_7_gram17_left_eq : splitChild? row27702Orientation.signs box27702_7_gram17_run0 0 0 3 11 (-146470171347143) false = box27702_7_gram17_left := by decide +kernel

private def box27702_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram17_run0 0 0 3 11 (-146470171347143) true).map Grid.toRows)
private def box27702_7_gram17_right : Option (Grid 12) := box27702_7_gram17_rightRows.map Grid.ofRows
private theorem box27702_7_gram17_right_eq : splitChild? row27702Orientation.signs box27702_7_gram17_run0 0 0 3 11 (-146470171347143) true = box27702_7_gram17_right := by decide +kernel

private def box27702_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram17_left.bind (run row27702Orientation.signs 32 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a65360b2b06286b9a3b852b6a6b365b361b380a3a4938193ba83a98360839863a0538091914086b963b9a3b8a1b5a095a9b398b391b3ba83ba5343b150b140b1b031))).map Grid.toRows)
private def box27702_7_gram18_run0 : Option (Grid 12) := box27702_7_gram18_run0Rows.map Grid.ofRows
private theorem box27702_7_gram18_run0_eq : (box27702_7_gram17_left.bind (run row27702Orientation.signs 32 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a65360b2b06286b9a3b852b6a6b365b361b380a3a4938193ba83a98360839863a0538091914086b963b9a3b8a1b5a095a9b398b391b3ba83ba5343b150b140b1b031)) = box27702_7_gram18_run0 := by decide +kernel

private def box27702_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram18_run0.bind (run row27702Orientation.signs 26 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a653))).map Grid.toRows)
private def box27702_7_gram18_run32 : Option (Grid 12) := box27702_7_gram18_run32Rows.map Grid.ofRows
private theorem box27702_7_gram18_run32_eq : (box27702_7_gram18_run0.bind (run row27702Orientation.signs 26 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a653)) = box27702_7_gram18_run32 := by decide +kernel

private theorem box27702_7_gram18_run : box27702_7_gram17_left.bind (run row27702Orientation.signs 58 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a65360b2b06286b9a3b852b6a6b365b361b380a3a4938193ba83a98360839863a0538091914086b963b9a3b8a1b5a095a9b398b391b3ba83ba5343b150b140b1b031) = box27702_7_gram18_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a65360b2b06286b9a3b852b6a6b365b361b380a3a4938193ba83a98360839863a0538091914086b963b9a3b8a1b5a095a9b398b391b3ba83ba5343b150b140b1b031 box27702_7_gram18_run0_eq (box27702_7_gram18_run32_eq)

def box27702_7_gram18 : Tree 12 := .close 58 0xb26121b02160b2406140642042a7a26360b242b0b4903250908350b152b050b380a3b06250b1b261a0312160a18361836083a65360b2b06286b9a3b852b6a6b365b361b380a3a4938193ba83a98360839863a0538091914086b963b9a3b8a1b5a095a9b398b391b3ba83ba5343b150b140b1b031
private theorem box27702_7_gram18_checked : box27702_7_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram18_run (by decide +kernel)

private theorem box27702_7_gram19_run : box27702_7_gram17_right.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram17_right :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram17_right

private def box27702_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram17_right 0 0 1 11 (52954433453500) false).map Grid.toRows)
private def box27702_7_gram19_left : Option (Grid 12) := box27702_7_gram19_leftRows.map Grid.ofRows
private theorem box27702_7_gram19_left_eq : splitChild? row27702Orientation.signs box27702_7_gram17_right 0 0 1 11 (52954433453500) false = box27702_7_gram19_left := by decide +kernel

private def box27702_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram17_right 0 0 1 11 (52954433453500) true).map Grid.toRows)
private def box27702_7_gram19_right : Option (Grid 12) := box27702_7_gram19_rightRows.map Grid.ofRows
private theorem box27702_7_gram19_right_eq : splitChild? row27702Orientation.signs box27702_7_gram17_right 0 0 1 11 (52954433453500) true = box27702_7_gram19_right := by decide +kernel

private theorem box27702_7_gram20_run : box27702_7_gram19_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram19_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram19_left

private def box27702_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram19_left 0 0 3 11 (-136424638172671) false).map Grid.toRows)
private def box27702_7_gram20_left : Option (Grid 12) := box27702_7_gram20_leftRows.map Grid.ofRows
private theorem box27702_7_gram20_left_eq : splitChild? row27702Orientation.signs box27702_7_gram19_left 0 0 3 11 (-136424638172671) false = box27702_7_gram20_left := by decide +kernel

private def box27702_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram19_left 0 0 3 11 (-136424638172671) true).map Grid.toRows)
private def box27702_7_gram20_right : Option (Grid 12) := box27702_7_gram20_rightRows.map Grid.ofRows
private theorem box27702_7_gram20_right_eq : splitChild? row27702Orientation.signs box27702_7_gram19_left 0 0 3 11 (-136424638172671) true = box27702_7_gram20_right := by decide +kernel

private def box27702_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram20_left.bind (run row27702Orientation.signs 31 0xb42042a7b263a263b26121b03210b26121b0b062b26121606183608380b1a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b3ba5343b1b031))).map Grid.toRows)
private def box27702_7_gram21_run0 : Option (Grid 12) := box27702_7_gram21_run0Rows.map Grid.ofRows
private theorem box27702_7_gram21_run0_eq : (box27702_7_gram20_left.bind (run row27702Orientation.signs 31 0xb42042a7b263a263b26121b03210b26121b0b062b26121606183608380b1a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b3ba5343b1b031)) = box27702_7_gram21_run0 := by decide +kernel

private theorem box27702_7_gram21_run : box27702_7_gram20_left.bind (run row27702Orientation.signs 31 0xb42042a7b263a263b26121b03210b26121b0b062b26121606183608380b1a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b3ba5343b1b031) = box27702_7_gram21_run0 :=
  box27702_7_gram21_run0_eq

def box27702_7_gram21 : Tree 12 := .close 31 0xb42042a7b263a263b26121b03210b26121b0b062b26121606183608380b1a6b386b361b3a4938193ba83a983b083809163b9a3b898b391b3ba5343b1b031
private theorem box27702_7_gram21_checked : box27702_7_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram21_run (by decide +kernel)

private def box27702_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram20_right.bind (run row27702Orientation.signs 29 0x42a7a263a653a45365b154b143b1a2b142b1b261b490a49054903210a095a6b361b3a9836183908380b121b086b963b998b381b3ba8350b1b031))).map Grid.toRows)
private def box27702_7_gram22_run0 : Option (Grid 12) := box27702_7_gram22_run0Rows.map Grid.ofRows
private theorem box27702_7_gram22_run0_eq : (box27702_7_gram20_right.bind (run row27702Orientation.signs 29 0x42a7a263a653a45365b154b143b1a2b142b1b261b490a49054903210a095a6b361b3a9836183908380b121b086b963b998b381b3ba8350b1b031)) = box27702_7_gram22_run0 := by decide +kernel

private theorem box27702_7_gram22_run : box27702_7_gram20_right.bind (run row27702Orientation.signs 29 0x42a7a263a653a45365b154b143b1a2b142b1b261b490a49054903210a095a6b361b3a9836183908380b121b086b963b998b381b3ba8350b1b031) = box27702_7_gram22_run0 :=
  box27702_7_gram22_run0_eq

def box27702_7_gram22 : Tree 12 := .close 29 0x42a7a263a653a45365b154b143b1a2b142b1b261b490a49054903210a095a6b361b3a9836183908380b121b086b963b998b381b3ba8350b1b031
private theorem box27702_7_gram22_checked : box27702_7_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram22_run (by decide +kernel)

def box27702_7_gram20 : Tree 12 := .split 0 0x0 3 11 (-136424638172671) box27702_7_gram21 box27702_7_gram22
private theorem box27702_7_gram20_checked : box27702_7_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram20_run box27702_7_gram20_left_eq box27702_7_gram20_right_eq box27702_7_gram21_checked box27702_7_gram22_checked

private def box27702_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram19_right.bind (run row27702Orientation.signs 11 0x5341b08354b180b18091549091b343b150b1b041b031))).map Grid.toRows)
private def box27702_7_gram23_run0 : Option (Grid 12) := box27702_7_gram23_run0Rows.map Grid.ofRows
private theorem box27702_7_gram23_run0_eq : (box27702_7_gram19_right.bind (run row27702Orientation.signs 11 0x5341b08354b180b18091549091b343b150b1b041b031)) = box27702_7_gram23_run0 := by decide +kernel

private theorem box27702_7_gram23_run : box27702_7_gram19_right.bind (run row27702Orientation.signs 11 0x5341b08354b180b18091549091b343b150b1b041b031) = box27702_7_gram23_run0 :=
  box27702_7_gram23_run0_eq

private def box27702_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram23_run0 0 0 3 11 (-136424638172671) false).map Grid.toRows)
private def box27702_7_gram23_left : Option (Grid 12) := box27702_7_gram23_leftRows.map Grid.ofRows
private theorem box27702_7_gram23_left_eq : splitChild? row27702Orientation.signs box27702_7_gram23_run0 0 0 3 11 (-136424638172671) false = box27702_7_gram23_left := by decide +kernel

private def box27702_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram23_run0 0 0 3 11 (-136424638172671) true).map Grid.toRows)
private def box27702_7_gram23_right : Option (Grid 12) := box27702_7_gram23_rightRows.map Grid.ofRows
private theorem box27702_7_gram23_right_eq : splitChild? row27702Orientation.signs box27702_7_gram23_run0 0 0 3 11 (-136424638172671) true = box27702_7_gram23_right := by decide +kernel

private def box27702_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram23_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a263a653b06265b1b2612160321021b665b361b3a493a9836183608386b963b9a3b898b380b1))).map Grid.toRows)
private def box27702_7_gram24_run0 : Option (Grid 12) := box27702_7_gram24_run0Rows.map Grid.ofRows
private theorem box27702_7_gram24_run0_eq : (box27702_7_gram23_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a263a653b06265b1b2612160321021b665b361b3a493a9836183608386b963b9a3b898b380b1)) = box27702_7_gram24_run0 := by decide +kernel

private theorem box27702_7_gram24_run : box27702_7_gram23_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a263a653b06265b1b2612160321021b665b361b3a493a9836183608386b963b9a3b898b380b1) = box27702_7_gram24_run0 :=
  box27702_7_gram24_run0_eq

def box27702_7_gram24 : Tree 12 := .close 22 0xb42042a7b263a263a653b06265b1b2612160321021b665b361b3a493a9836183608386b963b9a3b898b380b1
private theorem box27702_7_gram24_checked : box27702_7_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram24_run (by decide +kernel)

private def box27702_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram23_right.bind (run row27702Orientation.signs 32 0xb42042a7a263a253b26121b0a4b85263b062b26152b0b490321021b0618390836083a653b06284b180b1b26165b361b3849381936183608321b086b963b998b391b381b380b3ba5380b150b1b031))).map Grid.toRows)
private def box27702_7_gram25_run0 : Option (Grid 12) := box27702_7_gram25_run0Rows.map Grid.ofRows
private theorem box27702_7_gram25_run0_eq : (box27702_7_gram23_right.bind (run row27702Orientation.signs 32 0xb42042a7a263a253b26121b0a4b85263b062b26152b0b490321021b0618390836083a653b06284b180b1b26165b361b3849381936183608321b086b963b998b391b381b380b3ba5380b150b1b031)) = box27702_7_gram25_run0 := by decide +kernel

private def box27702_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram25_run0.bind (run row27702Orientation.signs 7 0xb42042a7a263a253b26121b0a4b8))).map Grid.toRows)
private def box27702_7_gram25_run32 : Option (Grid 12) := box27702_7_gram25_run32Rows.map Grid.ofRows
private theorem box27702_7_gram25_run32_eq : (box27702_7_gram25_run0.bind (run row27702Orientation.signs 7 0xb42042a7a263a253b26121b0a4b8)) = box27702_7_gram25_run32 := by decide +kernel

private theorem box27702_7_gram25_run : box27702_7_gram23_right.bind (run row27702Orientation.signs 39 0xb42042a7a263a253b26121b0a4b85263b062b26152b0b490321021b0618390836083a653b06284b180b1b26165b361b3849381936183608321b086b963b998b391b381b380b3ba5380b150b1b031) = box27702_7_gram25_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xb42042a7a263a253b26121b0a4b85263b062b26152b0b490321021b0618390836083a653b06284b180b1b26165b361b3849381936183608321b086b963b998b391b381b380b3ba5380b150b1b031 box27702_7_gram25_run0_eq (box27702_7_gram25_run32_eq)

def box27702_7_gram25 : Tree 12 := .close 39 0xb42042a7a263a253b26121b0a4b85263b062b26152b0b490321021b0618390836083a653b06284b180b1b26165b361b3849381936183608321b086b963b998b391b381b380b3ba5380b150b1b031
private theorem box27702_7_gram25_checked : box27702_7_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram25_run (by decide +kernel)

def box27702_7_gram23 : Tree 12 := .split 11 0x5341b08354b180b18091549091b343b150b1b041b031 3 11 (-136424638172671) box27702_7_gram24 box27702_7_gram25
private theorem box27702_7_gram23_checked : box27702_7_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram23_run box27702_7_gram23_left_eq box27702_7_gram23_right_eq box27702_7_gram24_checked box27702_7_gram25_checked

def box27702_7_gram19 : Tree 12 := .split 0 0x0 1 11 (52954433453500) box27702_7_gram20 box27702_7_gram23
private theorem box27702_7_gram19_checked : box27702_7_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram19_run box27702_7_gram19_left_eq box27702_7_gram19_right_eq box27702_7_gram20_checked box27702_7_gram23_checked

def box27702_7_gram17 : Tree 12 := .split 5 0xa051a1b550b1b041b031 3 11 (-146470171347143) box27702_7_gram18 box27702_7_gram19
private theorem box27702_7_gram17_checked : box27702_7_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram17_run box27702_7_gram17_left_eq box27702_7_gram17_right_eq box27702_7_gram18_checked box27702_7_gram19_checked

def box27702_7_gram5 : Tree 12 := .split 6 0xa953a9b8a3b8a6b598b365b3 1 11 (42351822793260) box27702_7_gram6 box27702_7_gram17
private theorem box27702_7_gram5_checked : box27702_7_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram5_run box27702_7_gram5_left_eq box27702_7_gram5_right_eq box27702_7_gram6_checked box27702_7_gram17_checked

def box27702_7_gram3 : Tree 12 := .split 0 0x0 3 11 (-166561237696087) box27702_7_gram4 box27702_7_gram5
private theorem box27702_7_gram3_checked : box27702_7_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram3_run box27702_7_gram3_left_eq box27702_7_gram3_right_eq box27702_7_gram4_checked box27702_7_gram5_checked

private theorem box27702_7_gram26_run : box27702_7_gram2_right.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram2_right :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram2_right

private def box27702_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram2_right 0 0 3 11 (-158452335286986) false).map Grid.toRows)
private def box27702_7_gram26_left : Option (Grid 12) := box27702_7_gram26_leftRows.map Grid.ofRows
private theorem box27702_7_gram26_left_eq : splitChild? row27702Orientation.signs box27702_7_gram2_right 0 0 3 11 (-158452335286986) false = box27702_7_gram26_left := by decide +kernel

private def box27702_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram2_right 0 0 3 11 (-158452335286986) true).map Grid.toRows)
private def box27702_7_gram26_right : Option (Grid 12) := box27702_7_gram26_rightRows.map Grid.ofRows
private theorem box27702_7_gram26_right_eq : splitChild? row27702Orientation.signs box27702_7_gram2_right 0 0 3 11 (-158452335286986) true = box27702_7_gram26_right := by decide +kernel

private def box27702_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram26_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_7_gram27_run0 : Option (Grid 12) := box27702_7_gram27_run0Rows.map Grid.ofRows
private theorem box27702_7_gram27_run0_eq : (box27702_7_gram26_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_7_gram27_run0 := by decide +kernel

private theorem box27702_7_gram27_run : box27702_7_gram26_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_7_gram27_run0 :=
  box27702_7_gram27_run0_eq

def box27702_7_gram27 : Tree 12 := .close 1 0xb031
private theorem box27702_7_gram27_checked : box27702_7_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram27_run (by decide +kernel)

private def box27702_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram26_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3))).map Grid.toRows)
private def box27702_7_gram28_run0 : Option (Grid 12) := box27702_7_gram28_run0Rows.map Grid.ofRows
private theorem box27702_7_gram28_run0_eq : (box27702_7_gram26_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3)) = box27702_7_gram28_run0 := by decide +kernel

private theorem box27702_7_gram28_run : box27702_7_gram26_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3) = box27702_7_gram28_run0 :=
  box27702_7_gram28_run0_eq

private def box27702_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram28_run0 0 0 1 11 (84762265434220) false).map Grid.toRows)
private def box27702_7_gram28_left : Option (Grid 12) := box27702_7_gram28_leftRows.map Grid.ofRows
private theorem box27702_7_gram28_left_eq : splitChild? row27702Orientation.signs box27702_7_gram28_run0 0 0 1 11 (84762265434220) false = box27702_7_gram28_left := by decide +kernel

private def box27702_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram28_run0 0 0 1 11 (84762265434220) true).map Grid.toRows)
private def box27702_7_gram28_right : Option (Grid 12) := box27702_7_gram28_rightRows.map Grid.ofRows
private theorem box27702_7_gram28_right_eq : splitChild? row27702Orientation.signs box27702_7_gram28_run0 0 0 1 11 (84762265434220) true = box27702_7_gram28_right := by decide +kernel

private def box27702_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram28_left.bind (run row27702Orientation.signs 5 0x9140549043b150b1b031))).map Grid.toRows)
private def box27702_7_gram29_run0 : Option (Grid 12) := box27702_7_gram29_run0Rows.map Grid.ofRows
private theorem box27702_7_gram29_run0_eq : (box27702_7_gram28_left.bind (run row27702Orientation.signs 5 0x9140549043b150b1b031)) = box27702_7_gram29_run0 := by decide +kernel

private theorem box27702_7_gram29_run : box27702_7_gram28_left.bind (run row27702Orientation.signs 5 0x9140549043b150b1b031) = box27702_7_gram29_run0 :=
  box27702_7_gram29_run0_eq

private def box27702_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram29_run0 0 0 3 11 (-142415720142592) false).map Grid.toRows)
private def box27702_7_gram29_left : Option (Grid 12) := box27702_7_gram29_leftRows.map Grid.ofRows
private theorem box27702_7_gram29_left_eq : splitChild? row27702Orientation.signs box27702_7_gram29_run0 0 0 3 11 (-142415720142592) false = box27702_7_gram29_left := by decide +kernel

private def box27702_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram29_run0 0 0 3 11 (-142415720142592) true).map Grid.toRows)
private def box27702_7_gram29_right : Option (Grid 12) := box27702_7_gram29_rightRows.map Grid.ofRows
private theorem box27702_7_gram29_right_eq : splitChild? row27702Orientation.signs box27702_7_gram29_run0 0 0 3 11 (-142415720142592) true = box27702_7_gram29_right := by decide +kernel

private def box27702_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram29_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_7_gram30_run0 : Option (Grid 12) := box27702_7_gram30_run0Rows.map Grid.ofRows
private theorem box27702_7_gram30_run0_eq : (box27702_7_gram29_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_7_gram30_run0 := by decide +kernel

private theorem box27702_7_gram30_run : box27702_7_gram29_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_7_gram30_run0 :=
  box27702_7_gram30_run0_eq

def box27702_7_gram30 : Tree 12 := .close 1 0xb031
private theorem box27702_7_gram30_checked : box27702_7_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram30_run (by decide +kernel)

private def box27702_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram29_right.bind (run row27702Orientation.signs 19 0x52b0b4906183b06250b152b665b361b384938193b08390836083809186b963b998b391b3ba83))).map Grid.toRows)
private def box27702_7_gram31_run0 : Option (Grid 12) := box27702_7_gram31_run0Rows.map Grid.ofRows
private theorem box27702_7_gram31_run0_eq : (box27702_7_gram29_right.bind (run row27702Orientation.signs 19 0x52b0b4906183b06250b152b665b361b384938193b08390836083809186b963b998b391b3ba83)) = box27702_7_gram31_run0 := by decide +kernel

private theorem box27702_7_gram31_run : box27702_7_gram29_right.bind (run row27702Orientation.signs 19 0x52b0b4906183b06250b152b665b361b384938193b08390836083809186b963b998b391b3ba83) = box27702_7_gram31_run0 :=
  box27702_7_gram31_run0_eq

private def box27702_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram31_run0 0 0 1 11 (74159654773980) false).map Grid.toRows)
private def box27702_7_gram31_left : Option (Grid 12) := box27702_7_gram31_leftRows.map Grid.ofRows
private theorem box27702_7_gram31_left_eq : splitChild? row27702Orientation.signs box27702_7_gram31_run0 0 0 1 11 (74159654773980) false = box27702_7_gram31_left := by decide +kernel

private def box27702_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram31_run0 0 0 1 11 (74159654773980) true).map Grid.toRows)
private def box27702_7_gram31_right : Option (Grid 12) := box27702_7_gram31_rightRows.map Grid.ofRows
private theorem box27702_7_gram31_right_eq : splitChild? row27702Orientation.signs box27702_7_gram31_run0 0 0 1 11 (74159654773980) true = box27702_7_gram31_right := by decide +kernel

private def box27702_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram31_left.bind (run row27702Orientation.signs 13 0xb062b24042a7a263a65353413250a4b865b184b154b150b1b031))).map Grid.toRows)
private def box27702_7_gram32_run0 : Option (Grid 12) := box27702_7_gram32_run0Rows.map Grid.ofRows
private theorem box27702_7_gram32_run0_eq : (box27702_7_gram31_left.bind (run row27702Orientation.signs 13 0xb062b24042a7a263a65353413250a4b865b184b154b150b1b031)) = box27702_7_gram32_run0 := by decide +kernel

private theorem box27702_7_gram32_run : box27702_7_gram31_left.bind (run row27702Orientation.signs 13 0xb062b24042a7a263a65353413250a4b865b184b154b150b1b031) = box27702_7_gram32_run0 :=
  box27702_7_gram32_run0_eq

def box27702_7_gram32 : Tree 12 := .close 13 0xb062b24042a7a263a65353413250a4b865b184b154b150b1b031
private theorem box27702_7_gram32_checked : box27702_7_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram32_run (by decide +kernel)

private def box27702_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram31_right.bind (run row27702Orientation.signs 11 0xb06360b2b062b26060b99083b063806360b280b1b031))).map Grid.toRows)
private def box27702_7_gram33_run0 : Option (Grid 12) := box27702_7_gram33_run0Rows.map Grid.ofRows
private theorem box27702_7_gram33_run0_eq : (box27702_7_gram31_right.bind (run row27702Orientation.signs 11 0xb06360b2b062b26060b99083b063806360b280b1b031)) = box27702_7_gram33_run0 := by decide +kernel

private theorem box27702_7_gram33_run : box27702_7_gram31_right.bind (run row27702Orientation.signs 11 0xb06360b2b062b26060b99083b063806360b280b1b031) = box27702_7_gram33_run0 :=
  box27702_7_gram33_run0_eq

def box27702_7_gram33 : Tree 12 := .close 11 0xb06360b2b062b26060b99083b063806360b280b1b031
private theorem box27702_7_gram33_checked : box27702_7_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram33_run (by decide +kernel)

def box27702_7_gram31 : Tree 12 := .split 19 0x52b0b4906183b06250b152b665b361b384938193b08390836083809186b963b998b391b3ba83 1 11 (74159654773980) box27702_7_gram32 box27702_7_gram33
private theorem box27702_7_gram31_checked : box27702_7_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram31_run box27702_7_gram31_left_eq box27702_7_gram31_right_eq box27702_7_gram32_checked box27702_7_gram33_checked

def box27702_7_gram29 : Tree 12 := .split 5 0x9140549043b150b1b031 3 11 (-142415720142592) box27702_7_gram30 box27702_7_gram31
private theorem box27702_7_gram29_checked : box27702_7_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram29_run box27702_7_gram29_left_eq box27702_7_gram29_right_eq box27702_7_gram30_checked box27702_7_gram31_checked

private def box27702_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram28_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_7_gram34_run0 : Option (Grid 12) := box27702_7_gram34_run0Rows.map Grid.ofRows
private theorem box27702_7_gram34_run0_eq : (box27702_7_gram28_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_7_gram34_run0 := by decide +kernel

private theorem box27702_7_gram34_run : box27702_7_gram28_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_7_gram34_run0 :=
  box27702_7_gram34_run0_eq

def box27702_7_gram34 : Tree 12 := .close 1 0xb031
private theorem box27702_7_gram34_checked : box27702_7_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram34_run (by decide +kernel)

def box27702_7_gram28 : Tree 12 := .split 3 0xa3b8a6b565b3 1 11 (84762265434220) box27702_7_gram29 box27702_7_gram34
private theorem box27702_7_gram28_checked : box27702_7_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram28_run box27702_7_gram28_left_eq box27702_7_gram28_right_eq box27702_7_gram29_checked box27702_7_gram34_checked

def box27702_7_gram26 : Tree 12 := .split 0 0x0 3 11 (-158452335286986) box27702_7_gram27 box27702_7_gram28
private theorem box27702_7_gram26_checked : box27702_7_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram26_run box27702_7_gram26_left_eq box27702_7_gram26_right_eq box27702_7_gram27_checked box27702_7_gram28_checked

def box27702_7_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (63557044113740) box27702_7_gram3 box27702_7_gram26
theorem box27702_7_gram2_checked : box27702_7_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram2_run box27702_7_gram2_left_eq box27702_7_gram2_right_eq box27702_7_gram3_checked box27702_7_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
