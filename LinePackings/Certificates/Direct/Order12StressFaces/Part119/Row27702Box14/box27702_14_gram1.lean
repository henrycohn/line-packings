module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram0_left.bind (run row27702Orientation.signs 3 0xa3b8b3a8ba53))).map Grid.toRows)
private def box27702_14_gram1_run0 : Option (Grid 12) := box27702_14_gram1_run0Rows.map Grid.ofRows
private theorem box27702_14_gram1_run0_eq : (box27702_14_gram0_left.bind (run row27702Orientation.signs 3 0xa3b8b3a8ba53)) = box27702_14_gram1_run0 := by decide +kernel

private theorem box27702_14_gram1_run : box27702_14_gram0_left.bind (run row27702Orientation.signs 3 0xa3b8b3a8ba53) = box27702_14_gram1_run0 :=
  box27702_14_gram1_run0_eq

private def box27702_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram1_run0 0 0 1 11 (72090623409845) false).map Grid.toRows)
private def box27702_14_gram1_left : Option (Grid 12) := box27702_14_gram1_leftRows.map Grid.ofRows
private theorem box27702_14_gram1_left_eq : splitChild? row27702Orientation.signs box27702_14_gram1_run0 0 0 1 11 (72090623409845) false = box27702_14_gram1_left := by decide +kernel

private def box27702_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram1_run0 0 0 1 11 (72090623409845) true).map Grid.toRows)
private def box27702_14_gram1_right : Option (Grid 12) := box27702_14_gram1_rightRows.map Grid.ofRows
private theorem box27702_14_gram1_right_eq : splitChild? row27702Orientation.signs box27702_14_gram1_run0 0 0 1 11 (72090623409845) true = box27702_14_gram1_right := by decide +kernel

private theorem box27702_14_gram2_run : box27702_14_gram1_left.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram1_left :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram1_left

private def box27702_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram1_left 0 0 3 11 (-165632247761433) false).map Grid.toRows)
private def box27702_14_gram2_left : Option (Grid 12) := box27702_14_gram2_leftRows.map Grid.ofRows
private theorem box27702_14_gram2_left_eq : splitChild? row27702Orientation.signs box27702_14_gram1_left 0 0 3 11 (-165632247761433) false = box27702_14_gram2_left := by decide +kernel

private def box27702_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram1_left 0 0 3 11 (-165632247761433) true).map Grid.toRows)
private def box27702_14_gram2_right : Option (Grid 12) := box27702_14_gram2_rightRows.map Grid.ofRows
private theorem box27702_14_gram2_right_eq : splitChild? row27702Orientation.signs box27702_14_gram1_left 0 0 3 11 (-165632247761433) true = box27702_14_gram2_right := by decide +kernel

private def box27702_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram2_left.bind (run row27702Orientation.signs 2 0xba83ba53))).map Grid.toRows)
private def box27702_14_gram3_run0 : Option (Grid 12) := box27702_14_gram3_run0Rows.map Grid.ofRows
private theorem box27702_14_gram3_run0_eq : (box27702_14_gram2_left.bind (run row27702Orientation.signs 2 0xba83ba53)) = box27702_14_gram3_run0 := by decide +kernel

private theorem box27702_14_gram3_run : box27702_14_gram2_left.bind (run row27702Orientation.signs 2 0xba83ba53) = box27702_14_gram3_run0 :=
  box27702_14_gram3_run0_eq

def box27702_14_gram3 : Tree 12 := .close 2 0xba83ba53
private theorem box27702_14_gram3_checked : box27702_14_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram3_run (by decide +kernel)

private def box27702_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram2_right.bind (run row27702Orientation.signs 6 0xa3b8a6b565b3ba8363b9a3b8))).map Grid.toRows)
private def box27702_14_gram4_run0 : Option (Grid 12) := box27702_14_gram4_run0Rows.map Grid.ofRows
private theorem box27702_14_gram4_run0_eq : (box27702_14_gram2_right.bind (run row27702Orientation.signs 6 0xa3b8a6b565b3ba8363b9a3b8)) = box27702_14_gram4_run0 := by decide +kernel

private theorem box27702_14_gram4_run : box27702_14_gram2_right.bind (run row27702Orientation.signs 6 0xa3b8a6b565b3ba8363b9a3b8) = box27702_14_gram4_run0 :=
  box27702_14_gram4_run0_eq

private def box27702_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram4_run0 0 0 1 11 (50434492834277) false).map Grid.toRows)
private def box27702_14_gram4_left : Option (Grid 12) := box27702_14_gram4_leftRows.map Grid.ofRows
private theorem box27702_14_gram4_left_eq : splitChild? row27702Orientation.signs box27702_14_gram4_run0 0 0 1 11 (50434492834277) false = box27702_14_gram4_left := by decide +kernel

private def box27702_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram4_run0 0 0 1 11 (50434492834277) true).map Grid.toRows)
private def box27702_14_gram4_right : Option (Grid 12) := box27702_14_gram4_rightRows.map Grid.ofRows
private theorem box27702_14_gram4_right_eq : splitChild? row27702Orientation.signs box27702_14_gram4_run0 0 0 1 11 (50434492834277) true = box27702_14_gram4_right := by decide +kernel

private theorem box27702_14_gram5_run : box27702_14_gram4_left.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram4_left :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram4_left

private def box27702_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram4_left 0 0 3 11 (-147996486316489) false).map Grid.toRows)
private def box27702_14_gram5_left : Option (Grid 12) := box27702_14_gram5_leftRows.map Grid.ofRows
private theorem box27702_14_gram5_left_eq : splitChild? row27702Orientation.signs box27702_14_gram4_left 0 0 3 11 (-147996486316489) false = box27702_14_gram5_left := by decide +kernel

private def box27702_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram4_left 0 0 3 11 (-147996486316489) true).map Grid.toRows)
private def box27702_14_gram5_right : Option (Grid 12) := box27702_14_gram5_rightRows.map Grid.ofRows
private theorem box27702_14_gram5_right_eq : splitChild? row27702Orientation.signs box27702_14_gram4_left 0 0 3 11 (-147996486316489) true = box27702_14_gram5_right := by decide +kernel

private def box27702_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram5_left.bind (run row27702Orientation.signs 16 0xa6b3ba83a9836183b083809186b9a3b88193ba83986363b998b391b361b3ba53))).map Grid.toRows)
private def box27702_14_gram6_run0 : Option (Grid 12) := box27702_14_gram6_run0Rows.map Grid.ofRows
private theorem box27702_14_gram6_run0_eq : (box27702_14_gram5_left.bind (run row27702Orientation.signs 16 0xa6b3ba83a9836183b083809186b9a3b88193ba83986363b998b391b361b3ba53)) = box27702_14_gram6_run0 := by decide +kernel

private theorem box27702_14_gram6_run : box27702_14_gram5_left.bind (run row27702Orientation.signs 16 0xa6b3ba83a9836183b083809186b9a3b88193ba83986363b998b391b361b3ba53) = box27702_14_gram6_run0 :=
  box27702_14_gram6_run0_eq

private def box27702_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram6_run0 0 0 1 11 (39606427546493) false).map Grid.toRows)
private def box27702_14_gram6_left : Option (Grid 12) := box27702_14_gram6_leftRows.map Grid.ofRows
private theorem box27702_14_gram6_left_eq : splitChild? row27702Orientation.signs box27702_14_gram6_run0 0 0 1 11 (39606427546493) false = box27702_14_gram6_left := by decide +kernel

private def box27702_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram6_run0 0 0 1 11 (39606427546493) true).map Grid.toRows)
private def box27702_14_gram6_right : Option (Grid 12) := box27702_14_gram6_rightRows.map Grid.ofRows
private theorem box27702_14_gram6_right_eq : splitChild? row27702Orientation.signs box27702_14_gram6_run0 0 0 1 11 (39606427546493) true = box27702_14_gram6_right := by decide +kernel

private def box27702_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram6_left.bind (run row27702Orientation.signs 5 0x2160608343b180b1b031))).map Grid.toRows)
private def box27702_14_gram7_run0 : Option (Grid 12) := box27702_14_gram7_run0Rows.map Grid.ofRows
private theorem box27702_14_gram7_run0_eq : (box27702_14_gram6_left.bind (run row27702Orientation.signs 5 0x2160608343b180b1b031)) = box27702_14_gram7_run0 := by decide +kernel

private theorem box27702_14_gram7_run : box27702_14_gram6_left.bind (run row27702Orientation.signs 5 0x2160608343b180b1b031) = box27702_14_gram7_run0 :=
  box27702_14_gram7_run0_eq

private def box27702_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram7_run0 0 0 3 11 (-156814367038961) false).map Grid.toRows)
private def box27702_14_gram7_left : Option (Grid 12) := box27702_14_gram7_leftRows.map Grid.ofRows
private theorem box27702_14_gram7_left_eq : splitChild? row27702Orientation.signs box27702_14_gram7_run0 0 0 3 11 (-156814367038961) false = box27702_14_gram7_left := by decide +kernel

private def box27702_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram7_run0 0 0 3 11 (-156814367038961) true).map Grid.toRows)
private def box27702_14_gram7_right : Option (Grid 12) := box27702_14_gram7_rightRows.map Grid.ofRows
private theorem box27702_14_gram7_right_eq : splitChild? row27702Orientation.signs box27702_14_gram7_run0 0 0 3 11 (-156814367038961) true = box27702_14_gram7_right := by decide +kernel

private def box27702_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram7_left.bind (run row27702Orientation.signs 12 0x312032b992b621b6b263b26121303210b3a821b661b3ba53))).map Grid.toRows)
private def box27702_14_gram8_run0 : Option (Grid 12) := box27702_14_gram8_run0Rows.map Grid.ofRows
private theorem box27702_14_gram8_run0_eq : (box27702_14_gram7_left.bind (run row27702Orientation.signs 12 0x312032b992b621b6b263b26121303210b3a821b661b3ba53)) = box27702_14_gram8_run0 := by decide +kernel

private theorem box27702_14_gram8_run : box27702_14_gram7_left.bind (run row27702Orientation.signs 12 0x312032b992b621b6b263b26121303210b3a821b661b3ba53) = box27702_14_gram8_run0 :=
  box27702_14_gram8_run0_eq

def box27702_14_gram8 : Tree 12 := .close 12 0x312032b992b621b6b263b26121303210b3a821b661b3ba53
private theorem box27702_14_gram8_checked : box27702_14_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram8_run (by decide +kernel)

private def box27702_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram7_right.bind (run row27702Orientation.signs 27 0xb062b24042a7a263b06240b142b0b490321090836083b26121b080b3b062b2612160a6b386b361b3a4936183608386b963b9a3b898b3))).map Grid.toRows)
private def box27702_14_gram9_run0 : Option (Grid 12) := box27702_14_gram9_run0Rows.map Grid.ofRows
private theorem box27702_14_gram9_run0_eq : (box27702_14_gram7_right.bind (run row27702Orientation.signs 27 0xb062b24042a7a263b06240b142b0b490321090836083b26121b080b3b062b2612160a6b386b361b3a4936183608386b963b9a3b898b3)) = box27702_14_gram9_run0 := by decide +kernel

private theorem box27702_14_gram9_run : box27702_14_gram7_right.bind (run row27702Orientation.signs 27 0xb062b24042a7a263b06240b142b0b490321090836083b26121b080b3b062b2612160a6b386b361b3a4936183608386b963b9a3b898b3) = box27702_14_gram9_run0 :=
  box27702_14_gram9_run0_eq

def box27702_14_gram9 : Tree 12 := .close 27 0xb062b24042a7a263b06240b142b0b490321090836083b26121b080b3b062b2612160a6b386b361b3a4936183608386b963b9a3b898b3
private theorem box27702_14_gram9_checked : box27702_14_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram9_run (by decide +kernel)

def box27702_14_gram7 : Tree 12 := .split 5 0x2160608343b180b1b031 3 11 (-156814367038961) box27702_14_gram8 box27702_14_gram9
private theorem box27702_14_gram7_checked : box27702_14_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram7_run box27702_14_gram7_left_eq box27702_14_gram7_right_eq box27702_14_gram8_checked box27702_14_gram9_checked

private def box27702_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram6_right.bind (run row27702Orientation.signs 26 0x312032b992b621b6b24042a7a26342b0b4903210b062b2614031216021b6a6b565b361b3a4939083608360b253b143b180b1b031))).map Grid.toRows)
private def box27702_14_gram10_run0 : Option (Grid 12) := box27702_14_gram10_run0Rows.map Grid.ofRows
private theorem box27702_14_gram10_run0_eq : (box27702_14_gram6_right.bind (run row27702Orientation.signs 26 0x312032b992b621b6b24042a7a26342b0b4903210b062b2614031216021b6a6b565b361b3a4939083608360b253b143b180b1b031)) = box27702_14_gram10_run0 := by decide +kernel

private theorem box27702_14_gram10_run : box27702_14_gram6_right.bind (run row27702Orientation.signs 26 0x312032b992b621b6b24042a7a26342b0b4903210b062b2614031216021b6a6b565b361b3a4939083608360b253b143b180b1b031) = box27702_14_gram10_run0 :=
  box27702_14_gram10_run0_eq

def box27702_14_gram10 : Tree 12 := .close 26 0x312032b992b621b6b24042a7a26342b0b4903210b062b2614031216021b6a6b565b361b3a4939083608360b253b143b180b1b031
private theorem box27702_14_gram10_checked : box27702_14_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram10_run (by decide +kernel)

def box27702_14_gram6 : Tree 12 := .split 16 0xa6b3ba83a9836183b083809186b9a3b88193ba83986363b998b391b361b3ba53 1 11 (39606427546493) box27702_14_gram7 box27702_14_gram10
private theorem box27702_14_gram6_checked : box27702_14_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram6_run box27702_14_gram6_left_eq box27702_14_gram6_right_eq box27702_14_gram7_checked box27702_14_gram10_checked

private def box27702_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram5_right.bind (run row27702Orientation.signs 6 0xb08361b38093918363b998b3))).map Grid.toRows)
private def box27702_14_gram11_run0 : Option (Grid 12) := box27702_14_gram11_run0Rows.map Grid.ofRows
private theorem box27702_14_gram11_run0_eq : (box27702_14_gram5_right.bind (run row27702Orientation.signs 6 0xb08361b38093918363b998b3)) = box27702_14_gram11_run0 := by decide +kernel

private theorem box27702_14_gram11_run : box27702_14_gram5_right.bind (run row27702Orientation.signs 6 0xb08361b38093918363b998b3) = box27702_14_gram11_run0 :=
  box27702_14_gram11_run0_eq

private def box27702_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram11_run0 0 0 1 11 (39606427546493) false).map Grid.toRows)
private def box27702_14_gram11_left : Option (Grid 12) := box27702_14_gram11_leftRows.map Grid.ofRows
private theorem box27702_14_gram11_left_eq : splitChild? row27702Orientation.signs box27702_14_gram11_run0 0 0 1 11 (39606427546493) false = box27702_14_gram11_left := by decide +kernel

private def box27702_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram11_run0 0 0 1 11 (39606427546493) true).map Grid.toRows)
private def box27702_14_gram11_right : Option (Grid 12) := box27702_14_gram11_rightRows.map Grid.ofRows
private theorem box27702_14_gram11_right_eq : splitChild? row27702Orientation.signs box27702_14_gram11_run0 0 0 1 11 (39606427546493) true = box27702_14_gram11_right := by decide +kernel

private def box27702_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram11_left.bind (run row27702Orientation.signs 10 0xb26121b0b26121b0b26121b0619391b391b0b031))).map Grid.toRows)
private def box27702_14_gram12_run0 : Option (Grid 12) := box27702_14_gram12_run0Rows.map Grid.ofRows
private theorem box27702_14_gram12_run0_eq : (box27702_14_gram11_left.bind (run row27702Orientation.signs 10 0xb26121b0b26121b0b26121b0619391b391b0b031)) = box27702_14_gram12_run0 := by decide +kernel

private theorem box27702_14_gram12_run : box27702_14_gram11_left.bind (run row27702Orientation.signs 10 0xb26121b0b26121b0b26121b0619391b391b0b031) = box27702_14_gram12_run0 :=
  box27702_14_gram12_run0_eq

private def box27702_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram12_run0 0 0 3 11 (-139178605594017) false).map Grid.toRows)
private def box27702_14_gram12_left : Option (Grid 12) := box27702_14_gram12_leftRows.map Grid.ofRows
private theorem box27702_14_gram12_left_eq : splitChild? row27702Orientation.signs box27702_14_gram12_run0 0 0 3 11 (-139178605594017) false = box27702_14_gram12_left := by decide +kernel

private def box27702_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram12_run0 0 0 3 11 (-139178605594017) true).map Grid.toRows)
private def box27702_14_gram12_right : Option (Grid 12) := box27702_14_gram12_rightRows.map Grid.ofRows
private theorem box27702_14_gram12_right_eq : splitChild? row27702Orientation.signs box27702_14_gram12_run0 0 0 3 11 (-139178605594017) true = box27702_14_gram12_right := by decide +kernel

private def box27702_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram12_left.bind (run row27702Orientation.signs 19 0x42a7a274a493a983a26343b142b1b26121b0321063b932b9a3b892b698b3a6b361b3ba83ba53))).map Grid.toRows)
private def box27702_14_gram13_run0 : Option (Grid 12) := box27702_14_gram13_run0Rows.map Grid.ofRows
private theorem box27702_14_gram13_run0_eq : (box27702_14_gram12_left.bind (run row27702Orientation.signs 19 0x42a7a274a493a983a26343b142b1b26121b0321063b932b9a3b892b698b3a6b361b3ba83ba53)) = box27702_14_gram13_run0 := by decide +kernel

private theorem box27702_14_gram13_run : box27702_14_gram12_left.bind (run row27702Orientation.signs 19 0x42a7a274a493a983a26343b142b1b26121b0321063b932b9a3b892b698b3a6b361b3ba83ba53) = box27702_14_gram13_run0 :=
  box27702_14_gram13_run0_eq

def box27702_14_gram13 : Tree 12 := .close 19 0x42a7a274a493a983a26343b142b1b26121b0321063b932b9a3b892b698b3a6b361b3ba83ba53
private theorem box27702_14_gram13_checked : box27702_14_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram13_run (by decide +kernel)

private def box27702_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram12_right.bind (run row27702Orientation.signs 21 0x42a7a493a983a26342b1b261326121b0321063b998b3a6b361b3ba83b26343b132b1b261b03121b03210))).map Grid.toRows)
private def box27702_14_gram14_run0 : Option (Grid 12) := box27702_14_gram14_run0Rows.map Grid.ofRows
private theorem box27702_14_gram14_run0_eq : (box27702_14_gram12_right.bind (run row27702Orientation.signs 21 0x42a7a493a983a26342b1b261326121b0321063b998b3a6b361b3ba83b26343b132b1b261b03121b03210)) = box27702_14_gram14_run0 := by decide +kernel

private theorem box27702_14_gram14_run : box27702_14_gram12_right.bind (run row27702Orientation.signs 21 0x42a7a493a983a26342b1b261326121b0321063b998b3a6b361b3ba83b26343b132b1b261b03121b03210) = box27702_14_gram14_run0 :=
  box27702_14_gram14_run0_eq

def box27702_14_gram14 : Tree 12 := .close 21 0x42a7a493a983a26342b1b261326121b0321063b998b3a6b361b3ba83b26343b132b1b261b03121b03210
private theorem box27702_14_gram14_checked : box27702_14_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram14_run (by decide +kernel)

def box27702_14_gram12 : Tree 12 := .split 10 0xb26121b0b26121b0b26121b0619391b391b0b031 3 11 (-139178605594017) box27702_14_gram13 box27702_14_gram14
private theorem box27702_14_gram12_checked : box27702_14_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram12_run box27702_14_gram12_left_eq box27702_14_gram12_right_eq box27702_14_gram13_checked box27702_14_gram14_checked

private def box27702_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram11_right.bind (run row27702Orientation.signs 6 0xb08380b1b083809191b3b031))).map Grid.toRows)
private def box27702_14_gram15_run0 : Option (Grid 12) := box27702_14_gram15_run0Rows.map Grid.ofRows
private theorem box27702_14_gram15_run0_eq : (box27702_14_gram11_right.bind (run row27702Orientation.signs 6 0xb08380b1b083809191b3b031)) = box27702_14_gram15_run0 := by decide +kernel

private theorem box27702_14_gram15_run : box27702_14_gram11_right.bind (run row27702Orientation.signs 6 0xb08380b1b083809191b3b031) = box27702_14_gram15_run0 :=
  box27702_14_gram15_run0_eq

private def box27702_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram15_run0 0 0 3 11 (-139178605594017) false).map Grid.toRows)
private def box27702_14_gram15_left : Option (Grid 12) := box27702_14_gram15_leftRows.map Grid.ofRows
private theorem box27702_14_gram15_left_eq : splitChild? row27702Orientation.signs box27702_14_gram15_run0 0 0 3 11 (-139178605594017) false = box27702_14_gram15_left := by decide +kernel

private def box27702_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram15_run0 0 0 3 11 (-139178605594017) true).map Grid.toRows)
private def box27702_14_gram15_right : Option (Grid 12) := box27702_14_gram15_rightRows.map Grid.ofRows
private theorem box27702_14_gram15_right_eq : splitChild? row27702Orientation.signs box27702_14_gram15_run0 0 0 3 11 (-139178605594017) true = box27702_14_gram15_right := by decide +kernel

private def box27702_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram15_left.bind (run row27702Orientation.signs 32 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b06280b36083b062b261216080b361836083b062a6b386b361b38193ba83a983608386b963b9a3b898b391b380b3ba83b083ba5380b1b031))).map Grid.toRows)
private def box27702_14_gram16_run0 : Option (Grid 12) := box27702_14_gram16_run0Rows.map Grid.ofRows
private theorem box27702_14_gram16_run0_eq : (box27702_14_gram15_left.bind (run row27702Orientation.signs 32 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b06280b36083b062b261216080b361836083b062a6b386b361b38193ba83a983608386b963b9a3b898b391b380b3ba83b083ba5380b1b031)) = box27702_14_gram16_run0 := by decide +kernel

private def box27702_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram16_run0.bind (run row27702Orientation.signs 28 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062))).map Grid.toRows)
private def box27702_14_gram16_run32 : Option (Grid 12) := box27702_14_gram16_run32Rows.map Grid.ofRows
private theorem box27702_14_gram16_run32_eq : (box27702_14_gram16_run0.bind (run row27702Orientation.signs 28 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062)) = box27702_14_gram16_run32 := by decide +kernel

private theorem box27702_14_gram16_run : box27702_14_gram15_left.bind (run row27702Orientation.signs 60 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b06280b36083b062b261216080b361836083b062a6b386b361b38193ba83a983608386b963b9a3b898b391b380b3ba83b083ba5380b1b031) = box27702_14_gram16_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b06280b36083b062b261216080b361836083b062a6b386b361b38193ba83a983608386b963b9a3b898b391b380b3ba83b083ba5380b1b031 box27702_14_gram16_run0_eq (box27702_14_gram16_run32_eq)

private def box27702_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram16_run32 0 0 1 11 (45020460190385) false).map Grid.toRows)
private def box27702_14_gram16_left : Option (Grid 12) := box27702_14_gram16_leftRows.map Grid.ofRows
private theorem box27702_14_gram16_left_eq : splitChild? row27702Orientation.signs box27702_14_gram16_run32 0 0 1 11 (45020460190385) false = box27702_14_gram16_left := by decide +kernel

private def box27702_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram16_run32 0 0 1 11 (45020460190385) true).map Grid.toRows)
private def box27702_14_gram16_right : Option (Grid 12) := box27702_14_gram16_rightRows.map Grid.ofRows
private theorem box27702_14_gram16_right_eq : splitChild? row27702Orientation.signs box27702_14_gram16_run32 0 0 1 11 (45020460190385) true = box27702_14_gram16_right := by decide +kernel

private def box27702_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram16_left.bind (run row27702Orientation.signs 12 0xb062b24042a7a493a263a95353b143b140b1b031b4903210))).map Grid.toRows)
private def box27702_14_gram17_run0 : Option (Grid 12) := box27702_14_gram17_run0Rows.map Grid.ofRows
private theorem box27702_14_gram17_run0_eq : (box27702_14_gram16_left.bind (run row27702Orientation.signs 12 0xb062b24042a7a493a263a95353b143b140b1b031b4903210)) = box27702_14_gram17_run0 := by decide +kernel

private theorem box27702_14_gram17_run : box27702_14_gram16_left.bind (run row27702Orientation.signs 12 0xb062b24042a7a493a263a95353b143b140b1b031b4903210) = box27702_14_gram17_run0 :=
  box27702_14_gram17_run0_eq

def box27702_14_gram17 : Tree 12 := .close 12 0xb062b24042a7a493a263a95353b143b140b1b031b4903210
private theorem box27702_14_gram17_checked : box27702_14_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram17_run (by decide +kernel)

private def box27702_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram16_right.bind (run row27702Orientation.signs 12 0xb42042a7a493b263a26332505210321052b665b343b150b1))).map Grid.toRows)
private def box27702_14_gram18_run0 : Option (Grid 12) := box27702_14_gram18_run0Rows.map Grid.ofRows
private theorem box27702_14_gram18_run0_eq : (box27702_14_gram16_right.bind (run row27702Orientation.signs 12 0xb42042a7a493b263a26332505210321052b665b343b150b1)) = box27702_14_gram18_run0 := by decide +kernel

private theorem box27702_14_gram18_run : box27702_14_gram16_right.bind (run row27702Orientation.signs 12 0xb42042a7a493b263a26332505210321052b665b343b150b1) = box27702_14_gram18_run0 :=
  box27702_14_gram18_run0_eq

def box27702_14_gram18 : Tree 12 := .close 12 0xb42042a7a493b263a26332505210321052b665b343b150b1
private theorem box27702_14_gram18_checked : box27702_14_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram18_run (by decide +kernel)

def box27702_14_gram16 : Tree 12 := .split 60 0x908321b080b3b062b26121b06083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b062b26121b080b36083b06280b36083b062b261216080b361836083b062a6b386b361b38193ba83a983608386b963b9a3b898b391b380b3ba83b083ba5380b1b031 1 11 (45020460190385) box27702_14_gram17 box27702_14_gram18
private theorem box27702_14_gram16_checked : box27702_14_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram16_run box27702_14_gram16_left_eq box27702_14_gram16_right_eq box27702_14_gram17_checked box27702_14_gram18_checked

private def box27702_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram15_right.bind (run row27702Orientation.signs 30 0xb42042a7a49343b1a2b1b261403121b0b49061b3908343b180b140b1b26121b0b49061b991b361b3a983908363b991b8a1b598b381b3ba8380b1b031))).map Grid.toRows)
private def box27702_14_gram19_run0 : Option (Grid 12) := box27702_14_gram19_run0Rows.map Grid.ofRows
private theorem box27702_14_gram19_run0_eq : (box27702_14_gram15_right.bind (run row27702Orientation.signs 30 0xb42042a7a49343b1a2b1b261403121b0b49061b3908343b180b140b1b26121b0b49061b991b361b3a983908363b991b8a1b598b381b3ba8380b1b031)) = box27702_14_gram19_run0 := by decide +kernel

private theorem box27702_14_gram19_run : box27702_14_gram15_right.bind (run row27702Orientation.signs 30 0xb42042a7a49343b1a2b1b261403121b0b49061b3908343b180b140b1b26121b0b49061b991b361b3a983908363b991b8a1b598b381b3ba8380b1b031) = box27702_14_gram19_run0 :=
  box27702_14_gram19_run0_eq

def box27702_14_gram19 : Tree 12 := .close 30 0xb42042a7a49343b1a2b1b261403121b0b49061b3908343b180b140b1b26121b0b49061b991b361b3a983908363b991b8a1b598b381b3ba8380b1b031
private theorem box27702_14_gram19_checked : box27702_14_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram19_run (by decide +kernel)

def box27702_14_gram15 : Tree 12 := .split 6 0xb08380b1b083809191b3b031 3 11 (-139178605594017) box27702_14_gram16 box27702_14_gram19
private theorem box27702_14_gram15_checked : box27702_14_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram15_run box27702_14_gram15_left_eq box27702_14_gram15_right_eq box27702_14_gram16_checked box27702_14_gram19_checked

def box27702_14_gram11 : Tree 12 := .split 6 0xb08361b38093918363b998b3 1 11 (39606427546493) box27702_14_gram12 box27702_14_gram15
private theorem box27702_14_gram11_checked : box27702_14_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram11_run box27702_14_gram11_left_eq box27702_14_gram11_right_eq box27702_14_gram12_checked box27702_14_gram15_checked

def box27702_14_gram5 : Tree 12 := .split 0 0x0 3 11 (-147996486316489) box27702_14_gram6 box27702_14_gram11
private theorem box27702_14_gram5_checked : box27702_14_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram5_run box27702_14_gram5_left_eq box27702_14_gram5_right_eq box27702_14_gram6_checked box27702_14_gram11_checked

private theorem box27702_14_gram20_run : box27702_14_gram4_right.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram4_right :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram4_right

private def box27702_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram4_right 0 0 3 11 (-147996486316489) false).map Grid.toRows)
private def box27702_14_gram20_left : Option (Grid 12) := box27702_14_gram20_leftRows.map Grid.ofRows
private theorem box27702_14_gram20_left_eq : splitChild? row27702Orientation.signs box27702_14_gram4_right 0 0 3 11 (-147996486316489) false = box27702_14_gram20_left := by decide +kernel

private def box27702_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram4_right 0 0 3 11 (-147996486316489) true).map Grid.toRows)
private def box27702_14_gram20_right : Option (Grid 12) := box27702_14_gram20_rightRows.map Grid.ofRows
private theorem box27702_14_gram20_right_eq : splitChild? row27702Orientation.signs box27702_14_gram4_right 0 0 3 11 (-147996486316489) true = box27702_14_gram20_right := by decide +kernel

private def box27702_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram20_left.bind (run row27702Orientation.signs 14 0x321032b992b621b6b263b2612130321063b961b921b661b3914343b1))).map Grid.toRows)
private def box27702_14_gram21_run0 : Option (Grid 12) := box27702_14_gram21_run0Rows.map Grid.ofRows
private theorem box27702_14_gram21_run0_eq : (box27702_14_gram20_left.bind (run row27702Orientation.signs 14 0x321032b992b621b6b263b2612130321063b961b921b661b3914343b1)) = box27702_14_gram21_run0 := by decide +kernel

private theorem box27702_14_gram21_run : box27702_14_gram20_left.bind (run row27702Orientation.signs 14 0x321032b992b621b6b263b2612130321063b961b921b661b3914343b1) = box27702_14_gram21_run0 :=
  box27702_14_gram21_run0_eq

def box27702_14_gram21 : Tree 12 := .close 14 0x321032b992b621b6b263b2612130321063b961b921b661b3914343b1
private theorem box27702_14_gram21_checked : box27702_14_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram21_run (by decide +kernel)

private def box27702_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram20_right.bind (run row27702Orientation.signs 6 0x9183809186b963b998b391b3))).map Grid.toRows)
private def box27702_14_gram22_run0 : Option (Grid 12) := box27702_14_gram22_run0Rows.map Grid.ofRows
private theorem box27702_14_gram22_run0_eq : (box27702_14_gram20_right.bind (run row27702Orientation.signs 6 0x9183809186b963b998b391b3)) = box27702_14_gram22_run0 := by decide +kernel

private theorem box27702_14_gram22_run : box27702_14_gram20_right.bind (run row27702Orientation.signs 6 0x9183809186b963b998b391b3) = box27702_14_gram22_run0 :=
  box27702_14_gram22_run0_eq

private def box27702_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram22_run0 0 0 1 11 (61262558122061) false).map Grid.toRows)
private def box27702_14_gram22_left : Option (Grid 12) := box27702_14_gram22_leftRows.map Grid.ofRows
private theorem box27702_14_gram22_left_eq : splitChild? row27702Orientation.signs box27702_14_gram22_run0 0 0 1 11 (61262558122061) false = box27702_14_gram22_left := by decide +kernel

private def box27702_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram22_run0 0 0 1 11 (61262558122061) true).map Grid.toRows)
private def box27702_14_gram22_right : Option (Grid 12) := box27702_14_gram22_rightRows.map Grid.ofRows
private theorem box27702_14_gram22_right_eq : splitChild? row27702Orientation.signs box27702_14_gram22_run0 0 0 1 11 (61262558122061) true = box27702_14_gram22_right := by decide +kernel

private def box27702_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram22_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_14_gram23_run0 : Option (Grid 12) := box27702_14_gram23_run0Rows.map Grid.ofRows
private theorem box27702_14_gram23_run0_eq : (box27702_14_gram22_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_14_gram23_run0 := by decide +kernel

private theorem box27702_14_gram23_run : box27702_14_gram22_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_14_gram23_run0 :=
  box27702_14_gram23_run0_eq

private def box27702_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram23_run0 0 0 3 11 (-139178605594017) false).map Grid.toRows)
private def box27702_14_gram23_left : Option (Grid 12) := box27702_14_gram23_leftRows.map Grid.ofRows
private theorem box27702_14_gram23_left_eq : splitChild? row27702Orientation.signs box27702_14_gram23_run0 0 0 3 11 (-139178605594017) false = box27702_14_gram23_left := by decide +kernel

private def box27702_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram23_run0 0 0 3 11 (-139178605594017) true).map Grid.toRows)
private def box27702_14_gram23_right : Option (Grid 12) := box27702_14_gram23_rightRows.map Grid.ofRows
private theorem box27702_14_gram23_right_eq : splitChild? row27702Orientation.signs box27702_14_gram23_run0 0 0 3 11 (-139178605594017) true = box27702_14_gram23_right := by decide +kernel

private def box27702_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram23_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a263b062b2612160321021b6a6b361b3a493ba83a983618360832130321086b963b9a3b821b698b361b380b3ba83b083ba5343b1b031))).map Grid.toRows)
private def box27702_14_gram24_run0 : Option (Grid 12) := box27702_14_gram24_run0Rows.map Grid.ofRows
private theorem box27702_14_gram24_run0_eq : (box27702_14_gram23_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a263b062b2612160321021b6a6b361b3a493ba83a983618360832130321086b963b9a3b821b698b361b380b3ba83b083ba5343b1b031)) = box27702_14_gram24_run0 := by decide +kernel

private theorem box27702_14_gram24_run : box27702_14_gram23_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a263b062b2612160321021b6a6b361b3a493ba83a983618360832130321086b963b9a3b821b698b361b380b3ba83b083ba5343b1b031) = box27702_14_gram24_run0 :=
  box27702_14_gram24_run0_eq

def box27702_14_gram24 : Tree 12 := .close 30 0xb42042a7b263a263b062b2612160321021b6a6b361b3a493ba83a983618360832130321086b963b9a3b821b698b361b380b3ba83b083ba5343b1b031
private theorem box27702_14_gram24_checked : box27702_14_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram24_run (by decide +kernel)

private def box27702_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram23_right.bind (run row27702Orientation.signs 16 0xb062216032106183608361b380b3809186b963b9a9b898b3a6b391b3ba83b083))).map Grid.toRows)
private def box27702_14_gram25_run0 : Option (Grid 12) := box27702_14_gram25_run0Rows.map Grid.ofRows
private theorem box27702_14_gram25_run0_eq : (box27702_14_gram23_right.bind (run row27702Orientation.signs 16 0xb062216032106183608361b380b3809186b963b9a9b898b3a6b391b3ba83b083)) = box27702_14_gram25_run0 := by decide +kernel

private theorem box27702_14_gram25_run : box27702_14_gram23_right.bind (run row27702Orientation.signs 16 0xb062216032106183608361b380b3809186b963b9a9b898b3a6b391b3ba83b083) = box27702_14_gram25_run0 :=
  box27702_14_gram25_run0_eq

private def box27702_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram25_run0 0 0 1 11 (55848525478169) false).map Grid.toRows)
private def box27702_14_gram25_left : Option (Grid 12) := box27702_14_gram25_leftRows.map Grid.ofRows
private theorem box27702_14_gram25_left_eq : splitChild? row27702Orientation.signs box27702_14_gram25_run0 0 0 1 11 (55848525478169) false = box27702_14_gram25_left := by decide +kernel

private def box27702_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram25_run0 0 0 1 11 (55848525478169) true).map Grid.toRows)
private def box27702_14_gram25_right : Option (Grid 12) := box27702_14_gram25_rightRows.map Grid.ofRows
private theorem box27702_14_gram25_right_eq : splitChild? row27702Orientation.signs box27702_14_gram25_run0 0 0 1 11 (55848525478169) true = box27702_14_gram25_right := by decide +kernel

private def box27702_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram25_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a653a45365b143b140b1b2615341325061b9a4b852b665b391b354b191b021b0b4905490b260531052108493908343b150b1b031))).map Grid.toRows)
private def box27702_14_gram26_run0 : Option (Grid 12) := box27702_14_gram26_run0Rows.map Grid.ofRows
private theorem box27702_14_gram26_run0_eq : (box27702_14_gram25_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a653a45365b143b140b1b2615341325061b9a4b852b665b391b354b191b021b0b4905490b260531052108493908343b150b1b031)) = box27702_14_gram26_run0 := by decide +kernel

private theorem box27702_14_gram26_run : box27702_14_gram25_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a653a45365b143b140b1b2615341325061b9a4b852b665b391b354b191b021b0b4905490b260531052108493908343b150b1b031) = box27702_14_gram26_run0 :=
  box27702_14_gram26_run0_eq

def box27702_14_gram26 : Tree 12 := .close 29 0xb42042a7a263a653a45365b143b140b1b2615341325061b9a4b852b665b391b354b191b021b0b4905490b260531052108493908343b150b1b031
private theorem box27702_14_gram26_checked : box27702_14_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram26_run (by decide +kernel)

private def box27702_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram25_right.bind (run row27702Orientation.signs 21 0xb062b04242b0b24042a7a493b263a263a953a653b4903250521052b665b353b143b150b140b1b261b031))).map Grid.toRows)
private def box27702_14_gram27_run0 : Option (Grid 12) := box27702_14_gram27_run0Rows.map Grid.ofRows
private theorem box27702_14_gram27_run0_eq : (box27702_14_gram25_right.bind (run row27702Orientation.signs 21 0xb062b04242b0b24042a7a493b263a263a953a653b4903250521052b665b353b143b150b140b1b261b031)) = box27702_14_gram27_run0 := by decide +kernel

private theorem box27702_14_gram27_run : box27702_14_gram25_right.bind (run row27702Orientation.signs 21 0xb062b04242b0b24042a7a493b263a263a953a653b4903250521052b665b353b143b150b140b1b261b031) = box27702_14_gram27_run0 :=
  box27702_14_gram27_run0_eq

def box27702_14_gram27 : Tree 12 := .close 21 0xb062b04242b0b24042a7a493b263a263a953a653b4903250521052b665b353b143b150b140b1b261b031
private theorem box27702_14_gram27_checked : box27702_14_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram27_run (by decide +kernel)

def box27702_14_gram25 : Tree 12 := .split 16 0xb062216032106183608361b380b3809186b963b9a9b898b3a6b391b3ba83b083 1 11 (55848525478169) box27702_14_gram26 box27702_14_gram27
private theorem box27702_14_gram25_checked : box27702_14_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram25_run box27702_14_gram25_left_eq box27702_14_gram25_right_eq box27702_14_gram26_checked box27702_14_gram27_checked

def box27702_14_gram23 : Tree 12 := .split 1 0xb031 3 11 (-139178605594017) box27702_14_gram24 box27702_14_gram25
private theorem box27702_14_gram23_checked : box27702_14_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram23_run box27702_14_gram23_left_eq box27702_14_gram23_right_eq box27702_14_gram24_checked box27702_14_gram25_checked

private def box27702_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram22_right.bind (run row27702Orientation.signs 32 0x3250521021303250521021303250521021303250521052b665b3a95365b153412130618354b150b1b490321081939083b0625041403121b05490216091b361b380b3608360b254b143b180b150b140b1b041b031))).map Grid.toRows)
private def box27702_14_gram28_run0 : Option (Grid 12) := box27702_14_gram28_run0Rows.map Grid.ofRows
private theorem box27702_14_gram28_run0_eq : (box27702_14_gram22_right.bind (run row27702Orientation.signs 32 0x3250521021303250521021303250521021303250521052b665b3a95365b153412130618354b150b1b490321081939083b0625041403121b05490216091b361b380b3608360b254b143b180b150b140b1b041b031)) = box27702_14_gram28_run0 := by decide +kernel

private def box27702_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram28_run0.bind (run row27702Orientation.signs 10 0x3250521021303250521021303250521021303250))).map Grid.toRows)
private def box27702_14_gram28_run32 : Option (Grid 12) := box27702_14_gram28_run32Rows.map Grid.ofRows
private theorem box27702_14_gram28_run32_eq : (box27702_14_gram28_run0.bind (run row27702Orientation.signs 10 0x3250521021303250521021303250521021303250)) = box27702_14_gram28_run32 := by decide +kernel

private theorem box27702_14_gram28_run : box27702_14_gram22_right.bind (run row27702Orientation.signs 42 0x3250521021303250521021303250521021303250521052b665b3a95365b153412130618354b150b1b490321081939083b0625041403121b05490216091b361b380b3608360b254b143b180b150b140b1b041b031) = box27702_14_gram28_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0x3250521021303250521021303250521021303250521052b665b3a95365b153412130618354b150b1b490321081939083b0625041403121b05490216091b361b380b3608360b254b143b180b150b140b1b041b031 box27702_14_gram28_run0_eq (box27702_14_gram28_run32_eq)

private def box27702_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram28_run32 0 0 3 11 (-139178605594017) false).map Grid.toRows)
private def box27702_14_gram28_left : Option (Grid 12) := box27702_14_gram28_leftRows.map Grid.ofRows
private theorem box27702_14_gram28_left_eq : splitChild? row27702Orientation.signs box27702_14_gram28_run32 0 0 3 11 (-139178605594017) false = box27702_14_gram28_left := by decide +kernel

private def box27702_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram28_run32 0 0 3 11 (-139178605594017) true).map Grid.toRows)
private def box27702_14_gram28_right : Option (Grid 12) := box27702_14_gram28_rightRows.map Grid.ofRows
private theorem box27702_14_gram28_right_eq : splitChild? row27702Orientation.signs box27702_14_gram28_run32 0 0 3 11 (-139178605594017) true = box27702_14_gram28_right := by decide +kernel

private def box27702_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram28_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_14_gram29_run0 : Option (Grid 12) := box27702_14_gram29_run0Rows.map Grid.ofRows
private theorem box27702_14_gram29_run0_eq : (box27702_14_gram28_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_14_gram29_run0 := by decide +kernel

private theorem box27702_14_gram29_run : box27702_14_gram28_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_14_gram29_run0 :=
  box27702_14_gram29_run0_eq

def box27702_14_gram29 : Tree 12 := .close 1 0xb031
private theorem box27702_14_gram29_checked : box27702_14_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram29_run (by decide +kernel)

private def box27702_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram28_right.bind (run row27702Orientation.signs 23 0xb42142b021b0b2402130b42032b942a792b6a493a983b263a263a653b2613250521063b952b698b365b361b32130))).map Grid.toRows)
private def box27702_14_gram30_run0 : Option (Grid 12) := box27702_14_gram30_run0Rows.map Grid.ofRows
private theorem box27702_14_gram30_run0_eq : (box27702_14_gram28_right.bind (run row27702Orientation.signs 23 0xb42142b021b0b2402130b42032b942a792b6a493a983b263a263a653b2613250521063b952b698b365b361b32130)) = box27702_14_gram30_run0 := by decide +kernel

private theorem box27702_14_gram30_run : box27702_14_gram28_right.bind (run row27702Orientation.signs 23 0xb42142b021b0b2402130b42032b942a792b6a493a983b263a263a653b2613250521063b952b698b365b361b32130) = box27702_14_gram30_run0 :=
  box27702_14_gram30_run0_eq

def box27702_14_gram30 : Tree 12 := .close 23 0xb42142b021b0b2402130b42032b942a792b6a493a983b263a263a653b2613250521063b952b698b365b361b32130
private theorem box27702_14_gram30_checked : box27702_14_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram30_run (by decide +kernel)

def box27702_14_gram28 : Tree 12 := .split 42 0x3250521021303250521021303250521021303250521052b665b3a95365b153412130618354b150b1b490321081939083b0625041403121b05490216091b361b380b3608360b254b143b180b150b140b1b041b031 3 11 (-139178605594017) box27702_14_gram29 box27702_14_gram30
private theorem box27702_14_gram28_checked : box27702_14_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram28_run box27702_14_gram28_left_eq box27702_14_gram28_right_eq box27702_14_gram29_checked box27702_14_gram30_checked

def box27702_14_gram22 : Tree 12 := .split 6 0x9183809186b963b998b391b3 1 11 (61262558122061) box27702_14_gram23 box27702_14_gram28
private theorem box27702_14_gram22_checked : box27702_14_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram22_run box27702_14_gram22_left_eq box27702_14_gram22_right_eq box27702_14_gram23_checked box27702_14_gram28_checked

def box27702_14_gram20 : Tree 12 := .split 0 0x0 3 11 (-147996486316489) box27702_14_gram21 box27702_14_gram22
private theorem box27702_14_gram20_checked : box27702_14_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram20_run box27702_14_gram20_left_eq box27702_14_gram20_right_eq box27702_14_gram21_checked box27702_14_gram22_checked

def box27702_14_gram4 : Tree 12 := .split 6 0xa3b8a6b565b3ba8363b9a3b8 1 11 (50434492834277) box27702_14_gram5 box27702_14_gram20
private theorem box27702_14_gram4_checked : box27702_14_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram4_run box27702_14_gram4_left_eq box27702_14_gram4_right_eq box27702_14_gram5_checked box27702_14_gram20_checked

def box27702_14_gram2 : Tree 12 := .split 0 0x0 3 11 (-165632247761433) box27702_14_gram3 box27702_14_gram4
private theorem box27702_14_gram2_checked : box27702_14_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram2_run box27702_14_gram2_left_eq box27702_14_gram2_right_eq box27702_14_gram3_checked box27702_14_gram4_checked

private def box27702_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram1_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_14_gram31_run0 : Option (Grid 12) := box27702_14_gram31_run0Rows.map Grid.ofRows
private theorem box27702_14_gram31_run0_eq : (box27702_14_gram1_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_14_gram31_run0 := by decide +kernel

private theorem box27702_14_gram31_run : box27702_14_gram1_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_14_gram31_run0 :=
  box27702_14_gram31_run0_eq

def box27702_14_gram31 : Tree 12 := .close 1 0xb031
private theorem box27702_14_gram31_checked : box27702_14_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram31_run (by decide +kernel)

def box27702_14_gram1 : Tree 12 := .split 3 0xa3b8b3a8ba53 1 11 (72090623409845) box27702_14_gram2 box27702_14_gram31
theorem box27702_14_gram1_checked : box27702_14_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram1_run box27702_14_gram1_left_eq box27702_14_gram1_right_eq box27702_14_gram2_checked box27702_14_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
