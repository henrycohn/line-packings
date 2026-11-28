module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram0_left.bind (run row27702Orientation.signs 3 0xa3b8b3a8ba53))).map Grid.toRows)
private def box27702_15_gram1_run0 : Option (Grid 12) := box27702_15_gram1_run0Rows.map Grid.ofRows
private theorem box27702_15_gram1_run0_eq : (box27702_15_gram0_left.bind (run row27702Orientation.signs 3 0xa3b8b3a8ba53)) = box27702_15_gram1_run0 := by decide +kernel

private theorem box27702_15_gram1_run : box27702_15_gram0_left.bind (run row27702Orientation.signs 3 0xa3b8b3a8ba53) = box27702_15_gram1_run0 :=
  box27702_15_gram1_run0_eq

private def box27702_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram1_run0 0 0 1 11 (72054895415984) false).map Grid.toRows)
private def box27702_15_gram1_left : Option (Grid 12) := box27702_15_gram1_leftRows.map Grid.ofRows
private theorem box27702_15_gram1_left_eq : splitChild? row27702Orientation.signs box27702_15_gram1_run0 0 0 1 11 (72054895415984) false = box27702_15_gram1_left := by decide +kernel

private def box27702_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram1_run0 0 0 1 11 (72054895415984) true).map Grid.toRows)
private def box27702_15_gram1_right : Option (Grid 12) := box27702_15_gram1_rightRows.map Grid.ofRows
private theorem box27702_15_gram1_right_eq : splitChild? row27702Orientation.signs box27702_15_gram1_run0 0 0 1 11 (72054895415984) true = box27702_15_gram1_right := by decide +kernel

private theorem box27702_15_gram2_run : box27702_15_gram1_left.bind (run row27702Orientation.signs 0 0x0) = box27702_15_gram1_left :=
  run_from_zero row27702Orientation.signs 0 box27702_15_gram1_left

private def box27702_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram1_left 0 0 3 11 (-164408188550169) false).map Grid.toRows)
private def box27702_15_gram2_left : Option (Grid 12) := box27702_15_gram2_leftRows.map Grid.ofRows
private theorem box27702_15_gram2_left_eq : splitChild? row27702Orientation.signs box27702_15_gram1_left 0 0 3 11 (-164408188550169) false = box27702_15_gram2_left := by decide +kernel

private def box27702_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram1_left 0 0 3 11 (-164408188550169) true).map Grid.toRows)
private def box27702_15_gram2_right : Option (Grid 12) := box27702_15_gram2_rightRows.map Grid.ofRows
private theorem box27702_15_gram2_right_eq : splitChild? row27702Orientation.signs box27702_15_gram1_left 0 0 3 11 (-164408188550169) true = box27702_15_gram2_right := by decide +kernel

private def box27702_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram2_left.bind (run row27702Orientation.signs 2 0xba83ba53))).map Grid.toRows)
private def box27702_15_gram3_run0 : Option (Grid 12) := box27702_15_gram3_run0Rows.map Grid.ofRows
private theorem box27702_15_gram3_run0_eq : (box27702_15_gram2_left.bind (run row27702Orientation.signs 2 0xba83ba53)) = box27702_15_gram3_run0 := by decide +kernel

private theorem box27702_15_gram3_run : box27702_15_gram2_left.bind (run row27702Orientation.signs 2 0xba83ba53) = box27702_15_gram3_run0 :=
  box27702_15_gram3_run0_eq

def box27702_15_gram3 : Tree 12 := .close 2 0xba83ba53
private theorem box27702_15_gram3_checked : box27702_15_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram3_run (by decide +kernel)

private def box27702_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram2_right.bind (run row27702Orientation.signs 7 0xa3b8a6b5ba83a3b8ba83a3b865b3))).map Grid.toRows)
private def box27702_15_gram4_run0 : Option (Grid 12) := box27702_15_gram4_run0Rows.map Grid.ofRows
private theorem box27702_15_gram4_run0_eq : (box27702_15_gram2_right.bind (run row27702Orientation.signs 7 0xa3b8a6b5ba83a3b8ba83a3b865b3)) = box27702_15_gram4_run0 := by decide +kernel

private theorem box27702_15_gram4_run : box27702_15_gram2_right.bind (run row27702Orientation.signs 7 0xa3b8a6b5ba83a3b8ba83a3b865b3) = box27702_15_gram4_run0 :=
  box27702_15_gram4_run0_eq

private def box27702_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram4_run0 0 0 1 11 (50965633684793) false).map Grid.toRows)
private def box27702_15_gram4_left : Option (Grid 12) := box27702_15_gram4_leftRows.map Grid.ofRows
private theorem box27702_15_gram4_left_eq : splitChild? row27702Orientation.signs box27702_15_gram4_run0 0 0 1 11 (50965633684793) false = box27702_15_gram4_left := by decide +kernel

private def box27702_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram4_run0 0 0 1 11 (50965633684793) true).map Grid.toRows)
private def box27702_15_gram4_right : Option (Grid 12) := box27702_15_gram4_rightRows.map Grid.ofRows
private theorem box27702_15_gram4_right_eq : splitChild? row27702Orientation.signs box27702_15_gram4_run0 0 0 1 11 (50965633684793) true = box27702_15_gram4_right := by decide +kernel

private theorem box27702_15_gram5_run : box27702_15_gram4_left.bind (run row27702Orientation.signs 0 0x0) = box27702_15_gram4_left :=
  run_from_zero row27702Orientation.signs 0 box27702_15_gram4_left

private def box27702_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram4_left 0 0 3 11 (-147671572027705) false).map Grid.toRows)
private def box27702_15_gram5_left : Option (Grid 12) := box27702_15_gram5_leftRows.map Grid.ofRows
private theorem box27702_15_gram5_left_eq : splitChild? row27702Orientation.signs box27702_15_gram4_left 0 0 3 11 (-147671572027705) false = box27702_15_gram5_left := by decide +kernel

private def box27702_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram4_left 0 0 3 11 (-147671572027705) true).map Grid.toRows)
private def box27702_15_gram5_right : Option (Grid 12) := box27702_15_gram5_rightRows.map Grid.ofRows
private theorem box27702_15_gram5_right_eq : splitChild? row27702Orientation.signs box27702_15_gram4_left 0 0 3 11 (-147671572027705) true = box27702_15_gram5_right := by decide +kernel

private def box27702_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram5_left.bind (run row27702Orientation.signs 13 0xb0838091a6b386b3ba83a983618363b9a3b898b391b3ba83ba53))).map Grid.toRows)
private def box27702_15_gram6_run0 : Option (Grid 12) := box27702_15_gram6_run0Rows.map Grid.ofRows
private theorem box27702_15_gram6_run0_eq : (box27702_15_gram5_left.bind (run row27702Orientation.signs 13 0xb0838091a6b386b3ba83a983618363b9a3b898b391b3ba83ba53)) = box27702_15_gram6_run0 := by decide +kernel

private theorem box27702_15_gram6_run : box27702_15_gram5_left.bind (run row27702Orientation.signs 13 0xb0838091a6b386b3ba83a983618363b9a3b898b391b3ba83ba53) = box27702_15_gram6_run0 :=
  box27702_15_gram6_run0_eq

private def box27702_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram6_run0 0 0 1 11 (40421002819197) false).map Grid.toRows)
private def box27702_15_gram6_left : Option (Grid 12) := box27702_15_gram6_leftRows.map Grid.ofRows
private theorem box27702_15_gram6_left_eq : splitChild? row27702Orientation.signs box27702_15_gram6_run0 0 0 1 11 (40421002819197) false = box27702_15_gram6_left := by decide +kernel

private def box27702_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram6_run0 0 0 1 11 (40421002819197) true).map Grid.toRows)
private def box27702_15_gram6_right : Option (Grid 12) := box27702_15_gram6_rightRows.map Grid.ofRows
private theorem box27702_15_gram6_right_eq : splitChild? row27702Orientation.signs box27702_15_gram6_run0 0 0 1 11 (40421002819197) true = box27702_15_gram6_right := by decide +kernel

private def box27702_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram6_left.bind (run row27702Orientation.signs 5 0xb062608343b180b1b031))).map Grid.toRows)
private def box27702_15_gram7_run0 : Option (Grid 12) := box27702_15_gram7_run0Rows.map Grid.ofRows
private theorem box27702_15_gram7_run0_eq : (box27702_15_gram6_left.bind (run row27702Orientation.signs 5 0xb062608343b180b1b031)) = box27702_15_gram7_run0 := by decide +kernel

private theorem box27702_15_gram7_run : box27702_15_gram6_left.bind (run row27702Orientation.signs 5 0xb062608343b180b1b031) = box27702_15_gram7_run0 :=
  box27702_15_gram7_run0_eq

private def box27702_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram7_run0 0 0 3 11 (-156039880288937) false).map Grid.toRows)
private def box27702_15_gram7_left : Option (Grid 12) := box27702_15_gram7_leftRows.map Grid.ofRows
private theorem box27702_15_gram7_left_eq : splitChild? row27702Orientation.signs box27702_15_gram7_run0 0 0 3 11 (-156039880288937) false = box27702_15_gram7_left := by decide +kernel

private def box27702_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram7_run0 0 0 3 11 (-156039880288937) true).map Grid.toRows)
private def box27702_15_gram7_right : Option (Grid 12) := box27702_15_gram7_rightRows.map Grid.ofRows
private theorem box27702_15_gram7_right_eq : splitChild? row27702Orientation.signs box27702_15_gram7_run0 0 0 3 11 (-156039880288937) true = box27702_15_gram7_right := by decide +kernel

private def box27702_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram7_left.bind (run row27702Orientation.signs 13 0x312032b992b621b6b263b2603210b3a821b661b3ba5360b2b031))).map Grid.toRows)
private def box27702_15_gram8_run0 : Option (Grid 12) := box27702_15_gram8_run0Rows.map Grid.ofRows
private theorem box27702_15_gram8_run0_eq : (box27702_15_gram7_left.bind (run row27702Orientation.signs 13 0x312032b992b621b6b263b2603210b3a821b661b3ba5360b2b031)) = box27702_15_gram8_run0 := by decide +kernel

private theorem box27702_15_gram8_run : box27702_15_gram7_left.bind (run row27702Orientation.signs 13 0x312032b992b621b6b263b2603210b3a821b661b3ba5360b2b031) = box27702_15_gram8_run0 :=
  box27702_15_gram8_run0_eq

def box27702_15_gram8 : Tree 12 := .close 13 0x312032b992b621b6b263b2603210b3a821b661b3ba5360b2b031
private theorem box27702_15_gram8_checked : box27702_15_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram8_run (by decide +kernel)

private def box27702_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram7_right.bind (run row27702Orientation.signs 32 0xb062b24042a7a2746083a263b06240b142b0b490321042a780b390836083a263b06221b0321080b36083b062b2612160a6b386b361b3a493ba83a9836183608360b286b963b9a3b898b3))).map Grid.toRows)
private def box27702_15_gram9_run0 : Option (Grid 12) := box27702_15_gram9_run0Rows.map Grid.ofRows
private theorem box27702_15_gram9_run0_eq : (box27702_15_gram7_right.bind (run row27702Orientation.signs 32 0xb062b24042a7a2746083a263b06240b142b0b490321042a780b390836083a263b06221b0321080b36083b062b2612160a6b386b361b3a493ba83a9836183608360b286b963b9a3b898b3)) = box27702_15_gram9_run0 := by decide +kernel

private def box27702_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram9_run0.bind (run row27702Orientation.signs 5 0xb062b24042a7a2746083))).map Grid.toRows)
private def box27702_15_gram9_run32 : Option (Grid 12) := box27702_15_gram9_run32Rows.map Grid.ofRows
private theorem box27702_15_gram9_run32_eq : (box27702_15_gram9_run0.bind (run row27702Orientation.signs 5 0xb062b24042a7a2746083)) = box27702_15_gram9_run32 := by decide +kernel

private theorem box27702_15_gram9_run : box27702_15_gram7_right.bind (run row27702Orientation.signs 37 0xb062b24042a7a2746083a263b06240b142b0b490321042a780b390836083a263b06221b0321080b36083b062b2612160a6b386b361b3a493ba83a9836183608360b286b963b9a3b898b3) = box27702_15_gram9_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb062b24042a7a2746083a263b06240b142b0b490321042a780b390836083a263b06221b0321080b36083b062b2612160a6b386b361b3a493ba83a9836183608360b286b963b9a3b898b3 box27702_15_gram9_run0_eq (box27702_15_gram9_run32_eq)

def box27702_15_gram9 : Tree 12 := .close 37 0xb062b24042a7a2746083a263b06240b142b0b490321042a780b390836083a263b06221b0321080b36083b062b2612160a6b386b361b3a493ba83a9836183608360b286b963b9a3b898b3
private theorem box27702_15_gram9_checked : box27702_15_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram9_run (by decide +kernel)

def box27702_15_gram7 : Tree 12 := .split 5 0xb062608343b180b1b031 3 11 (-156039880288937) box27702_15_gram8 box27702_15_gram9
private theorem box27702_15_gram7_checked : box27702_15_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram7_run box27702_15_gram7_left_eq box27702_15_gram7_right_eq box27702_15_gram8_checked box27702_15_gram9_checked

private def box27702_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram6_right.bind (run row27702Orientation.signs 20 0xb062b24042a7a263b4903210b0624031216021b6a6b565b361b3a493608360b253b143b180b1b031))).map Grid.toRows)
private def box27702_15_gram10_run0 : Option (Grid 12) := box27702_15_gram10_run0Rows.map Grid.ofRows
private theorem box27702_15_gram10_run0_eq : (box27702_15_gram6_right.bind (run row27702Orientation.signs 20 0xb062b24042a7a263b4903210b0624031216021b6a6b565b361b3a493608360b253b143b180b1b031)) = box27702_15_gram10_run0 := by decide +kernel

private theorem box27702_15_gram10_run : box27702_15_gram6_right.bind (run row27702Orientation.signs 20 0xb062b24042a7a263b4903210b0624031216021b6a6b565b361b3a493608360b253b143b180b1b031) = box27702_15_gram10_run0 :=
  box27702_15_gram10_run0_eq

def box27702_15_gram10 : Tree 12 := .close 20 0xb062b24042a7a263b4903210b0624031216021b6a6b565b361b3a493608360b253b143b180b1b031
private theorem box27702_15_gram10_checked : box27702_15_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram10_run (by decide +kernel)

def box27702_15_gram6 : Tree 12 := .split 13 0xb0838091a6b386b3ba83a983618363b9a3b898b391b3ba83ba53 1 11 (40421002819197) box27702_15_gram7 box27702_15_gram10
private theorem box27702_15_gram6_checked : box27702_15_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram6_run box27702_15_gram6_left_eq box27702_15_gram6_right_eq box27702_15_gram7_checked box27702_15_gram10_checked

private def box27702_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram5_right.bind (run row27702Orientation.signs 8 0xb083a6b361b38093a98363b998b3ba83))).map Grid.toRows)
private def box27702_15_gram11_run0 : Option (Grid 12) := box27702_15_gram11_run0Rows.map Grid.ofRows
private theorem box27702_15_gram11_run0_eq : (box27702_15_gram5_right.bind (run row27702Orientation.signs 8 0xb083a6b361b38093a98363b998b3ba83)) = box27702_15_gram11_run0 := by decide +kernel

private theorem box27702_15_gram11_run : box27702_15_gram5_right.bind (run row27702Orientation.signs 8 0xb083a6b361b38093a98363b998b3ba83) = box27702_15_gram11_run0 :=
  box27702_15_gram11_run0_eq

private def box27702_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram11_run0 0 0 1 11 (40421002819197) false).map Grid.toRows)
private def box27702_15_gram11_left : Option (Grid 12) := box27702_15_gram11_leftRows.map Grid.ofRows
private theorem box27702_15_gram11_left_eq : splitChild? row27702Orientation.signs box27702_15_gram11_run0 0 0 1 11 (40421002819197) false = box27702_15_gram11_left := by decide +kernel

private def box27702_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram11_run0 0 0 1 11 (40421002819197) true).map Grid.toRows)
private def box27702_15_gram11_right : Option (Grid 12) := box27702_15_gram11_rightRows.map Grid.ofRows
private theorem box27702_15_gram11_right_eq : splitChild? row27702Orientation.signs box27702_15_gram11_run0 0 0 1 11 (40421002819197) true = box27702_15_gram11_right := by decide +kernel

private def box27702_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram11_left.bind (run row27702Orientation.signs 23 0x32b942a792b6a263b26121b03210b26121b0b26121b0b26121b0a1936193b26161b991b391b021b0a49343b1b031))).map Grid.toRows)
private def box27702_15_gram12_run0 : Option (Grid 12) := box27702_15_gram12_run0Rows.map Grid.ofRows
private theorem box27702_15_gram12_run0_eq : (box27702_15_gram11_left.bind (run row27702Orientation.signs 23 0x32b942a792b6a263b26121b03210b26121b0b26121b0b26121b0a1936193b26161b991b391b021b0a49343b1b031)) = box27702_15_gram12_run0 := by decide +kernel

private theorem box27702_15_gram12_run : box27702_15_gram11_left.bind (run row27702Orientation.signs 23 0x32b942a792b6a263b26121b03210b26121b0b26121b0b26121b0a1936193b26161b991b391b021b0a49343b1b031) = box27702_15_gram12_run0 :=
  box27702_15_gram12_run0_eq

private def box27702_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram12_run0 0 0 3 11 (-139303263766473) false).map Grid.toRows)
private def box27702_15_gram12_left : Option (Grid 12) := box27702_15_gram12_leftRows.map Grid.ofRows
private theorem box27702_15_gram12_left_eq : splitChild? row27702Orientation.signs box27702_15_gram12_run0 0 0 3 11 (-139303263766473) false = box27702_15_gram12_left := by decide +kernel

private def box27702_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram12_run0 0 0 3 11 (-139303263766473) true).map Grid.toRows)
private def box27702_15_gram12_right : Option (Grid 12) := box27702_15_gram12_rightRows.map Grid.ofRows
private theorem box27702_15_gram12_right_eq : splitChild? row27702Orientation.signs box27702_15_gram12_run0 0 0 3 11 (-139303263766473) true = box27702_15_gram12_right := by decide +kernel

private def box27702_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram12_left.bind (run row27702Orientation.signs 24 0x42a7a274a493a983a263a65342b1b26121b0321063b932b9a3b898b3a6b365b361b3ba83ba53a95353b143b1b03121b0))).map Grid.toRows)
private def box27702_15_gram13_run0 : Option (Grid 12) := box27702_15_gram13_run0Rows.map Grid.ofRows
private theorem box27702_15_gram13_run0_eq : (box27702_15_gram12_left.bind (run row27702Orientation.signs 24 0x42a7a274a493a983a263a65342b1b26121b0321063b932b9a3b898b3a6b365b361b3ba83ba53a95353b143b1b03121b0)) = box27702_15_gram13_run0 := by decide +kernel

private theorem box27702_15_gram13_run : box27702_15_gram12_left.bind (run row27702Orientation.signs 24 0x42a7a274a493a983a263a65342b1b26121b0321063b932b9a3b898b3a6b365b361b3ba83ba53a95353b143b1b03121b0) = box27702_15_gram13_run0 :=
  box27702_15_gram13_run0_eq

def box27702_15_gram13 : Tree 12 := .close 24 0x42a7a274a493a983a263a65342b1b26121b0321063b932b9a3b898b3a6b365b361b3ba83ba53a95353b143b1b03121b0
private theorem box27702_15_gram13_checked : box27702_15_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram13_run (by decide +kernel)

private def box27702_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram12_right.bind (run row27702Orientation.signs 28 0x42a7a493a983a263a472a632a2b142b132b1b26121b0321063b942a7a27498b3a6b3a1b361b3a493ba83b263a26343b142b1b03121b03210))).map Grid.toRows)
private def box27702_15_gram14_run0 : Option (Grid 12) := box27702_15_gram14_run0Rows.map Grid.ofRows
private theorem box27702_15_gram14_run0_eq : (box27702_15_gram12_right.bind (run row27702Orientation.signs 28 0x42a7a493a983a263a472a632a2b142b132b1b26121b0321063b942a7a27498b3a6b3a1b361b3a493ba83b263a26343b142b1b03121b03210)) = box27702_15_gram14_run0 := by decide +kernel

private theorem box27702_15_gram14_run : box27702_15_gram12_right.bind (run row27702Orientation.signs 28 0x42a7a493a983a263a472a632a2b142b132b1b26121b0321063b942a7a27498b3a6b3a1b361b3a493ba83b263a26343b142b1b03121b03210) = box27702_15_gram14_run0 :=
  box27702_15_gram14_run0_eq

def box27702_15_gram14 : Tree 12 := .close 28 0x42a7a493a983a263a472a632a2b142b132b1b26121b0321063b942a7a27498b3a6b3a1b361b3a493ba83b263a26343b142b1b03121b03210
private theorem box27702_15_gram14_checked : box27702_15_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram14_run (by decide +kernel)

def box27702_15_gram12 : Tree 12 := .split 23 0x32b942a792b6a263b26121b03210b26121b0b26121b0b26121b0a1936193b26161b991b391b021b0a49343b1b031 3 11 (-139303263766473) box27702_15_gram13 box27702_15_gram14
private theorem box27702_15_gram12_checked : box27702_15_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram12_run box27702_15_gram12_left_eq box27702_15_gram12_right_eq box27702_15_gram13_checked box27702_15_gram14_checked

private def box27702_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram11_right.bind (run row27702Orientation.signs 3 0xb083809191b3))).map Grid.toRows)
private def box27702_15_gram15_run0 : Option (Grid 12) := box27702_15_gram15_run0Rows.map Grid.ofRows
private theorem box27702_15_gram15_run0_eq : (box27702_15_gram11_right.bind (run row27702Orientation.signs 3 0xb083809191b3)) = box27702_15_gram15_run0 := by decide +kernel

private theorem box27702_15_gram15_run : box27702_15_gram11_right.bind (run row27702Orientation.signs 3 0xb083809191b3) = box27702_15_gram15_run0 :=
  box27702_15_gram15_run0_eq

private def box27702_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram15_run0 0 0 3 11 (-139303263766473) false).map Grid.toRows)
private def box27702_15_gram15_left : Option (Grid 12) := box27702_15_gram15_leftRows.map Grid.ofRows
private theorem box27702_15_gram15_left_eq : splitChild? row27702Orientation.signs box27702_15_gram15_run0 0 0 3 11 (-139303263766473) false = box27702_15_gram15_left := by decide +kernel

private def box27702_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram15_run0 0 0 3 11 (-139303263766473) true).map Grid.toRows)
private def box27702_15_gram15_right : Option (Grid 12) := box27702_15_gram15_rightRows.map Grid.ofRows
private theorem box27702_15_gram15_right_eq : splitChild? row27702Orientation.signs box27702_15_gram15_run0 0 0 3 11 (-139303263766473) true = box27702_15_gram15_right := by decide +kernel

private def box27702_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram15_left.bind (run row27702Orientation.signs 32 0x52b0b06250b1b26121b090836083b062b261216080b36183608360b2b062b261216052b6a6b386b365b361b38193ba83a9836183608386b963b9a3b898b391b380b3ba83b083ba5353b180b1b031))).map Grid.toRows)
private def box27702_15_gram16_run0 : Option (Grid 12) := box27702_15_gram16_run0Rows.map Grid.ofRows
private theorem box27702_15_gram16_run0_eq : (box27702_15_gram15_left.bind (run row27702Orientation.signs 32 0x52b0b06250b1b26121b090836083b062b261216080b36183608360b2b062b261216052b6a6b386b365b361b38193ba83a9836183608386b963b9a3b898b391b380b3ba83b083ba5353b180b1b031)) = box27702_15_gram16_run0 := by decide +kernel

private def box27702_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram16_run0.bind (run row27702Orientation.signs 7 0x52b0b06250b1b26121b090836083))).map Grid.toRows)
private def box27702_15_gram16_run32 : Option (Grid 12) := box27702_15_gram16_run32Rows.map Grid.ofRows
private theorem box27702_15_gram16_run32_eq : (box27702_15_gram16_run0.bind (run row27702Orientation.signs 7 0x52b0b06250b1b26121b090836083)) = box27702_15_gram16_run32 := by decide +kernel

private theorem box27702_15_gram16_run : box27702_15_gram15_left.bind (run row27702Orientation.signs 39 0x52b0b06250b1b26121b090836083b062b261216080b36183608360b2b062b261216052b6a6b386b365b361b38193ba83a9836183608386b963b9a3b898b391b380b3ba83b083ba5353b180b1b031) = box27702_15_gram16_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x52b0b06250b1b26121b090836083b062b261216080b36183608360b2b062b261216052b6a6b386b365b361b38193ba83a9836183608386b963b9a3b898b391b380b3ba83b083ba5353b180b1b031 box27702_15_gram16_run0_eq (box27702_15_gram16_run32_eq)

private def box27702_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram16_run32 0 0 1 11 (45693318251995) false).map Grid.toRows)
private def box27702_15_gram16_left : Option (Grid 12) := box27702_15_gram16_leftRows.map Grid.ofRows
private theorem box27702_15_gram16_left_eq : splitChild? row27702Orientation.signs box27702_15_gram16_run32 0 0 1 11 (45693318251995) false = box27702_15_gram16_left := by decide +kernel

private def box27702_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram16_run32 0 0 1 11 (45693318251995) true).map Grid.toRows)
private def box27702_15_gram16_right : Option (Grid 12) := box27702_15_gram16_rightRows.map Grid.ofRows
private theorem box27702_15_gram16_right_eq : splitChild? row27702Orientation.signs box27702_15_gram16_run32 0 0 1 11 (45693318251995) true = box27702_15_gram16_right := by decide +kernel

private def box27702_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram16_left.bind (run row27702Orientation.signs 23 0xb062b04242b140b1b26121b0b490b24061b942a791b3a493a263a95353b143b140b1b261b03142b091b0b4903250))).map Grid.toRows)
private def box27702_15_gram17_run0 : Option (Grid 12) := box27702_15_gram17_run0Rows.map Grid.ofRows
private theorem box27702_15_gram17_run0_eq : (box27702_15_gram16_left.bind (run row27702Orientation.signs 23 0xb062b04242b140b1b26121b0b490b24061b942a791b3a493a263a95353b143b140b1b261b03142b091b0b4903250)) = box27702_15_gram17_run0 := by decide +kernel

private theorem box27702_15_gram17_run : box27702_15_gram16_left.bind (run row27702Orientation.signs 23 0xb062b04242b140b1b26121b0b490b24061b942a791b3a493a263a95353b143b140b1b261b03142b091b0b4903250) = box27702_15_gram17_run0 :=
  box27702_15_gram17_run0_eq

def box27702_15_gram17 : Tree 12 := .close 23 0xb062b04242b140b1b26121b0b490b24061b942a791b3a493a263a95353b143b140b1b261b03142b091b0b4903250
private theorem box27702_15_gram17_checked : box27702_15_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram17_run (by decide +kernel)

private def box27702_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram16_right.bind (run row27702Orientation.signs 8 0xb42042a7b263a2633250a49343b150b1))).map Grid.toRows)
private def box27702_15_gram18_run0 : Option (Grid 12) := box27702_15_gram18_run0Rows.map Grid.ofRows
private theorem box27702_15_gram18_run0_eq : (box27702_15_gram16_right.bind (run row27702Orientation.signs 8 0xb42042a7b263a2633250a49343b150b1)) = box27702_15_gram18_run0 := by decide +kernel

private theorem box27702_15_gram18_run : box27702_15_gram16_right.bind (run row27702Orientation.signs 8 0xb42042a7b263a2633250a49343b150b1) = box27702_15_gram18_run0 :=
  box27702_15_gram18_run0_eq

def box27702_15_gram18 : Tree 12 := .close 8 0xb42042a7b263a2633250a49343b150b1
private theorem box27702_15_gram18_checked : box27702_15_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram18_run (by decide +kernel)

def box27702_15_gram16 : Tree 12 := .split 39 0x52b0b06250b1b26121b090836083b062b261216080b36183608360b2b062b261216052b6a6b386b365b361b38193ba83a9836183608386b963b9a3b898b391b380b3ba83b083ba5353b180b1b031 1 11 (45693318251995) box27702_15_gram17 box27702_15_gram18
private theorem box27702_15_gram16_checked : box27702_15_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram16_run box27702_15_gram16_left_eq box27702_15_gram16_right_eq box27702_15_gram17_checked box27702_15_gram18_checked

private def box27702_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram15_right.bind (run row27702Orientation.signs 31 0xb42042a7a49343b1a2b1b261403121b0b49061b343b140b1b26121b0b490b26061b991b361b39083608380b186b963b9a9b8a1b891b8a1b598b381b3b031))).map Grid.toRows)
private def box27702_15_gram19_run0 : Option (Grid 12) := box27702_15_gram19_run0Rows.map Grid.ofRows
private theorem box27702_15_gram19_run0_eq : (box27702_15_gram15_right.bind (run row27702Orientation.signs 31 0xb42042a7a49343b1a2b1b261403121b0b49061b343b140b1b26121b0b490b26061b991b361b39083608380b186b963b9a9b8a1b891b8a1b598b381b3b031)) = box27702_15_gram19_run0 := by decide +kernel

private theorem box27702_15_gram19_run : box27702_15_gram15_right.bind (run row27702Orientation.signs 31 0xb42042a7a49343b1a2b1b261403121b0b49061b343b140b1b26121b0b490b26061b991b361b39083608380b186b963b9a9b8a1b891b8a1b598b381b3b031) = box27702_15_gram19_run0 :=
  box27702_15_gram19_run0_eq

def box27702_15_gram19 : Tree 12 := .close 31 0xb42042a7a49343b1a2b1b261403121b0b49061b343b140b1b26121b0b490b26061b991b361b39083608380b186b963b9a9b8a1b891b8a1b598b381b3b031
private theorem box27702_15_gram19_checked : box27702_15_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram19_run (by decide +kernel)

def box27702_15_gram15 : Tree 12 := .split 3 0xb083809191b3 3 11 (-139303263766473) box27702_15_gram16 box27702_15_gram19
private theorem box27702_15_gram15_checked : box27702_15_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram15_run box27702_15_gram15_left_eq box27702_15_gram15_right_eq box27702_15_gram16_checked box27702_15_gram19_checked

def box27702_15_gram11 : Tree 12 := .split 8 0xb083a6b361b38093a98363b998b3ba83 1 11 (40421002819197) box27702_15_gram12 box27702_15_gram15
private theorem box27702_15_gram11_checked : box27702_15_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram11_run box27702_15_gram11_left_eq box27702_15_gram11_right_eq box27702_15_gram12_checked box27702_15_gram15_checked

def box27702_15_gram5 : Tree 12 := .split 0 0x0 3 11 (-147671572027705) box27702_15_gram6 box27702_15_gram11
private theorem box27702_15_gram5_checked : box27702_15_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram5_run box27702_15_gram5_left_eq box27702_15_gram5_right_eq box27702_15_gram6_checked box27702_15_gram11_checked

private def box27702_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram4_right.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_15_gram20_run0 : Option (Grid 12) := box27702_15_gram20_run0Rows.map Grid.ofRows
private theorem box27702_15_gram20_run0_eq : (box27702_15_gram4_right.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_15_gram20_run0 := by decide +kernel

private theorem box27702_15_gram20_run : box27702_15_gram4_right.bind (run row27702Orientation.signs 1 0x43b1) = box27702_15_gram20_run0 :=
  box27702_15_gram20_run0_eq

private def box27702_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram20_run0 0 0 3 11 (-147671572027705) false).map Grid.toRows)
private def box27702_15_gram20_left : Option (Grid 12) := box27702_15_gram20_leftRows.map Grid.ofRows
private theorem box27702_15_gram20_left_eq : splitChild? row27702Orientation.signs box27702_15_gram20_run0 0 0 3 11 (-147671572027705) false = box27702_15_gram20_left := by decide +kernel

private def box27702_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram20_run0 0 0 3 11 (-147671572027705) true).map Grid.toRows)
private def box27702_15_gram20_right : Option (Grid 12) := box27702_15_gram20_rightRows.map Grid.ofRows
private theorem box27702_15_gram20_right_eq : splitChild? row27702Orientation.signs box27702_15_gram20_run0 0 0 3 11 (-147671572027705) true = box27702_15_gram20_right := by decide +kernel

private def box27702_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram20_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_15_gram21_run0 : Option (Grid 12) := box27702_15_gram21_run0Rows.map Grid.ofRows
private theorem box27702_15_gram21_run0_eq : (box27702_15_gram20_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_15_gram21_run0 := by decide +kernel

private theorem box27702_15_gram21_run : box27702_15_gram20_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_15_gram21_run0 :=
  box27702_15_gram21_run0_eq

def box27702_15_gram21 : Tree 12 := .close 1 0xb031
private theorem box27702_15_gram21_checked : box27702_15_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram21_run (by decide +kernel)

private def box27702_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram20_right.bind (run row27702Orientation.signs 7 0x84936183809186b963b998b391b3))).map Grid.toRows)
private def box27702_15_gram22_run0 : Option (Grid 12) := box27702_15_gram22_run0Rows.map Grid.ofRows
private theorem box27702_15_gram22_run0_eq : (box27702_15_gram20_right.bind (run row27702Orientation.signs 7 0x84936183809186b963b998b391b3)) = box27702_15_gram22_run0 := by decide +kernel

private theorem box27702_15_gram22_run : box27702_15_gram20_right.bind (run row27702Orientation.signs 7 0x84936183809186b963b998b391b3) = box27702_15_gram22_run0 :=
  box27702_15_gram22_run0_eq

private def box27702_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram22_run0 0 0 1 11 (61510264550388) false).map Grid.toRows)
private def box27702_15_gram22_left : Option (Grid 12) := box27702_15_gram22_leftRows.map Grid.ofRows
private theorem box27702_15_gram22_left_eq : splitChild? row27702Orientation.signs box27702_15_gram22_run0 0 0 1 11 (61510264550388) false = box27702_15_gram22_left := by decide +kernel

private def box27702_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram22_run0 0 0 1 11 (61510264550388) true).map Grid.toRows)
private def box27702_15_gram22_right : Option (Grid 12) := box27702_15_gram22_rightRows.map Grid.ofRows
private theorem box27702_15_gram22_right_eq : splitChild? row27702Orientation.signs box27702_15_gram22_run0 0 0 1 11 (61510264550388) true = box27702_15_gram22_right := by decide +kernel

private def box27702_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram22_left.bind (run row27702Orientation.signs 6 0xb062608380b1b0626083b031))).map Grid.toRows)
private def box27702_15_gram23_run0 : Option (Grid 12) := box27702_15_gram23_run0Rows.map Grid.ofRows
private theorem box27702_15_gram23_run0_eq : (box27702_15_gram22_left.bind (run row27702Orientation.signs 6 0xb062608380b1b0626083b031)) = box27702_15_gram23_run0 := by decide +kernel

private theorem box27702_15_gram23_run : box27702_15_gram22_left.bind (run row27702Orientation.signs 6 0xb062608380b1b0626083b031) = box27702_15_gram23_run0 :=
  box27702_15_gram23_run0_eq

private def box27702_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram23_run0 0 0 3 11 (-139303263766473) false).map Grid.toRows)
private def box27702_15_gram23_left : Option (Grid 12) := box27702_15_gram23_leftRows.map Grid.ofRows
private theorem box27702_15_gram23_left_eq : splitChild? row27702Orientation.signs box27702_15_gram23_run0 0 0 3 11 (-139303263766473) false = box27702_15_gram23_left := by decide +kernel

private def box27702_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram23_run0 0 0 3 11 (-139303263766473) true).map Grid.toRows)
private def box27702_15_gram23_right : Option (Grid 12) := box27702_15_gram23_rightRows.map Grid.ofRows
private theorem box27702_15_gram23_right_eq : splitChild? row27702Orientation.signs box27702_15_gram23_run0 0 0 3 11 (-139303263766473) true = box27702_15_gram23_right := by decide +kernel

private def box27702_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram23_left.bind (run row27702Orientation.signs 30 0xb062b24042a7a493a9836083a263a653b0624031b490321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba53a95353b143b180b140b1b031))).map Grid.toRows)
private def box27702_15_gram24_run0 : Option (Grid 12) := box27702_15_gram24_run0Rows.map Grid.ofRows
private theorem box27702_15_gram24_run0_eq : (box27702_15_gram23_left.bind (run row27702Orientation.signs 30 0xb062b24042a7a493a9836083a263a653b0624031b490321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba53a95353b143b180b140b1b031)) = box27702_15_gram24_run0 := by decide +kernel

private theorem box27702_15_gram24_run : box27702_15_gram23_left.bind (run row27702Orientation.signs 30 0xb062b24042a7a493a9836083a263a653b0624031b490321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba53a95353b143b180b140b1b031) = box27702_15_gram24_run0 :=
  box27702_15_gram24_run0_eq

def box27702_15_gram24 : Tree 12 := .close 30 0xb062b24042a7a493a9836083a263a653b0624031b490321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba53a95353b143b180b140b1b031
private theorem box27702_15_gram24_checked : box27702_15_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram24_run (by decide +kernel)

private def box27702_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram23_right.bind (run row27702Orientation.signs 23 0x52b0b490549021606183b06250b1b2612160a6b361b38193a9836183b0839083608386b963b998b380b3ba8380b1))).map Grid.toRows)
private def box27702_15_gram25_run0 : Option (Grid 12) := box27702_15_gram25_run0Rows.map Grid.ofRows
private theorem box27702_15_gram25_run0_eq : (box27702_15_gram23_right.bind (run row27702Orientation.signs 23 0x52b0b490549021606183b06250b1b2612160a6b361b38193a9836183b0839083608386b963b998b380b3ba8380b1)) = box27702_15_gram25_run0 := by decide +kernel

private theorem box27702_15_gram25_run : box27702_15_gram23_right.bind (run row27702Orientation.signs 23 0x52b0b490549021606183b06250b1b2612160a6b361b38193a9836183b0839083608386b963b998b380b3ba8380b1) = box27702_15_gram25_run0 :=
  box27702_15_gram25_run0_eq

private def box27702_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram25_run0 0 0 1 11 (56237949117590) false).map Grid.toRows)
private def box27702_15_gram25_left : Option (Grid 12) := box27702_15_gram25_leftRows.map Grid.ofRows
private theorem box27702_15_gram25_left_eq : splitChild? row27702Orientation.signs box27702_15_gram25_run0 0 0 1 11 (56237949117590) false = box27702_15_gram25_left := by decide +kernel

private def box27702_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram25_run0 0 0 1 11 (56237949117590) true).map Grid.toRows)
private def box27702_15_gram25_right : Option (Grid 12) := box27702_15_gram25_rightRows.map Grid.ofRows
private theorem box27702_15_gram25_right_eq : splitChild? row27702Orientation.signs box27702_15_gram25_run0 0 0 1 11 (56237949117590) true = box27702_15_gram25_right := by decide +kernel

private def box27702_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram25_left.bind (run row27702Orientation.signs 18 0x42a7a25352b1534152b042b021b0a493b26354b1b26121b05490325052b665b350b1b031))).map Grid.toRows)
private def box27702_15_gram26_run0 : Option (Grid 12) := box27702_15_gram26_run0Rows.map Grid.ofRows
private theorem box27702_15_gram26_run0_eq : (box27702_15_gram25_left.bind (run row27702Orientation.signs 18 0x42a7a25352b1534152b042b021b0a493b26354b1b26121b05490325052b665b350b1b031)) = box27702_15_gram26_run0 := by decide +kernel

private theorem box27702_15_gram26_run : box27702_15_gram25_left.bind (run row27702Orientation.signs 18 0x42a7a25352b1534152b042b021b0a493b26354b1b26121b05490325052b665b350b1b031) = box27702_15_gram26_run0 :=
  box27702_15_gram26_run0_eq

def box27702_15_gram26 : Tree 12 := .close 18 0x42a7a25352b1534152b042b021b0a493b26354b1b26121b05490325052b665b350b1b031
private theorem box27702_15_gram26_checked : box27702_15_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram26_run (by decide +kernel)

private def box27702_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram25_right.bind (run row27702Orientation.signs 17 0xb42042a7a493b263a263a953a65353413250521052b665b354b153b143b150b1b031))).map Grid.toRows)
private def box27702_15_gram27_run0 : Option (Grid 12) := box27702_15_gram27_run0Rows.map Grid.ofRows
private theorem box27702_15_gram27_run0_eq : (box27702_15_gram25_right.bind (run row27702Orientation.signs 17 0xb42042a7a493b263a263a953a65353413250521052b665b354b153b143b150b1b031)) = box27702_15_gram27_run0 := by decide +kernel

private theorem box27702_15_gram27_run : box27702_15_gram25_right.bind (run row27702Orientation.signs 17 0xb42042a7a493b263a263a953a65353413250521052b665b354b153b143b150b1b031) = box27702_15_gram27_run0 :=
  box27702_15_gram27_run0_eq

def box27702_15_gram27 : Tree 12 := .close 17 0xb42042a7a493b263a263a953a65353413250521052b665b354b153b143b150b1b031
private theorem box27702_15_gram27_checked : box27702_15_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram27_run (by decide +kernel)

def box27702_15_gram25 : Tree 12 := .split 23 0x52b0b490549021606183b06250b1b2612160a6b361b38193a9836183b0839083608386b963b998b380b3ba8380b1 1 11 (56237949117590) box27702_15_gram26 box27702_15_gram27
private theorem box27702_15_gram25_checked : box27702_15_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram25_run box27702_15_gram25_left_eq box27702_15_gram25_right_eq box27702_15_gram26_checked box27702_15_gram27_checked

def box27702_15_gram23 : Tree 12 := .split 6 0xb062608380b1b0626083b031 3 11 (-139303263766473) box27702_15_gram24 box27702_15_gram25
private theorem box27702_15_gram23_checked : box27702_15_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram23_run box27702_15_gram23_left_eq box27702_15_gram23_right_eq box27702_15_gram24_checked box27702_15_gram25_checked

private def box27702_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram22_right.bind (run row27702Orientation.signs 32 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b665b365b153412130a4b8618384b154b1b4903250521081939083504140312160541052b6a1b565b391b361b380b3608360b254b153b143b180b150b1b041b031))).map Grid.toRows)
private def box27702_15_gram28_run0 : Option (Grid 12) := box27702_15_gram28_run0Rows.map Grid.ofRows
private theorem box27702_15_gram28_run0_eq : (box27702_15_gram22_right.bind (run row27702Orientation.signs 32 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b665b365b153412130a4b8618384b154b1b4903250521081939083504140312160541052b6a1b565b391b361b380b3608360b254b153b143b180b150b1b041b031)) = box27702_15_gram28_run0 := by decide +kernel

private def box27702_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram28_run0.bind (run row27702Orientation.signs 18 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b6))).map Grid.toRows)
private def box27702_15_gram28_run32 : Option (Grid 12) := box27702_15_gram28_run32Rows.map Grid.ofRows
private theorem box27702_15_gram28_run32_eq : (box27702_15_gram28_run0.bind (run row27702Orientation.signs 18 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b6)) = box27702_15_gram28_run32 := by decide +kernel

private theorem box27702_15_gram28_run : box27702_15_gram22_right.bind (run row27702Orientation.signs 50 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b665b365b153412130a4b8618384b154b1b4903250521081939083504140312160541052b6a1b565b391b361b380b3608360b254b153b143b180b150b1b041b031) = box27702_15_gram28_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b665b365b153412130a4b8618384b154b1b4903250521081939083504140312160541052b6a1b565b391b361b380b3608360b254b153b143b180b150b1b041b031 box27702_15_gram28_run0_eq (box27702_15_gram28_run32_eq)

def box27702_15_gram28 : Tree 12 := .close 50 0x32a5a274a47252b1a23152b042b0213032b942a792b6b263a263a653b2613250521052b665b365b153412130a4b8618384b154b1b4903250521081939083504140312160541052b6a1b565b391b361b380b3608360b254b153b143b180b150b1b041b031
private theorem box27702_15_gram28_checked : box27702_15_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram28_run (by decide +kernel)

def box27702_15_gram22 : Tree 12 := .split 7 0x84936183809186b963b998b391b3 1 11 (61510264550388) box27702_15_gram23 box27702_15_gram28
private theorem box27702_15_gram22_checked : box27702_15_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram22_run box27702_15_gram22_left_eq box27702_15_gram22_right_eq box27702_15_gram23_checked box27702_15_gram28_checked

def box27702_15_gram20 : Tree 12 := .split 1 0x43b1 3 11 (-147671572027705) box27702_15_gram21 box27702_15_gram22
private theorem box27702_15_gram20_checked : box27702_15_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram20_run box27702_15_gram20_left_eq box27702_15_gram20_right_eq box27702_15_gram21_checked box27702_15_gram22_checked

def box27702_15_gram4 : Tree 12 := .split 7 0xa3b8a6b5ba83a3b8ba83a3b865b3 1 11 (50965633684793) box27702_15_gram5 box27702_15_gram20
private theorem box27702_15_gram4_checked : box27702_15_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram4_run box27702_15_gram4_left_eq box27702_15_gram4_right_eq box27702_15_gram5_checked box27702_15_gram20_checked

def box27702_15_gram2 : Tree 12 := .split 0 0x0 3 11 (-164408188550169) box27702_15_gram3 box27702_15_gram4
private theorem box27702_15_gram2_checked : box27702_15_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram2_run box27702_15_gram2_left_eq box27702_15_gram2_right_eq box27702_15_gram3_checked box27702_15_gram4_checked

private def box27702_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram1_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_15_gram29_run0 : Option (Grid 12) := box27702_15_gram29_run0Rows.map Grid.ofRows
private theorem box27702_15_gram29_run0_eq : (box27702_15_gram1_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_15_gram29_run0 := by decide +kernel

private theorem box27702_15_gram29_run : box27702_15_gram1_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_15_gram29_run0 :=
  box27702_15_gram29_run0_eq

def box27702_15_gram29 : Tree 12 := .close 1 0xb031
private theorem box27702_15_gram29_checked : box27702_15_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram29_run (by decide +kernel)

def box27702_15_gram1 : Tree 12 := .split 3 0xa3b8b3a8ba53 1 11 (72054895415984) box27702_15_gram2 box27702_15_gram29
theorem box27702_15_gram1_checked : box27702_15_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram1_run box27702_15_gram1_left_eq box27702_15_gram1_right_eq box27702_15_gram2_checked box27702_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
