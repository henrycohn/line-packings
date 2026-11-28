module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_9_gram2_run0 : Option (Grid 12) := box27702_9_gram2_run0Rows.map Grid.ofRows
private theorem box27702_9_gram2_run0_eq : (box27702_9_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_9_gram2_run0 := by decide +kernel

private theorem box27702_9_gram2_run : box27702_9_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_9_gram2_run0 :=
  box27702_9_gram2_run0_eq

private def box27702_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram2_run0 0 0 1 11 (64807914850578) false).map Grid.toRows)
private def box27702_9_gram2_left : Option (Grid 12) := box27702_9_gram2_leftRows.map Grid.ofRows
private theorem box27702_9_gram2_left_eq : splitChild? row27702Orientation.signs box27702_9_gram2_run0 0 0 1 11 (64807914850578) false = box27702_9_gram2_left := by decide +kernel

private def box27702_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram2_run0 0 0 1 11 (64807914850578) true).map Grid.toRows)
private def box27702_9_gram2_right : Option (Grid 12) := box27702_9_gram2_rightRows.map Grid.ofRows
private theorem box27702_9_gram2_right_eq : splitChild? row27702Orientation.signs box27702_9_gram2_run0 0 0 1 11 (64807914850578) true = box27702_9_gram2_right := by decide +kernel

private theorem box27702_9_gram3_run : box27702_9_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram2_left

private def box27702_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram2_left 0 0 3 11 (-167496133760719) false).map Grid.toRows)
private def box27702_9_gram3_left : Option (Grid 12) := box27702_9_gram3_leftRows.map Grid.ofRows
private theorem box27702_9_gram3_left_eq : splitChild? row27702Orientation.signs box27702_9_gram2_left 0 0 3 11 (-167496133760719) false = box27702_9_gram3_left := by decide +kernel

private def box27702_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram2_left 0 0 3 11 (-167496133760719) true).map Grid.toRows)
private def box27702_9_gram3_right : Option (Grid 12) := box27702_9_gram3_rightRows.map Grid.ofRows
private theorem box27702_9_gram3_right_eq : splitChild? row27702Orientation.signs box27702_9_gram2_left 0 0 3 11 (-167496133760719) true = box27702_9_gram3_right := by decide +kernel

private def box27702_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram3_left.bind (run row27702Orientation.signs 5 0xb3a8a386a6b565b3ba53))).map Grid.toRows)
private def box27702_9_gram4_run0 : Option (Grid 12) := box27702_9_gram4_run0Rows.map Grid.ofRows
private theorem box27702_9_gram4_run0_eq : (box27702_9_gram3_left.bind (run row27702Orientation.signs 5 0xb3a8a386a6b565b3ba53)) = box27702_9_gram4_run0 := by decide +kernel

private theorem box27702_9_gram4_run : box27702_9_gram3_left.bind (run row27702Orientation.signs 5 0xb3a8a386a6b565b3ba53) = box27702_9_gram4_run0 :=
  box27702_9_gram4_run0_eq

def box27702_9_gram4 : Tree 12 := .close 5 0xb3a8a386a6b565b3ba53
private theorem box27702_9_gram4_checked : box27702_9_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram4_run (by decide +kernel)

private def box27702_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram3_right.bind (run row27702Orientation.signs 5 0xa6b565b382a3a953a3b8))).map Grid.toRows)
private def box27702_9_gram5_run0 : Option (Grid 12) := box27702_9_gram5_run0Rows.map Grid.ofRows
private theorem box27702_9_gram5_run0_eq : (box27702_9_gram3_right.bind (run row27702Orientation.signs 5 0xa6b565b382a3a953a3b8)) = box27702_9_gram5_run0 := by decide +kernel

private theorem box27702_9_gram5_run : box27702_9_gram3_right.bind (run row27702Orientation.signs 5 0xa6b565b382a3a953a3b8) = box27702_9_gram5_run0 :=
  box27702_9_gram5_run0_eq

private def box27702_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram5_run0 0 0 1 11 (44062660856246) false).map Grid.toRows)
private def box27702_9_gram5_left : Option (Grid 12) := box27702_9_gram5_leftRows.map Grid.ofRows
private theorem box27702_9_gram5_left_eq : splitChild? row27702Orientation.signs box27702_9_gram5_run0 0 0 1 11 (44062660856246) false = box27702_9_gram5_left := by decide +kernel

private def box27702_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram5_run0 0 0 1 11 (44062660856246) true).map Grid.toRows)
private def box27702_9_gram5_right : Option (Grid 12) := box27702_9_gram5_rightRows.map Grid.ofRows
private theorem box27702_9_gram5_right_eq : splitChild? row27702Orientation.signs box27702_9_gram5_run0 0 0 1 11 (44062660856246) true = box27702_9_gram5_right := by decide +kernel

private theorem box27702_9_gram6_run : box27702_9_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram5_left

private def box27702_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram5_left 0 0 3 11 (-147503079537158) false).map Grid.toRows)
private def box27702_9_gram6_left : Option (Grid 12) := box27702_9_gram6_leftRows.map Grid.ofRows
private theorem box27702_9_gram6_left_eq : splitChild? row27702Orientation.signs box27702_9_gram5_left 0 0 3 11 (-147503079537158) false = box27702_9_gram6_left := by decide +kernel

private def box27702_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram5_left 0 0 3 11 (-147503079537158) true).map Grid.toRows)
private def box27702_9_gram6_right : Option (Grid 12) := box27702_9_gram6_rightRows.map Grid.ofRows
private theorem box27702_9_gram6_right_eq : splitChild? row27702Orientation.signs box27702_9_gram5_left 0 0 3 11 (-147503079537158) true = box27702_9_gram6_right := by decide +kernel

private def box27702_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram6_left.bind (run row27702Orientation.signs 15 0xa983b08380b186b9a3b88093ba83b0839863809163b998b391b3ba53b031))).map Grid.toRows)
private def box27702_9_gram7_run0 : Option (Grid 12) := box27702_9_gram7_run0Rows.map Grid.ofRows
private theorem box27702_9_gram7_run0_eq : (box27702_9_gram6_left.bind (run row27702Orientation.signs 15 0xa983b08380b186b9a3b88093ba83b0839863809163b998b391b3ba53b031)) = box27702_9_gram7_run0 := by decide +kernel

private theorem box27702_9_gram7_run : box27702_9_gram6_left.bind (run row27702Orientation.signs 15 0xa983b08380b186b9a3b88093ba83b0839863809163b998b391b3ba53b031) = box27702_9_gram7_run0 :=
  box27702_9_gram7_run0_eq

private def box27702_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram7_run0 0 0 1 11 (33690033859080) false).map Grid.toRows)
private def box27702_9_gram7_left : Option (Grid 12) := box27702_9_gram7_leftRows.map Grid.ofRows
private theorem box27702_9_gram7_left_eq : splitChild? row27702Orientation.signs box27702_9_gram7_run0 0 0 1 11 (33690033859080) false = box27702_9_gram7_left := by decide +kernel

private def box27702_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram7_run0 0 0 1 11 (33690033859080) true).map Grid.toRows)
private def box27702_9_gram7_right : Option (Grid 12) := box27702_9_gram7_rightRows.map Grid.ofRows
private theorem box27702_9_gram7_right_eq : splitChild? row27702Orientation.signs box27702_9_gram7_run0 0 0 1 11 (33690033859080) true = box27702_9_gram7_right := by decide +kernel

private def box27702_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram7_left.bind (run row27702Orientation.signs 6 0x91b021b0b062608380b1b031))).map Grid.toRows)
private def box27702_9_gram8_run0 : Option (Grid 12) := box27702_9_gram8_run0Rows.map Grid.ofRows
private theorem box27702_9_gram8_run0_eq : (box27702_9_gram7_left.bind (run row27702Orientation.signs 6 0x91b021b0b062608380b1b031)) = box27702_9_gram8_run0 := by decide +kernel

private theorem box27702_9_gram8_run : box27702_9_gram7_left.bind (run row27702Orientation.signs 6 0x91b021b0b062608380b1b031) = box27702_9_gram8_run0 :=
  box27702_9_gram8_run0_eq

private def box27702_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram8_run0 0 0 3 11 (-157499606648939) false).map Grid.toRows)
private def box27702_9_gram8_left : Option (Grid 12) := box27702_9_gram8_leftRows.map Grid.ofRows
private theorem box27702_9_gram8_left_eq : splitChild? row27702Orientation.signs box27702_9_gram8_run0 0 0 3 11 (-157499606648939) false = box27702_9_gram8_left := by decide +kernel

private def box27702_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram8_run0 0 0 3 11 (-157499606648939) true).map Grid.toRows)
private def box27702_9_gram8_right : Option (Grid 12) := box27702_9_gram8_rightRows.map Grid.ofRows
private theorem box27702_9_gram8_right_eq : splitChild? row27702Orientation.signs box27702_9_gram8_run0 0 0 3 11 (-157499606648939) true = box27702_9_gram8_right := by decide +kernel

private def box27702_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram8_left.bind (run row27702Orientation.signs 28 0x42a7a274a493a983a26342b1b26161b021b0b490b2603210a3b842a721b698b3a6b361b3a493ba839083ba53a95360b253b143b180b1b031))).map Grid.toRows)
private def box27702_9_gram9_run0 : Option (Grid 12) := box27702_9_gram9_run0Rows.map Grid.ofRows
private theorem box27702_9_gram9_run0_eq : (box27702_9_gram8_left.bind (run row27702Orientation.signs 28 0x42a7a274a493a983a26342b1b26161b021b0b490b2603210a3b842a721b698b3a6b361b3a493ba839083ba53a95360b253b143b180b1b031)) = box27702_9_gram9_run0 := by decide +kernel

private theorem box27702_9_gram9_run : box27702_9_gram8_left.bind (run row27702Orientation.signs 28 0x42a7a274a493a983a26342b1b26161b021b0b490b2603210a3b842a721b698b3a6b361b3a493ba839083ba53a95360b253b143b180b1b031) = box27702_9_gram9_run0 :=
  box27702_9_gram9_run0_eq

def box27702_9_gram9 : Tree 12 := .close 28 0x42a7a274a493a983a26342b1b26161b021b0b490b2603210a3b842a721b698b3a6b361b3a493ba839083ba53a95360b253b143b180b1b031
private theorem box27702_9_gram9_checked : box27702_9_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram9_run (by decide +kernel)

private def box27702_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram8_right.bind (run row27702Orientation.signs 23 0x42a7a274a49343b1a2b142b1b26121b0b490a1b84391b261903121b061b9a3b8a9b391b381b361b3ba8340b1b031))).map Grid.toRows)
private def box27702_9_gram10_run0 : Option (Grid 12) := box27702_9_gram10_run0Rows.map Grid.ofRows
private theorem box27702_9_gram10_run0_eq : (box27702_9_gram8_right.bind (run row27702Orientation.signs 23 0x42a7a274a49343b1a2b142b1b26121b0b490a1b84391b261903121b061b9a3b8a9b391b381b361b3ba8340b1b031)) = box27702_9_gram10_run0 := by decide +kernel

private theorem box27702_9_gram10_run : box27702_9_gram8_right.bind (run row27702Orientation.signs 23 0x42a7a274a49343b1a2b142b1b26121b0b490a1b84391b261903121b061b9a3b8a9b391b381b361b3ba8340b1b031) = box27702_9_gram10_run0 :=
  box27702_9_gram10_run0_eq

def box27702_9_gram10 : Tree 12 := .close 23 0x42a7a274a49343b1a2b142b1b26121b0b490a1b84391b261903121b061b9a3b8a9b391b381b361b3ba8340b1b031
private theorem box27702_9_gram10_checked : box27702_9_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram10_run (by decide +kernel)

def box27702_9_gram8 : Tree 12 := .split 6 0x91b021b0b062608380b1b031 3 11 (-157499606648939) box27702_9_gram9 box27702_9_gram10
private theorem box27702_9_gram8_checked : box27702_9_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram8_run box27702_9_gram8_left_eq box27702_9_gram8_right_eq box27702_9_gram9_checked box27702_9_gram10_checked

private def box27702_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram7_right.bind (run row27702Orientation.signs 10 0x32102160618360b2b06261b3608343b180b1b031))).map Grid.toRows)
private def box27702_9_gram11_run0 : Option (Grid 12) := box27702_9_gram11_run0Rows.map Grid.ofRows
private theorem box27702_9_gram11_run0_eq : (box27702_9_gram7_right.bind (run row27702Orientation.signs 10 0x32102160618360b2b06261b3608343b180b1b031)) = box27702_9_gram11_run0 := by decide +kernel

private theorem box27702_9_gram11_run : box27702_9_gram7_right.bind (run row27702Orientation.signs 10 0x32102160618360b2b06261b3608343b180b1b031) = box27702_9_gram11_run0 :=
  box27702_9_gram11_run0_eq

private def box27702_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram11_run0 0 0 3 11 (-157499606648939) false).map Grid.toRows)
private def box27702_9_gram11_left : Option (Grid 12) := box27702_9_gram11_leftRows.map Grid.ofRows
private theorem box27702_9_gram11_left_eq : splitChild? row27702Orientation.signs box27702_9_gram11_run0 0 0 3 11 (-157499606648939) false = box27702_9_gram11_left := by decide +kernel

private def box27702_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram11_run0 0 0 3 11 (-157499606648939) true).map Grid.toRows)
private def box27702_9_gram11_right : Option (Grid 12) := box27702_9_gram11_rightRows.map Grid.ofRows
private theorem box27702_9_gram11_right_eq : splitChild? row27702Orientation.signs box27702_9_gram11_run0 0 0 3 11 (-157499606648939) true = box27702_9_gram11_right := by decide +kernel

private def box27702_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031))).map Grid.toRows)
private def box27702_9_gram12_run0 : Option (Grid 12) := box27702_9_gram12_run0Rows.map Grid.ofRows
private theorem box27702_9_gram12_run0_eq : (box27702_9_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031)) = box27702_9_gram12_run0 := by decide +kernel

private theorem box27702_9_gram12_run : box27702_9_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031) = box27702_9_gram12_run0 :=
  box27702_9_gram12_run0_eq

def box27702_9_gram12 : Tree 12 := .close 5 0xb062b21021b661b3b031
private theorem box27702_9_gram12_checked : box27702_9_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram12_run (by decide +kernel)

private def box27702_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram11_right.bind (run row27702Orientation.signs 8 0xb062b24042a7a493a26363b9a6b3ba83))).map Grid.toRows)
private def box27702_9_gram13_run0 : Option (Grid 12) := box27702_9_gram13_run0Rows.map Grid.ofRows
private theorem box27702_9_gram13_run0_eq : (box27702_9_gram11_right.bind (run row27702Orientation.signs 8 0xb062b24042a7a493a26363b9a6b3ba83)) = box27702_9_gram13_run0 := by decide +kernel

private theorem box27702_9_gram13_run : box27702_9_gram11_right.bind (run row27702Orientation.signs 8 0xb062b24042a7a493a26363b9a6b3ba83) = box27702_9_gram13_run0 :=
  box27702_9_gram13_run0_eq

def box27702_9_gram13 : Tree 12 := .close 8 0xb062b24042a7a493a26363b9a6b3ba83
private theorem box27702_9_gram13_checked : box27702_9_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram13_run (by decide +kernel)

def box27702_9_gram11 : Tree 12 := .split 10 0x32102160618360b2b06261b3608343b180b1b031 3 11 (-157499606648939) box27702_9_gram12 box27702_9_gram13
private theorem box27702_9_gram11_checked : box27702_9_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram11_run box27702_9_gram11_left_eq box27702_9_gram11_right_eq box27702_9_gram12_checked box27702_9_gram13_checked

def box27702_9_gram7 : Tree 12 := .split 15 0xa983b08380b186b9a3b88093ba83b0839863809163b998b391b3ba53b031 1 11 (33690033859080) box27702_9_gram8 box27702_9_gram11
private theorem box27702_9_gram7_checked : box27702_9_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram7_run box27702_9_gram7_left_eq box27702_9_gram7_right_eq box27702_9_gram8_checked box27702_9_gram11_checked

private def box27702_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram6_right.bind (run row27702Orientation.signs 6 0xb08361b38093a98363b998b3))).map Grid.toRows)
private def box27702_9_gram14_run0 : Option (Grid 12) := box27702_9_gram14_run0Rows.map Grid.ofRows
private theorem box27702_9_gram14_run0_eq : (box27702_9_gram6_right.bind (run row27702Orientation.signs 6 0xb08361b38093a98363b998b3)) = box27702_9_gram14_run0 := by decide +kernel

private theorem box27702_9_gram14_run : box27702_9_gram6_right.bind (run row27702Orientation.signs 6 0xb08361b38093a98363b998b3) = box27702_9_gram14_run0 :=
  box27702_9_gram14_run0_eq

private def box27702_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram14_run0 0 0 1 11 (33690033859080) false).map Grid.toRows)
private def box27702_9_gram14_left : Option (Grid 12) := box27702_9_gram14_leftRows.map Grid.ofRows
private theorem box27702_9_gram14_left_eq : splitChild? row27702Orientation.signs box27702_9_gram14_run0 0 0 1 11 (33690033859080) false = box27702_9_gram14_left := by decide +kernel

private def box27702_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram14_run0 0 0 1 11 (33690033859080) true).map Grid.toRows)
private def box27702_9_gram14_right : Option (Grid 12) := box27702_9_gram14_rightRows.map Grid.ofRows
private theorem box27702_9_gram14_right_eq : splitChild? row27702Orientation.signs box27702_9_gram14_run0 0 0 1 11 (33690033859080) true = box27702_9_gram14_right := by decide +kernel

private def box27702_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram14_left.bind (run row27702Orientation.signs 25 0x42a7a28382b142b1b26121b0a4903210a083816332b180b1b26121b061b38193b26121b061b991b391b8a09550b140b1b031))).map Grid.toRows)
private def box27702_9_gram15_run0 : Option (Grid 12) := box27702_9_gram15_run0Rows.map Grid.ofRows
private theorem box27702_9_gram15_run0_eq : (box27702_9_gram14_left.bind (run row27702Orientation.signs 25 0x42a7a28382b142b1b26121b0a4903210a083816332b180b1b26121b061b38193b26121b061b991b391b8a09550b140b1b031)) = box27702_9_gram15_run0 := by decide +kernel

private theorem box27702_9_gram15_run : box27702_9_gram14_left.bind (run row27702Orientation.signs 25 0x42a7a28382b142b1b26121b0a4903210a083816332b180b1b26121b061b38193b26121b061b991b391b8a09550b140b1b031) = box27702_9_gram15_run0 :=
  box27702_9_gram15_run0_eq

def box27702_9_gram15 : Tree 12 := .close 25 0x42a7a28382b142b1b26121b0a4903210a083816332b180b1b26121b061b38193b26121b061b991b391b8a09550b140b1b031
private theorem box27702_9_gram15_checked : box27702_9_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram15_run (by decide +kernel)

private def box27702_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram14_right.bind (run row27702Orientation.signs 4 0x321091b021b0b031))).map Grid.toRows)
private def box27702_9_gram16_run0 : Option (Grid 12) := box27702_9_gram16_run0Rows.map Grid.ofRows
private theorem box27702_9_gram16_run0_eq : (box27702_9_gram14_right.bind (run row27702Orientation.signs 4 0x321091b021b0b031)) = box27702_9_gram16_run0 := by decide +kernel

private theorem box27702_9_gram16_run : box27702_9_gram14_right.bind (run row27702Orientation.signs 4 0x321091b021b0b031) = box27702_9_gram16_run0 :=
  box27702_9_gram16_run0_eq

private def box27702_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram16_run0 0 0 3 11 (-137506552425377) false).map Grid.toRows)
private def box27702_9_gram16_left : Option (Grid 12) := box27702_9_gram16_leftRows.map Grid.ofRows
private theorem box27702_9_gram16_left_eq : splitChild? row27702Orientation.signs box27702_9_gram16_run0 0 0 3 11 (-137506552425377) false = box27702_9_gram16_left := by decide +kernel

private def box27702_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram16_run0 0 0 3 11 (-137506552425377) true).map Grid.toRows)
private def box27702_9_gram16_right : Option (Grid 12) := box27702_9_gram16_rightRows.map Grid.ofRows
private theorem box27702_9_gram16_right_eq : splitChild? row27702Orientation.signs box27702_9_gram16_run0 0 0 3 11 (-137506552425377) true = box27702_9_gram16_right := by decide +kernel

private def box27702_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram16_left.bind (run row27702Orientation.signs 30 0x10b3b04242b140b1b26121b0b49042a761b3a493a9839083a263a65380b1b261403163b961b9a3b8619898b3a6b365b391b381b3ba83ba5343b1b031))).map Grid.toRows)
private def box27702_9_gram17_run0 : Option (Grid 12) := box27702_9_gram17_run0Rows.map Grid.ofRows
private theorem box27702_9_gram17_run0_eq : (box27702_9_gram16_left.bind (run row27702Orientation.signs 30 0x10b3b04242b140b1b26121b0b49042a761b3a493a9839083a263a65380b1b261403163b961b9a3b8619898b3a6b365b391b381b3ba83ba5343b1b031)) = box27702_9_gram17_run0 := by decide +kernel

private theorem box27702_9_gram17_run : box27702_9_gram16_left.bind (run row27702Orientation.signs 30 0x10b3b04242b140b1b26121b0b49042a761b3a493a9839083a263a65380b1b261403163b961b9a3b8619898b3a6b365b391b381b3ba83ba5343b1b031) = box27702_9_gram17_run0 :=
  box27702_9_gram17_run0_eq

def box27702_9_gram17 : Tree 12 := .close 30 0x10b3b04242b140b1b26121b0b49042a761b3a493a9839083a263a65380b1b261403163b961b9a3b8619898b3a6b365b391b381b3ba83ba5343b1b031
private theorem box27702_9_gram17_checked : box27702_9_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram17_run (by decide +kernel)

private def box27702_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram16_right.bind (run row27702Orientation.signs 25 0x42a7a263a65365b1a2b142b132b1b26121b0a4903210b261a051903121b0531063b961b9a1b5a09591b361b350b140b1b031))).map Grid.toRows)
private def box27702_9_gram18_run0 : Option (Grid 12) := box27702_9_gram18_run0Rows.map Grid.ofRows
private theorem box27702_9_gram18_run0_eq : (box27702_9_gram16_right.bind (run row27702Orientation.signs 25 0x42a7a263a65365b1a2b142b132b1b26121b0a4903210b261a051903121b0531063b961b9a1b5a09591b361b350b140b1b031)) = box27702_9_gram18_run0 := by decide +kernel

private theorem box27702_9_gram18_run : box27702_9_gram16_right.bind (run row27702Orientation.signs 25 0x42a7a263a65365b1a2b142b132b1b26121b0a4903210b261a051903121b0531063b961b9a1b5a09591b361b350b140b1b031) = box27702_9_gram18_run0 :=
  box27702_9_gram18_run0_eq

def box27702_9_gram18 : Tree 12 := .close 25 0x42a7a263a65365b1a2b142b132b1b26121b0a4903210b261a051903121b0531063b961b9a1b5a09591b361b350b140b1b031
private theorem box27702_9_gram18_checked : box27702_9_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram18_run (by decide +kernel)

def box27702_9_gram16 : Tree 12 := .split 4 0x321091b021b0b031 3 11 (-137506552425377) box27702_9_gram17 box27702_9_gram18
private theorem box27702_9_gram16_checked : box27702_9_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram16_run box27702_9_gram16_left_eq box27702_9_gram16_right_eq box27702_9_gram17_checked box27702_9_gram18_checked

def box27702_9_gram14 : Tree 12 := .split 6 0xb08361b38093a98363b998b3 1 11 (33690033859080) box27702_9_gram15 box27702_9_gram16
private theorem box27702_9_gram14_checked : box27702_9_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram14_run box27702_9_gram14_left_eq box27702_9_gram14_right_eq box27702_9_gram15_checked box27702_9_gram16_checked

def box27702_9_gram6 : Tree 12 := .split 0 0x0 3 11 (-147503079537158) box27702_9_gram7 box27702_9_gram14
private theorem box27702_9_gram6_checked : box27702_9_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram6_run box27702_9_gram6_left_eq box27702_9_gram6_right_eq box27702_9_gram7_checked box27702_9_gram14_checked

private theorem box27702_9_gram19_run : box27702_9_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram5_right

private def box27702_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram5_right 0 0 3 11 (-147503079537158) false).map Grid.toRows)
private def box27702_9_gram19_left : Option (Grid 12) := box27702_9_gram19_leftRows.map Grid.ofRows
private theorem box27702_9_gram19_left_eq : splitChild? row27702Orientation.signs box27702_9_gram5_right 0 0 3 11 (-147503079537158) false = box27702_9_gram19_left := by decide +kernel

private def box27702_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram5_right 0 0 3 11 (-147503079537158) true).map Grid.toRows)
private def box27702_9_gram19_right : Option (Grid 12) := box27702_9_gram19_rightRows.map Grid.ofRows
private theorem box27702_9_gram19_right_eq : splitChild? row27702Orientation.signs box27702_9_gram5_right 0 0 3 11 (-147503079537158) true = box27702_9_gram19_right := by decide +kernel

private def box27702_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram19_left.bind (run row27702Orientation.signs 26 0xb062b24042a7a493a983a2633210216021b6a6b361b3ba836183b0836083809186b963b9a3b898b391b3ba83ba5360b243b1b031))).map Grid.toRows)
private def box27702_9_gram20_run0 : Option (Grid 12) := box27702_9_gram20_run0Rows.map Grid.ofRows
private theorem box27702_9_gram20_run0_eq : (box27702_9_gram19_left.bind (run row27702Orientation.signs 26 0xb062b24042a7a493a983a2633210216021b6a6b361b3ba836183b0836083809186b963b9a3b898b391b3ba83ba5360b243b1b031)) = box27702_9_gram20_run0 := by decide +kernel

private theorem box27702_9_gram20_run : box27702_9_gram19_left.bind (run row27702Orientation.signs 26 0xb062b24042a7a493a983a2633210216021b6a6b361b3ba836183b0836083809186b963b9a3b898b391b3ba83ba5360b243b1b031) = box27702_9_gram20_run0 :=
  box27702_9_gram20_run0_eq

def box27702_9_gram20 : Tree 12 := .close 26 0xb062b24042a7a493a983a2633210216021b6a6b361b3ba836183b0836083809186b963b9a3b898b391b3ba83ba5360b243b1b031
private theorem box27702_9_gram20_checked : box27702_9_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram20_run (by decide +kernel)

private def box27702_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram19_right.bind (run row27702Orientation.signs 7 0x809186b99183986363b998b391b3))).map Grid.toRows)
private def box27702_9_gram21_run0 : Option (Grid 12) := box27702_9_gram21_run0Rows.map Grid.ofRows
private theorem box27702_9_gram21_run0_eq : (box27702_9_gram19_right.bind (run row27702Orientation.signs 7 0x809186b99183986363b998b391b3)) = box27702_9_gram21_run0 := by decide +kernel

private theorem box27702_9_gram21_run : box27702_9_gram19_right.bind (run row27702Orientation.signs 7 0x809186b99183986363b998b391b3) = box27702_9_gram21_run0 :=
  box27702_9_gram21_run0_eq

private def box27702_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram21_run0 0 0 1 11 (54435287853412) false).map Grid.toRows)
private def box27702_9_gram21_left : Option (Grid 12) := box27702_9_gram21_leftRows.map Grid.ofRows
private theorem box27702_9_gram21_left_eq : splitChild? row27702Orientation.signs box27702_9_gram21_run0 0 0 1 11 (54435287853412) false = box27702_9_gram21_left := by decide +kernel

private def box27702_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram21_run0 0 0 1 11 (54435287853412) true).map Grid.toRows)
private def box27702_9_gram21_right : Option (Grid 12) := box27702_9_gram21_rightRows.map Grid.ofRows
private theorem box27702_9_gram21_right_eq : splitChild? row27702Orientation.signs box27702_9_gram21_run0 0 0 1 11 (54435287853412) true = box27702_9_gram21_right := by decide +kernel

private def box27702_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram21_left.bind (run row27702Orientation.signs 6 0xb062608380b1b08354b1b031))).map Grid.toRows)
private def box27702_9_gram22_run0 : Option (Grid 12) := box27702_9_gram22_run0Rows.map Grid.ofRows
private theorem box27702_9_gram22_run0_eq : (box27702_9_gram21_left.bind (run row27702Orientation.signs 6 0xb062608380b1b08354b1b031)) = box27702_9_gram22_run0 := by decide +kernel

private theorem box27702_9_gram22_run : box27702_9_gram21_left.bind (run row27702Orientation.signs 6 0xb062608380b1b08354b1b031) = box27702_9_gram22_run0 :=
  box27702_9_gram22_run0_eq

private def box27702_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram22_run0 0 0 3 11 (-137506552425377) false).map Grid.toRows)
private def box27702_9_gram22_left : Option (Grid 12) := box27702_9_gram22_leftRows.map Grid.ofRows
private theorem box27702_9_gram22_left_eq : splitChild? row27702Orientation.signs box27702_9_gram22_run0 0 0 3 11 (-137506552425377) false = box27702_9_gram22_left := by decide +kernel

private def box27702_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram22_run0 0 0 3 11 (-137506552425377) true).map Grid.toRows)
private def box27702_9_gram22_right : Option (Grid 12) := box27702_9_gram22_rightRows.map Grid.ofRows
private theorem box27702_9_gram22_right_eq : splitChild? row27702Orientation.signs box27702_9_gram22_run0 0 0 3 11 (-137506552425377) true = box27702_9_gram22_right := by decide +kernel

private def box27702_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram22_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a493a263a953a65340b15341b490549032505210321052b665b3b06250b1534154902160a6b361b3ba83a983618390836083b06286b963b9a3b898b380b3ba83b0836083ba5360b243b180b150b1b031))).map Grid.toRows)
private def box27702_9_gram23_run0 : Option (Grid 12) := box27702_9_gram23_run0Rows.map Grid.ofRows
private theorem box27702_9_gram23_run0_eq : (box27702_9_gram22_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a493a263a953a65340b15341b490549032505210321052b665b3b06250b1534154902160a6b361b3ba83a983618390836083b06286b963b9a3b898b380b3ba83b0836083ba5360b243b180b150b1b031)) = box27702_9_gram23_run0 := by decide +kernel

private def box27702_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram23_run0.bind (run row27702Orientation.signs 11 0xb062b24042a7a493a263a953a65340b15341b4905490))).map Grid.toRows)
private def box27702_9_gram23_run32 : Option (Grid 12) := box27702_9_gram23_run32Rows.map Grid.ofRows
private theorem box27702_9_gram23_run32_eq : (box27702_9_gram23_run0.bind (run row27702Orientation.signs 11 0xb062b24042a7a493a263a953a65340b15341b4905490)) = box27702_9_gram23_run32 := by decide +kernel

private theorem box27702_9_gram23_run : box27702_9_gram22_left.bind (run row27702Orientation.signs 43 0xb062b24042a7a493a263a953a65340b15341b490549032505210321052b665b3b06250b1534154902160a6b361b3ba83a983618390836083b06286b963b9a3b898b380b3ba83b0836083ba5360b243b180b150b1b031) = box27702_9_gram23_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0xb062b24042a7a493a263a953a65340b15341b490549032505210321052b665b3b06250b1534154902160a6b361b3ba83a983618390836083b06286b963b9a3b898b380b3ba83b0836083ba5360b243b180b150b1b031 box27702_9_gram23_run0_eq (box27702_9_gram23_run32_eq)

def box27702_9_gram23 : Tree 12 := .close 43 0xb062b24042a7a493a263a953a65340b15341b490549032505210321052b665b3b06250b1534154902160a6b361b3ba83a983618390836083b06286b963b9a3b898b380b3ba83b0836083ba5360b243b180b150b1b031
private theorem box27702_9_gram23_checked : box27702_9_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram23_run (by decide +kernel)

private def box27702_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram22_right.bind (run row27702Orientation.signs 32 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b180b140b1b261534121b0b4905490321061b965b391b361b3a4938193a983908380b1b261403121b063b961b991b8a1b598b391b381b361b3ba8343b150b1b031))).map Grid.toRows)
private def box27702_9_gram24_run0 : Option (Grid 12) := box27702_9_gram24_run0Rows.map Grid.ofRows
private theorem box27702_9_gram24_run0_eq : (box27702_9_gram22_right.bind (run row27702Orientation.signs 32 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b180b140b1b261534121b0b4905490321061b965b391b361b3a4938193a983908380b1b261403121b063b961b991b8a1b598b391b381b361b3ba8343b150b1b031)) = box27702_9_gram24_run0 := by decide +kernel

private def box27702_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram24_run0.bind (run row27702Orientation.signs 17 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b1))).map Grid.toRows)
private def box27702_9_gram24_run32 : Option (Grid 12) := box27702_9_gram24_run32Rows.map Grid.ofRows
private theorem box27702_9_gram24_run32_eq : (box27702_9_gram24_run0.bind (run row27702Orientation.signs 17 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b1)) = box27702_9_gram24_run32 := by decide +kernel

private theorem box27702_9_gram24_run : box27702_9_gram22_right.bind (run row27702Orientation.signs 49 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b180b140b1b261534121b0b4905490321061b965b391b361b3a4938193a983908380b1b261403121b063b961b991b8a1b598b391b381b361b3ba8343b150b1b031) = box27702_9_gram24_run32 :=
  run_from_eq row27702Orientation.signs 32 17 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b180b140b1b261534121b0b4905490321061b965b391b361b3a4938193a983908380b1b261403121b063b961b991b8a1b598b391b381b361b3ba8343b150b1b031 box27702_9_gram24_run0_eq (box27702_9_gram24_run32_eq)

def box27702_9_gram24 : Tree 12 := .close 49 0xb04242b1b261403121b0b490b42042a761b39083a263a653a45365b154b143b1a2b180b140b1b261534121b0b4905490321061b965b391b361b3a4938193a983908380b1b261403121b063b961b991b8a1b598b391b381b361b3ba8343b150b1b031
private theorem box27702_9_gram24_checked : box27702_9_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram24_run (by decide +kernel)

def box27702_9_gram22 : Tree 12 := .split 6 0xb062608380b1b08354b1b031 3 11 (-137506552425377) box27702_9_gram23 box27702_9_gram24
private theorem box27702_9_gram22_checked : box27702_9_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram22_run box27702_9_gram22_left_eq box27702_9_gram22_right_eq box27702_9_gram23_checked box27702_9_gram24_checked

private def box27702_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram21_right.bind (run row27702Orientation.signs 16 0xa9535341b06254b154909083608380b150b1b0624031608343b180b1b041b031))).map Grid.toRows)
private def box27702_9_gram25_run0 : Option (Grid 12) := box27702_9_gram25_run0Rows.map Grid.ofRows
private theorem box27702_9_gram25_run0_eq : (box27702_9_gram21_right.bind (run row27702Orientation.signs 16 0xa9535341b06254b154909083608380b150b1b0624031608343b180b1b041b031)) = box27702_9_gram25_run0 := by decide +kernel

private theorem box27702_9_gram25_run : box27702_9_gram21_right.bind (run row27702Orientation.signs 16 0xa9535341b06254b154909083608380b150b1b0624031608343b180b1b041b031) = box27702_9_gram25_run0 :=
  box27702_9_gram25_run0_eq

private def box27702_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram25_run0 0 0 3 11 (-137506552425377) false).map Grid.toRows)
private def box27702_9_gram25_left : Option (Grid 12) := box27702_9_gram25_leftRows.map Grid.ofRows
private theorem box27702_9_gram25_left_eq : splitChild? row27702Orientation.signs box27702_9_gram25_run0 0 0 3 11 (-137506552425377) false = box27702_9_gram25_left := by decide +kernel

private def box27702_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram25_run0 0 0 3 11 (-137506552425377) true).map Grid.toRows)
private def box27702_9_gram25_right : Option (Grid 12) := box27702_9_gram25_rightRows.map Grid.ofRows
private theorem box27702_9_gram25_right_eq : splitChild? row27702Orientation.signs box27702_9_gram25_run0 0 0 3 11 (-137506552425377) true = box27702_9_gram25_right := by decide +kernel

private def box27702_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram25_left.bind (run row27702Orientation.signs 32 0xb241b42142b021b0b490b2602160b2406140642042a761b3a493a9836083a263a65360b2b0624031321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba5343b180b1b031))).map Grid.toRows)
private def box27702_9_gram26_run0 : Option (Grid 12) := box27702_9_gram26_run0Rows.map Grid.ofRows
private theorem box27702_9_gram26_run0_eq : (box27702_9_gram25_left.bind (run row27702Orientation.signs 32 0xb241b42142b021b0b490b2602160b2406140642042a761b3a493a9836083a263a65360b2b0624031321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba5343b180b1b031)) = box27702_9_gram26_run0 := by decide +kernel

private def box27702_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram26_run0.bind (run row27702Orientation.signs 4 0xb241b42142b021b0))).map Grid.toRows)
private def box27702_9_gram26_run32 : Option (Grid 12) := box27702_9_gram26_run32Rows.map Grid.ofRows
private theorem box27702_9_gram26_run32_eq : (box27702_9_gram26_run0.bind (run row27702Orientation.signs 4 0xb241b42142b021b0)) = box27702_9_gram26_run32 := by decide +kernel

private theorem box27702_9_gram26_run : box27702_9_gram25_left.bind (run row27702Orientation.signs 36 0xb241b42142b021b0b490b2602160b2406140642042a761b3a493a9836083a263a65360b2b0624031321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba5343b180b1b031) = box27702_9_gram26_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0xb241b42142b021b0b490b2602160b2406140642042a761b3a493a9836083a263a65360b2b0624031321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba5343b180b1b031 box27702_9_gram26_run0_eq (box27702_9_gram26_run32_eq)

def box27702_9_gram26 : Tree 12 := .close 36 0xb241b42142b021b0b490b2602160b2406140642042a761b3a493a9836083a263a65360b2b0624031321086b963b9a3b821b698b3a6b365b361b3ba8390836083ba5343b180b1b031
private theorem box27702_9_gram26_checked : box27702_9_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram26_run (by decide +kernel)

private def box27702_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram25_right.bind (run row27702Orientation.signs 32 0xb062b24042a7a253526352b0b26121b03250a4b852b665b3ba53b062b261534152b02160608354b150b1b49080b36183b06261b3849381939083608386b963b998b391b380b380b1))).map Grid.toRows)
private def box27702_9_gram27_run0 : Option (Grid 12) := box27702_9_gram27_run0Rows.map Grid.ofRows
private theorem box27702_9_gram27_run0_eq : (box27702_9_gram25_right.bind (run row27702Orientation.signs 32 0xb062b24042a7a253526352b0b26121b03250a4b852b665b3ba53b062b261534152b02160608354b150b1b49080b36183b06261b3849381939083608386b963b998b391b380b380b1)) = box27702_9_gram27_run0 := by decide +kernel

private def box27702_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram27_run0.bind (run row27702Orientation.signs 4 0xb062b24042a7a253))).map Grid.toRows)
private def box27702_9_gram27_run32 : Option (Grid 12) := box27702_9_gram27_run32Rows.map Grid.ofRows
private theorem box27702_9_gram27_run32_eq : (box27702_9_gram27_run0.bind (run row27702Orientation.signs 4 0xb062b24042a7a253)) = box27702_9_gram27_run32 := by decide +kernel

private theorem box27702_9_gram27_run : box27702_9_gram25_right.bind (run row27702Orientation.signs 36 0xb062b24042a7a253526352b0b26121b03250a4b852b665b3ba53b062b261534152b02160608354b150b1b49080b36183b06261b3849381939083608386b963b998b391b380b380b1) = box27702_9_gram27_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0xb062b24042a7a253526352b0b26121b03250a4b852b665b3ba53b062b261534152b02160608354b150b1b49080b36183b06261b3849381939083608386b963b998b391b380b380b1 box27702_9_gram27_run0_eq (box27702_9_gram27_run32_eq)

def box27702_9_gram27 : Tree 12 := .close 36 0xb062b24042a7a253526352b0b26121b03250a4b852b665b3ba53b062b261534152b02160608354b150b1b49080b36183b06261b3849381939083608386b963b998b391b380b380b1
private theorem box27702_9_gram27_checked : box27702_9_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram27_run (by decide +kernel)

def box27702_9_gram25 : Tree 12 := .split 16 0xa9535341b06254b154909083608380b150b1b0624031608343b180b1b041b031 3 11 (-137506552425377) box27702_9_gram26 box27702_9_gram27
private theorem box27702_9_gram25_checked : box27702_9_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram25_run box27702_9_gram25_left_eq box27702_9_gram25_right_eq box27702_9_gram26_checked box27702_9_gram27_checked

def box27702_9_gram21 : Tree 12 := .split 7 0x809186b99183986363b998b391b3 1 11 (54435287853412) box27702_9_gram22 box27702_9_gram25
private theorem box27702_9_gram21_checked : box27702_9_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram21_run box27702_9_gram21_left_eq box27702_9_gram21_right_eq box27702_9_gram22_checked box27702_9_gram25_checked

def box27702_9_gram19 : Tree 12 := .split 0 0x0 3 11 (-147503079537158) box27702_9_gram20 box27702_9_gram21
private theorem box27702_9_gram19_checked : box27702_9_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram19_run box27702_9_gram19_left_eq box27702_9_gram19_right_eq box27702_9_gram20_checked box27702_9_gram21_checked

def box27702_9_gram5 : Tree 12 := .split 5 0xa6b565b382a3a953a3b8 1 11 (44062660856246) box27702_9_gram6 box27702_9_gram19
private theorem box27702_9_gram5_checked : box27702_9_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram5_run box27702_9_gram5_left_eq box27702_9_gram5_right_eq box27702_9_gram6_checked box27702_9_gram19_checked

def box27702_9_gram3 : Tree 12 := .split 0 0x0 3 11 (-167496133760719) box27702_9_gram4 box27702_9_gram5
private theorem box27702_9_gram3_checked : box27702_9_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram3_run box27702_9_gram3_left_eq box27702_9_gram3_right_eq box27702_9_gram4_checked box27702_9_gram5_checked

private def box27702_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041))).map Grid.toRows)
private def box27702_9_gram28_run0 : Option (Grid 12) := box27702_9_gram28_run0Rows.map Grid.ofRows
private theorem box27702_9_gram28_run0_eq : (box27702_9_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041)) = box27702_9_gram28_run0 := by decide +kernel

private theorem box27702_9_gram28_run : box27702_9_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041) = box27702_9_gram28_run0 :=
  box27702_9_gram28_run0_eq

private def box27702_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram28_run0 0 0 3 11 (-157769406405474) false).map Grid.toRows)
private def box27702_9_gram28_left : Option (Grid 12) := box27702_9_gram28_leftRows.map Grid.ofRows
private theorem box27702_9_gram28_left_eq : splitChild? row27702Orientation.signs box27702_9_gram28_run0 0 0 3 11 (-157769406405474) false = box27702_9_gram28_left := by decide +kernel

private def box27702_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram28_run0 0 0 3 11 (-157769406405474) true).map Grid.toRows)
private def box27702_9_gram28_right : Option (Grid 12) := box27702_9_gram28_rightRows.map Grid.ofRows
private theorem box27702_9_gram28_right_eq : splitChild? row27702Orientation.signs box27702_9_gram28_run0 0 0 3 11 (-157769406405474) true = box27702_9_gram28_right := by decide +kernel

private def box27702_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram28_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_9_gram29_run0 : Option (Grid 12) := box27702_9_gram29_run0Rows.map Grid.ofRows
private theorem box27702_9_gram29_run0_eq : (box27702_9_gram28_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_9_gram29_run0 := by decide +kernel

private theorem box27702_9_gram29_run : box27702_9_gram28_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_9_gram29_run0 :=
  box27702_9_gram29_run0_eq

def box27702_9_gram29 : Tree 12 := .close 1 0xb031
private theorem box27702_9_gram29_checked : box27702_9_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram29_run (by decide +kernel)

private def box27702_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram28_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3))).map Grid.toRows)
private def box27702_9_gram30_run0 : Option (Grid 12) := box27702_9_gram30_run0Rows.map Grid.ofRows
private theorem box27702_9_gram30_run0_eq : (box27702_9_gram28_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3)) = box27702_9_gram30_run0 := by decide +kernel

private theorem box27702_9_gram30_run : box27702_9_gram28_right.bind (run row27702Orientation.signs 3 0xa3b8a6b565b3) = box27702_9_gram30_run0 :=
  box27702_9_gram30_run0_eq

private def box27702_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram30_run0 0 0 1 11 (85553168844910) false).map Grid.toRows)
private def box27702_9_gram30_left : Option (Grid 12) := box27702_9_gram30_leftRows.map Grid.ofRows
private theorem box27702_9_gram30_left_eq : splitChild? row27702Orientation.signs box27702_9_gram30_run0 0 0 1 11 (85553168844910) false = box27702_9_gram30_left := by decide +kernel

private def box27702_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram30_run0 0 0 1 11 (85553168844910) true).map Grid.toRows)
private def box27702_9_gram30_right : Option (Grid 12) := box27702_9_gram30_rightRows.map Grid.ofRows
private theorem box27702_9_gram30_right_eq : splitChild? row27702Orientation.signs box27702_9_gram30_run0 0 0 1 11 (85553168844910) true = box27702_9_gram30_right := by decide +kernel

private def box27702_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram30_left.bind (run row27702Orientation.signs 4 0x549060b250b1b031))).map Grid.toRows)
private def box27702_9_gram31_run0 : Option (Grid 12) := box27702_9_gram31_run0Rows.map Grid.ofRows
private theorem box27702_9_gram31_run0_eq : (box27702_9_gram30_left.bind (run row27702Orientation.signs 4 0x549060b250b1b031)) = box27702_9_gram31_run0 := by decide +kernel

private theorem box27702_9_gram31_run : box27702_9_gram30_left.bind (run row27702Orientation.signs 4 0x549060b250b1b031) = box27702_9_gram31_run0 :=
  box27702_9_gram31_run0_eq

private def box27702_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram31_run0 0 0 3 11 (-142639715859535) false).map Grid.toRows)
private def box27702_9_gram31_left : Option (Grid 12) := box27702_9_gram31_leftRows.map Grid.ofRows
private theorem box27702_9_gram31_left_eq : splitChild? row27702Orientation.signs box27702_9_gram31_run0 0 0 3 11 (-142639715859535) false = box27702_9_gram31_left := by decide +kernel

private def box27702_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram31_run0 0 0 3 11 (-142639715859535) true).map Grid.toRows)
private def box27702_9_gram31_right : Option (Grid 12) := box27702_9_gram31_rightRows.map Grid.ofRows
private theorem box27702_9_gram31_right_eq : splitChild? row27702Orientation.signs box27702_9_gram31_run0 0 0 3 11 (-142639715859535) true = box27702_9_gram31_right := by decide +kernel

private def box27702_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram31_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_9_gram32_run0 : Option (Grid 12) := box27702_9_gram32_run0Rows.map Grid.ofRows
private theorem box27702_9_gram32_run0_eq : (box27702_9_gram31_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_9_gram32_run0 := by decide +kernel

private theorem box27702_9_gram32_run : box27702_9_gram31_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_9_gram32_run0 :=
  box27702_9_gram32_run0_eq

def box27702_9_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_9_gram32_checked : box27702_9_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram32_run (by decide +kernel)

private def box27702_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram31_right.bind (run row27702Orientation.signs 27 0x3250a4b852b665b350b1534152b0b490216061839083b06284b154b18031b49061b38493819390836083809186b963b998b391b3ba83))).map Grid.toRows)
private def box27702_9_gram33_run0 : Option (Grid 12) := box27702_9_gram33_run0Rows.map Grid.ofRows
private theorem box27702_9_gram33_run0_eq : (box27702_9_gram31_right.bind (run row27702Orientation.signs 27 0x3250a4b852b665b350b1534152b0b490216061839083b06284b154b18031b49061b38493819390836083809186b963b998b391b3ba83)) = box27702_9_gram33_run0 := by decide +kernel

private theorem box27702_9_gram33_run : box27702_9_gram31_right.bind (run row27702Orientation.signs 27 0x3250a4b852b665b350b1534152b0b490216061839083b06284b154b18031b49061b38493819390836083809186b963b998b391b3ba83) = box27702_9_gram33_run0 :=
  box27702_9_gram33_run0_eq

private def box27702_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram33_run0 0 0 1 11 (75180541847744) false).map Grid.toRows)
private def box27702_9_gram33_left : Option (Grid 12) := box27702_9_gram33_leftRows.map Grid.ofRows
private theorem box27702_9_gram33_left_eq : splitChild? row27702Orientation.signs box27702_9_gram33_run0 0 0 1 11 (75180541847744) false = box27702_9_gram33_left := by decide +kernel

private def box27702_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram33_run0 0 0 1 11 (75180541847744) true).map Grid.toRows)
private def box27702_9_gram33_right : Option (Grid 12) := box27702_9_gram33_rightRows.map Grid.ofRows
private theorem box27702_9_gram33_right_eq : splitChild? row27702Orientation.signs box27702_9_gram33_run0 0 0 1 11 (75180541847744) true = box27702_9_gram33_right := by decide +kernel

private def box27702_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram33_left.bind (run row27702Orientation.signs 6 0xb062b24042a7a263a65365b1))).map Grid.toRows)
private def box27702_9_gram34_run0 : Option (Grid 12) := box27702_9_gram34_run0Rows.map Grid.ofRows
private theorem box27702_9_gram34_run0_eq : (box27702_9_gram33_left.bind (run row27702Orientation.signs 6 0xb062b24042a7a263a65365b1)) = box27702_9_gram34_run0 := by decide +kernel

private theorem box27702_9_gram34_run : box27702_9_gram33_left.bind (run row27702Orientation.signs 6 0xb062b24042a7a263a65365b1) = box27702_9_gram34_run0 :=
  box27702_9_gram34_run0_eq

def box27702_9_gram34 : Tree 12 := .close 6 0xb062b24042a7a263a65365b1
private theorem box27702_9_gram34_checked : box27702_9_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram34_run (by decide +kernel)

private def box27702_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram33_right.bind (run row27702Orientation.signs 16 0x64206410421060b942a721b661b39083a263b0638063a65360b265b140b1b031))).map Grid.toRows)
private def box27702_9_gram35_run0 : Option (Grid 12) := box27702_9_gram35_run0Rows.map Grid.ofRows
private theorem box27702_9_gram35_run0_eq : (box27702_9_gram33_right.bind (run row27702Orientation.signs 16 0x64206410421060b942a721b661b39083a263b0638063a65360b265b140b1b031)) = box27702_9_gram35_run0 := by decide +kernel

private theorem box27702_9_gram35_run : box27702_9_gram33_right.bind (run row27702Orientation.signs 16 0x64206410421060b942a721b661b39083a263b0638063a65360b265b140b1b031) = box27702_9_gram35_run0 :=
  box27702_9_gram35_run0_eq

def box27702_9_gram35 : Tree 12 := .close 16 0x64206410421060b942a721b661b39083a263b0638063a65360b265b140b1b031
private theorem box27702_9_gram35_checked : box27702_9_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram35_run (by decide +kernel)

def box27702_9_gram33 : Tree 12 := .split 27 0x3250a4b852b665b350b1534152b0b490216061839083b06284b154b18031b49061b38493819390836083809186b963b998b391b3ba83 1 11 (75180541847744) box27702_9_gram34 box27702_9_gram35
private theorem box27702_9_gram33_checked : box27702_9_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram33_run box27702_9_gram33_left_eq box27702_9_gram33_right_eq box27702_9_gram34_checked box27702_9_gram35_checked

def box27702_9_gram31 : Tree 12 := .split 4 0x549060b250b1b031 3 11 (-142639715859535) box27702_9_gram32 box27702_9_gram33
private theorem box27702_9_gram31_checked : box27702_9_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram31_run box27702_9_gram31_left_eq box27702_9_gram31_right_eq box27702_9_gram32_checked box27702_9_gram33_checked

private def box27702_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram30_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_9_gram36_run0 : Option (Grid 12) := box27702_9_gram36_run0Rows.map Grid.ofRows
private theorem box27702_9_gram36_run0_eq : (box27702_9_gram30_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_9_gram36_run0 := by decide +kernel

private theorem box27702_9_gram36_run : box27702_9_gram30_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_9_gram36_run0 :=
  box27702_9_gram36_run0_eq

def box27702_9_gram36 : Tree 12 := .close 1 0xb031
private theorem box27702_9_gram36_checked : box27702_9_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram36_run (by decide +kernel)

def box27702_9_gram30 : Tree 12 := .split 3 0xa3b8a6b565b3 1 11 (85553168844910) box27702_9_gram31 box27702_9_gram36
private theorem box27702_9_gram30_checked : box27702_9_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram30_run box27702_9_gram30_left_eq box27702_9_gram30_right_eq box27702_9_gram31_checked box27702_9_gram36_checked

def box27702_9_gram28 : Tree 12 := .split 2 0x43b1b041 3 11 (-157769406405474) box27702_9_gram29 box27702_9_gram30
private theorem box27702_9_gram28_checked : box27702_9_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram28_run box27702_9_gram28_left_eq box27702_9_gram28_right_eq box27702_9_gram29_checked box27702_9_gram30_checked

def box27702_9_gram2 : Tree 12 := .split 1 0xba53 1 11 (64807914850578) box27702_9_gram3 box27702_9_gram28
theorem box27702_9_gram2_checked : box27702_9_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram2_run box27702_9_gram2_left_eq box27702_9_gram2_right_eq box27702_9_gram3_checked box27702_9_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
