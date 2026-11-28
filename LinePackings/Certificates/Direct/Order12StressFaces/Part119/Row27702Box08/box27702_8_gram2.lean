module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_8_gram2_run0 : Option (Grid 12) := box27702_8_gram2_run0Rows.map Grid.ofRows
private theorem box27702_8_gram2_run0_eq : (box27702_8_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_8_gram2_run0 := by decide +kernel

private theorem box27702_8_gram2_run : box27702_8_gram1_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_8_gram2_run0 :=
  box27702_8_gram2_run0_eq

private def box27702_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram2_run0 0 0 1 11 (64183298507282) false).map Grid.toRows)
private def box27702_8_gram2_left : Option (Grid 12) := box27702_8_gram2_leftRows.map Grid.ofRows
private theorem box27702_8_gram2_left_eq : splitChild? row27702Orientation.signs box27702_8_gram2_run0 0 0 1 11 (64183298507282) false = box27702_8_gram2_left := by decide +kernel

private def box27702_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram2_run0 0 0 1 11 (64183298507282) true).map Grid.toRows)
private def box27702_8_gram2_right : Option (Grid 12) := box27702_8_gram2_rightRows.map Grid.ofRows
private theorem box27702_8_gram2_right_eq : splitChild? row27702Orientation.signs box27702_8_gram2_run0 0 0 1 11 (64183298507282) true = box27702_8_gram2_right := by decide +kernel

private theorem box27702_8_gram3_run : box27702_8_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram2_left

private def box27702_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram2_left 0 0 3 11 (-167028356456645) false).map Grid.toRows)
private def box27702_8_gram3_left : Option (Grid 12) := box27702_8_gram3_leftRows.map Grid.ofRows
private theorem box27702_8_gram3_left_eq : splitChild? row27702Orientation.signs box27702_8_gram2_left 0 0 3 11 (-167028356456645) false = box27702_8_gram3_left := by decide +kernel

private def box27702_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram2_left 0 0 3 11 (-167028356456645) true).map Grid.toRows)
private def box27702_8_gram3_right : Option (Grid 12) := box27702_8_gram3_rightRows.map Grid.ofRows
private theorem box27702_8_gram3_right_eq : splitChild? row27702Orientation.signs box27702_8_gram2_left 0 0 3 11 (-167028356456645) true = box27702_8_gram3_right := by decide +kernel

private def box27702_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram3_left.bind (run row27702Orientation.signs 2 0xb3a8ba53))).map Grid.toRows)
private def box27702_8_gram4_run0 : Option (Grid 12) := box27702_8_gram4_run0Rows.map Grid.ofRows
private theorem box27702_8_gram4_run0_eq : (box27702_8_gram3_left.bind (run row27702Orientation.signs 2 0xb3a8ba53)) = box27702_8_gram4_run0 := by decide +kernel

private theorem box27702_8_gram4_run : box27702_8_gram3_left.bind (run row27702Orientation.signs 2 0xb3a8ba53) = box27702_8_gram4_run0 :=
  box27702_8_gram4_run0_eq

def box27702_8_gram4 : Tree 12 := .close 2 0xb3a8ba53
private theorem box27702_8_gram4_checked : box27702_8_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram4_run (by decide +kernel)

private def box27702_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram3_right.bind (run row27702Orientation.signs 6 0xa6b565b39863a95363b9a3b8))).map Grid.toRows)
private def box27702_8_gram5_run0 : Option (Grid 12) := box27702_8_gram5_run0Rows.map Grid.ofRows
private theorem box27702_8_gram5_run0_eq : (box27702_8_gram3_right.bind (run row27702Orientation.signs 6 0xa6b565b39863a95363b9a3b8)) = box27702_8_gram5_run0 := by decide +kernel

private theorem box27702_8_gram5_run : box27702_8_gram3_right.bind (run row27702Orientation.signs 6 0xa6b565b39863a95363b9a3b8) = box27702_8_gram5_run0 :=
  box27702_8_gram5_run0_eq

private def box27702_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram5_run0 0 0 1 11 (43207166452687) false).map Grid.toRows)
private def box27702_8_gram5_left : Option (Grid 12) := box27702_8_gram5_leftRows.map Grid.ofRows
private theorem box27702_8_gram5_left_eq : splitChild? row27702Orientation.signs box27702_8_gram5_run0 0 0 1 11 (43207166452687) false = box27702_8_gram5_left := by decide +kernel

private def box27702_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram5_run0 0 0 1 11 (43207166452687) true).map Grid.toRows)
private def box27702_8_gram5_right : Option (Grid 12) := box27702_8_gram5_rightRows.map Grid.ofRows
private theorem box27702_8_gram5_right_eq : splitChild? row27702Orientation.signs box27702_8_gram5_run0 0 0 1 11 (43207166452687) true = box27702_8_gram5_right := by decide +kernel

private theorem box27702_8_gram6_run : box27702_8_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram5_left

private def box27702_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram5_left 0 0 3 11 (-146986131534513) false).map Grid.toRows)
private def box27702_8_gram6_left : Option (Grid 12) := box27702_8_gram6_leftRows.map Grid.ofRows
private theorem box27702_8_gram6_left_eq : splitChild? row27702Orientation.signs box27702_8_gram5_left 0 0 3 11 (-146986131534513) false = box27702_8_gram6_left := by decide +kernel

private def box27702_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram5_left 0 0 3 11 (-146986131534513) true).map Grid.toRows)
private def box27702_8_gram6_right : Option (Grid 12) := box27702_8_gram6_rightRows.map Grid.ofRows
private theorem box27702_8_gram6_right_eq : splitChild? row27702Orientation.signs box27702_8_gram5_left 0 0 3 11 (-146986131534513) true = box27702_8_gram6_right := by decide +kernel

private def box27702_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1b062608380b1b062608386b9a3b88093ba83986363b9a3b898b3ba83ba53b031))).map Grid.toRows)
private def box27702_8_gram7_run0 : Option (Grid 12) := box27702_8_gram7_run0Rows.map Grid.ofRows
private theorem box27702_8_gram7_run0_eq : (box27702_8_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1b062608380b1b062608386b9a3b88093ba83986363b9a3b898b3ba83ba53b031)) = box27702_8_gram7_run0 := by decide +kernel

private theorem box27702_8_gram7_run : box27702_8_gram6_left.bind (run row27702Orientation.signs 19 0xb062608380b1b062608380b1b062608386b9a3b88093ba83986363b9a3b898b3ba83ba53b031) = box27702_8_gram7_run0 :=
  box27702_8_gram7_run0_eq

private def box27702_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram7_run0 0 0 1 11 (32719100425389) false).map Grid.toRows)
private def box27702_8_gram7_left : Option (Grid 12) := box27702_8_gram7_leftRows.map Grid.ofRows
private theorem box27702_8_gram7_left_eq : splitChild? row27702Orientation.signs box27702_8_gram7_run0 0 0 1 11 (32719100425389) false = box27702_8_gram7_left := by decide +kernel

private def box27702_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram7_run0 0 0 1 11 (32719100425389) true).map Grid.toRows)
private def box27702_8_gram7_right : Option (Grid 12) := box27702_8_gram7_rightRows.map Grid.ofRows
private theorem box27702_8_gram7_right_eq : splitChild? row27702Orientation.signs box27702_8_gram7_run0 0 0 1 11 (32719100425389) true = box27702_8_gram7_right := by decide +kernel

private def box27702_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram7_left.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031))).map Grid.toRows)
private def box27702_8_gram8_run0 : Option (Grid 12) := box27702_8_gram8_run0Rows.map Grid.ofRows
private theorem box27702_8_gram8_run0_eq : (box27702_8_gram7_left.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031)) = box27702_8_gram8_run0 := by decide +kernel

private theorem box27702_8_gram8_run : box27702_8_gram7_left.bind (run row27702Orientation.signs 7 0x321091b021b0b062608380b1b031) = box27702_8_gram8_run0 :=
  box27702_8_gram8_run0_eq

private def box27702_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram8_run0 0 0 3 11 (-157007243995579) false).map Grid.toRows)
private def box27702_8_gram8_left : Option (Grid 12) := box27702_8_gram8_leftRows.map Grid.ofRows
private theorem box27702_8_gram8_left_eq : splitChild? row27702Orientation.signs box27702_8_gram8_run0 0 0 3 11 (-157007243995579) false = box27702_8_gram8_left := by decide +kernel

private def box27702_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram8_run0 0 0 3 11 (-157007243995579) true).map Grid.toRows)
private def box27702_8_gram8_right : Option (Grid 12) := box27702_8_gram8_rightRows.map Grid.ofRows
private theorem box27702_8_gram8_right_eq : splitChild? row27702Orientation.signs box27702_8_gram8_run0 0 0 3 11 (-157007243995579) true = box27702_8_gram8_right := by decide +kernel

private def box27702_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram8_left.bind (run row27702Orientation.signs 24 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a3b821b6a6b598b3a6b365b361b3ba8360b243b1b031))).map Grid.toRows)
private def box27702_8_gram9_run0 : Option (Grid 12) := box27702_8_gram9_run0Rows.map Grid.ofRows
private theorem box27702_8_gram9_run0_eq : (box27702_8_gram8_left.bind (run row27702Orientation.signs 24 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a3b821b6a6b598b3a6b365b361b3ba8360b243b1b031)) = box27702_8_gram9_run0 := by decide +kernel

private theorem box27702_8_gram9_run : box27702_8_gram8_left.bind (run row27702Orientation.signs 24 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a3b821b6a6b598b3a6b365b361b3ba8360b243b1b031) = box27702_8_gram9_run0 :=
  box27702_8_gram9_run0_eq

def box27702_8_gram9 : Tree 12 := .close 24 0x42a7a274a493a983a26342b1b26161b021b0b490b260321063b9a3b821b6a6b598b3a6b365b361b3ba8360b243b1b031
private theorem box27702_8_gram9_checked : box27702_8_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram9_run (by decide +kernel)

private def box27702_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram8_right.bind (run row27702Orientation.signs 16 0xb42042a7a493a983a26343b1b26121b063b961b9a3b8a6b391b361b340b1b031))).map Grid.toRows)
private def box27702_8_gram10_run0 : Option (Grid 12) := box27702_8_gram10_run0Rows.map Grid.ofRows
private theorem box27702_8_gram10_run0_eq : (box27702_8_gram8_right.bind (run row27702Orientation.signs 16 0xb42042a7a493a983a26343b1b26121b063b961b9a3b8a6b391b361b340b1b031)) = box27702_8_gram10_run0 := by decide +kernel

private theorem box27702_8_gram10_run : box27702_8_gram8_right.bind (run row27702Orientation.signs 16 0xb42042a7a493a983a26343b1b26121b063b961b9a3b8a6b391b361b340b1b031) = box27702_8_gram10_run0 :=
  box27702_8_gram10_run0_eq

def box27702_8_gram10 : Tree 12 := .close 16 0xb42042a7a493a983a26343b1b26121b063b961b9a3b8a6b391b361b340b1b031
private theorem box27702_8_gram10_checked : box27702_8_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram10_run (by decide +kernel)

def box27702_8_gram8 : Tree 12 := .split 7 0x321091b021b0b062608380b1b031 3 11 (-157007243995579) box27702_8_gram9 box27702_8_gram10
private theorem box27702_8_gram8_checked : box27702_8_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram8_run box27702_8_gram8_left_eq box27702_8_gram8_right_eq box27702_8_gram9_checked box27702_8_gram10_checked

private def box27702_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram7_right.bind (run row27702Orientation.signs 10 0x321021606183b06261b3608360b243b180b1b031))).map Grid.toRows)
private def box27702_8_gram11_run0 : Option (Grid 12) := box27702_8_gram11_run0Rows.map Grid.ofRows
private theorem box27702_8_gram11_run0_eq : (box27702_8_gram7_right.bind (run row27702Orientation.signs 10 0x321021606183b06261b3608360b243b180b1b031)) = box27702_8_gram11_run0 := by decide +kernel

private theorem box27702_8_gram11_run : box27702_8_gram7_right.bind (run row27702Orientation.signs 10 0x321021606183b06261b3608360b243b180b1b031) = box27702_8_gram11_run0 :=
  box27702_8_gram11_run0_eq

private def box27702_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram11_run0 0 0 3 11 (-157007243995579) false).map Grid.toRows)
private def box27702_8_gram11_left : Option (Grid 12) := box27702_8_gram11_leftRows.map Grid.ofRows
private theorem box27702_8_gram11_left_eq : splitChild? row27702Orientation.signs box27702_8_gram11_run0 0 0 3 11 (-157007243995579) false = box27702_8_gram11_left := by decide +kernel

private def box27702_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram11_run0 0 0 3 11 (-157007243995579) true).map Grid.toRows)
private def box27702_8_gram11_right : Option (Grid 12) := box27702_8_gram11_rightRows.map Grid.ofRows
private theorem box27702_8_gram11_right_eq : splitChild? row27702Orientation.signs box27702_8_gram11_run0 0 0 3 11 (-157007243995579) true = box27702_8_gram11_right := by decide +kernel

private def box27702_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031))).map Grid.toRows)
private def box27702_8_gram12_run0 : Option (Grid 12) := box27702_8_gram12_run0Rows.map Grid.ofRows
private theorem box27702_8_gram12_run0_eq : (box27702_8_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031)) = box27702_8_gram12_run0 := by decide +kernel

private theorem box27702_8_gram12_run : box27702_8_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031) = box27702_8_gram12_run0 :=
  box27702_8_gram12_run0_eq

def box27702_8_gram12 : Tree 12 := .close 5 0xb062b21021b661b3b031
private theorem box27702_8_gram12_checked : box27702_8_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram12_run (by decide +kernel)

private def box27702_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram11_right.bind (run row27702Orientation.signs 8 0xb062b24042a7a493a983a26363b9a6b3))).map Grid.toRows)
private def box27702_8_gram13_run0 : Option (Grid 12) := box27702_8_gram13_run0Rows.map Grid.ofRows
private theorem box27702_8_gram13_run0_eq : (box27702_8_gram11_right.bind (run row27702Orientation.signs 8 0xb062b24042a7a493a983a26363b9a6b3)) = box27702_8_gram13_run0 := by decide +kernel

private theorem box27702_8_gram13_run : box27702_8_gram11_right.bind (run row27702Orientation.signs 8 0xb062b24042a7a493a983a26363b9a6b3) = box27702_8_gram13_run0 :=
  box27702_8_gram13_run0_eq

def box27702_8_gram13 : Tree 12 := .close 8 0xb062b24042a7a493a983a26363b9a6b3
private theorem box27702_8_gram13_checked : box27702_8_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram13_run (by decide +kernel)

def box27702_8_gram11 : Tree 12 := .split 10 0x321021606183b06261b3608360b243b180b1b031 3 11 (-157007243995579) box27702_8_gram12 box27702_8_gram13
private theorem box27702_8_gram11_checked : box27702_8_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram11_run box27702_8_gram11_left_eq box27702_8_gram11_right_eq box27702_8_gram12_checked box27702_8_gram13_checked

def box27702_8_gram7 : Tree 12 := .split 19 0xb062608380b1b062608380b1b062608386b9a3b88093ba83986363b9a3b898b3ba83ba53b031 1 11 (32719100425389) box27702_8_gram8 box27702_8_gram11
private theorem box27702_8_gram7_checked : box27702_8_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram7_run box27702_8_gram7_left_eq box27702_8_gram7_right_eq box27702_8_gram8_checked box27702_8_gram11_checked

private def box27702_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram6_right.bind (run row27702Orientation.signs 10 0x82a3b08365b361b38093a98363b991b898b3ba83))).map Grid.toRows)
private def box27702_8_gram14_run0 : Option (Grid 12) := box27702_8_gram14_run0Rows.map Grid.ofRows
private theorem box27702_8_gram14_run0_eq : (box27702_8_gram6_right.bind (run row27702Orientation.signs 10 0x82a3b08365b361b38093a98363b991b898b3ba83)) = box27702_8_gram14_run0 := by decide +kernel

private theorem box27702_8_gram14_run : box27702_8_gram6_right.bind (run row27702Orientation.signs 10 0x82a3b08365b361b38093a98363b991b898b3ba83) = box27702_8_gram14_run0 :=
  box27702_8_gram14_run0_eq

private def box27702_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram14_run0 0 0 1 11 (32719100425389) false).map Grid.toRows)
private def box27702_8_gram14_left : Option (Grid 12) := box27702_8_gram14_leftRows.map Grid.ofRows
private theorem box27702_8_gram14_left_eq : splitChild? row27702Orientation.signs box27702_8_gram14_run0 0 0 1 11 (32719100425389) false = box27702_8_gram14_left := by decide +kernel

private def box27702_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram14_run0 0 0 1 11 (32719100425389) true).map Grid.toRows)
private def box27702_8_gram14_right : Option (Grid 12) := box27702_8_gram14_rightRows.map Grid.ofRows
private theorem box27702_8_gram14_right_eq : splitChild? row27702Orientation.signs box27702_8_gram14_run0 0 0 1 11 (32719100425389) true = box27702_8_gram14_right := by decide +kernel

private def box27702_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram14_left.bind (run row27702Orientation.signs 32 0xa274a493a28343b2a972a472974243b182b142b192419231b42121b0321032b942a792b6a274a28382b142b132b1b26121b0a490321061b38193a08380b1b26121b061b9a09591b381b350b140b1b031))).map Grid.toRows)
private def box27702_8_gram15_run0 : Option (Grid 12) := box27702_8_gram15_run0Rows.map Grid.ofRows
private theorem box27702_8_gram15_run0_eq : (box27702_8_gram14_left.bind (run row27702Orientation.signs 32 0xa274a493a28343b2a972a472974243b182b142b192419231b42121b0321032b942a792b6a274a28382b142b132b1b26121b0a490321061b38193a08380b1b26121b061b9a09591b381b350b140b1b031)) = box27702_8_gram15_run0 := by decide +kernel

private def box27702_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram15_run0.bind (run row27702Orientation.signs 8 0xa274a493a28343b2a972a472974243b1))).map Grid.toRows)
private def box27702_8_gram15_run32 : Option (Grid 12) := box27702_8_gram15_run32Rows.map Grid.ofRows
private theorem box27702_8_gram15_run32_eq : (box27702_8_gram15_run0.bind (run row27702Orientation.signs 8 0xa274a493a28343b2a972a472974243b1)) = box27702_8_gram15_run32 := by decide +kernel

private theorem box27702_8_gram15_run : box27702_8_gram14_left.bind (run row27702Orientation.signs 40 0xa274a493a28343b2a972a472974243b182b142b192419231b42121b0321032b942a792b6a274a28382b142b132b1b26121b0a490321061b38193a08380b1b26121b061b9a09591b381b350b140b1b031) = box27702_8_gram15_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xa274a493a28343b2a972a472974243b182b142b192419231b42121b0321032b942a792b6a274a28382b142b132b1b26121b0a490321061b38193a08380b1b26121b061b9a09591b381b350b140b1b031 box27702_8_gram15_run0_eq (box27702_8_gram15_run32_eq)

def box27702_8_gram15 : Tree 12 := .close 40 0xa274a493a28343b2a972a472974243b182b142b192419231b42121b0321032b942a792b6a274a28382b142b132b1b26121b0a490321061b38193a08380b1b26121b061b9a09591b381b350b140b1b031
private theorem box27702_8_gram15_checked : box27702_8_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram15_run (by decide +kernel)

private def box27702_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram14_right.bind (run row27702Orientation.signs 32 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a792b6b263a25352b142b121b05230321032b992b6b26321b0321032b992b6b26152b021b0b26121b06193b26161b991b391b021b061b3a49343b150b140b1b031))).map Grid.toRows)
private def box27702_8_gram16_run0 : Option (Grid 12) := box27702_8_gram16_run0Rows.map Grid.ofRows
private theorem box27702_8_gram16_run0_eq : (box27702_8_gram14_right.bind (run row27702Orientation.signs 32 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a792b6b263a25352b142b121b05230321032b992b6b26321b0321032b992b6b26152b021b0b26121b06193b26161b991b391b021b061b3a49343b150b140b1b031)) = box27702_8_gram16_run0 := by decide +kernel

private def box27702_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram16_run0.bind (run row27702Orientation.signs 32 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a7))).map Grid.toRows)
private def box27702_8_gram16_run32 : Option (Grid 12) := box27702_8_gram16_run32Rows.map Grid.ofRows
private theorem box27702_8_gram16_run32_eq : (box27702_8_gram16_run0.bind (run row27702Orientation.signs 32 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a7)) = box27702_8_gram16_run32 := by decide +kernel

private def box27702_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram16_run32.bind (run row27702Orientation.signs 2 0xb42121b0))).map Grid.toRows)
private def box27702_8_gram16_run64 : Option (Grid 12) := box27702_8_gram16_run64Rows.map Grid.ofRows
private theorem box27702_8_gram16_run64_eq : (box27702_8_gram16_run32.bind (run row27702Orientation.signs 2 0xb42121b0)) = box27702_8_gram16_run64 := by decide +kernel

private theorem box27702_8_gram16_run : box27702_8_gram14_right.bind (run row27702Orientation.signs 66 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a792b6b263a25352b142b121b05230321032b992b6b26321b0321032b992b6b26152b021b0b26121b06193b26161b991b391b021b061b3a49343b150b140b1b031) = box27702_8_gram16_run64 :=
  run_from_eq row27702Orientation.signs 32 34 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a792b6b263a25352b142b121b05230321032b992b6b26321b0321032b992b6b26152b021b0b26121b06193b26161b991b391b021b061b3a49343b150b140b1b031 box27702_8_gram16_run0_eq (run_from_eq row27702Orientation.signs 32 2 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a7 box27702_8_gram16_run32_eq (box27702_8_gram16_run64_eq))

def box27702_8_gram16 : Tree 12 := .close 66 0xb42121b0b24042a7a2b552a3a493ba63a963b263a6325230321032b992b6a274b263a653a47242b121b0321032b942a792b6a274b263a253a47221b05230321032b942a792b6b263a25352b142b121b05230321032b992b6b26321b0321032b992b6b26152b021b0b26121b06193b26161b991b391b021b061b3a49343b150b140b1b031
private theorem box27702_8_gram16_checked : box27702_8_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram16_run (by decide +kernel)

def box27702_8_gram14 : Tree 12 := .split 10 0x82a3b08365b361b38093a98363b991b898b3ba83 1 11 (32719100425389) box27702_8_gram15 box27702_8_gram16
private theorem box27702_8_gram14_checked : box27702_8_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram14_run box27702_8_gram14_left_eq box27702_8_gram14_right_eq box27702_8_gram15_checked box27702_8_gram16_checked

def box27702_8_gram6 : Tree 12 := .split 0 0x0 3 11 (-146986131534513) box27702_8_gram7 box27702_8_gram14
private theorem box27702_8_gram6_checked : box27702_8_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram6_run box27702_8_gram6_left_eq box27702_8_gram6_right_eq box27702_8_gram7_checked box27702_8_gram14_checked

private theorem box27702_8_gram17_run : box27702_8_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram5_right

private def box27702_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram5_right 0 0 3 11 (-146986131534513) false).map Grid.toRows)
private def box27702_8_gram17_left : Option (Grid 12) := box27702_8_gram17_leftRows.map Grid.ofRows
private theorem box27702_8_gram17_left_eq : splitChild? row27702Orientation.signs box27702_8_gram5_right 0 0 3 11 (-146986131534513) false = box27702_8_gram17_left := by decide +kernel

private def box27702_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram5_right 0 0 3 11 (-146986131534513) true).map Grid.toRows)
private def box27702_8_gram17_right : Option (Grid 12) := box27702_8_gram17_rightRows.map Grid.ofRows
private theorem box27702_8_gram17_right_eq : splitChild? row27702Orientation.signs box27702_8_gram5_right 0 0 3 11 (-146986131534513) true = box27702_8_gram17_right := by decide +kernel

private def box27702_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram17_left.bind (run row27702Orientation.signs 32 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2b06250b152b0b2606083a65360b2b06250b1b261216086b9a3b852b665b361b3ba836183b0836083986380914031914086b963b998b391b3ba5360b243b1b031))).map Grid.toRows)
private def box27702_8_gram18_run0 : Option (Grid 12) := box27702_8_gram18_run0Rows.map Grid.ofRows
private theorem box27702_8_gram18_run0_eq : (box27702_8_gram17_left.bind (run row27702Orientation.signs 32 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2b06250b152b0b2606083a65360b2b06250b1b261216086b9a3b852b665b361b3ba836183b0836083986380914031914086b963b998b391b3ba5360b243b1b031)) = box27702_8_gram18_run0 := by decide +kernel

private def box27702_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram18_run0.bind (run row27702Orientation.signs 19 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2))).map Grid.toRows)
private def box27702_8_gram18_run32 : Option (Grid 12) := box27702_8_gram18_run32Rows.map Grid.ofRows
private theorem box27702_8_gram18_run32_eq : (box27702_8_gram18_run0.bind (run row27702Orientation.signs 19 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2)) = box27702_8_gram18_run32 := by decide +kernel

private theorem box27702_8_gram18_run : box27702_8_gram17_left.bind (run row27702Orientation.signs 51 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2b06250b152b0b2606083a65360b2b06250b1b261216086b9a3b852b665b361b3ba836183b0836083986380914031914086b963b998b391b3ba5360b243b1b031) = box27702_8_gram18_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2b06250b152b0b2606083a65360b2b06250b1b261216086b9a3b852b665b361b3ba836183b0836083986380914031914086b963b998b391b3ba5360b243b1b031 box27702_8_gram18_run0_eq (box27702_8_gram18_run32_eq)

def box27702_8_gram18 : Tree 12 := .close 51 0xb26121b02160b2406140642042a7a26360b242b0b490b2603250a6b350b3a493ba83a98360b2b06250b152b0b2606083a65360b2b06250b1b261216086b9a3b852b665b361b3ba836183b0836083986380914031914086b963b998b391b3ba5360b243b1b031
private theorem box27702_8_gram18_checked : box27702_8_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram18_run (by decide +kernel)

private def box27702_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram17_right.bind (run row27702Orientation.signs 6 0xb083809186b963b998b391b3))).map Grid.toRows)
private def box27702_8_gram19_run0 : Option (Grid 12) := box27702_8_gram19_run0Rows.map Grid.ofRows
private theorem box27702_8_gram19_run0_eq : (box27702_8_gram17_right.bind (run row27702Orientation.signs 6 0xb083809186b963b998b391b3)) = box27702_8_gram19_run0 := by decide +kernel

private theorem box27702_8_gram19_run : box27702_8_gram17_right.bind (run row27702Orientation.signs 6 0xb083809186b963b998b391b3) = box27702_8_gram19_run0 :=
  box27702_8_gram19_run0_eq

private def box27702_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram19_run0 0 0 1 11 (53695232479984) false).map Grid.toRows)
private def box27702_8_gram19_left : Option (Grid 12) := box27702_8_gram19_leftRows.map Grid.ofRows
private theorem box27702_8_gram19_left_eq : splitChild? row27702Orientation.signs box27702_8_gram19_run0 0 0 1 11 (53695232479984) false = box27702_8_gram19_left := by decide +kernel

private def box27702_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram19_run0 0 0 1 11 (53695232479984) true).map Grid.toRows)
private def box27702_8_gram19_right : Option (Grid 12) := box27702_8_gram19_rightRows.map Grid.ofRows
private theorem box27702_8_gram19_right_eq : splitChild? row27702Orientation.signs box27702_8_gram19_run0 0 0 1 11 (53695232479984) true = box27702_8_gram19_right := by decide +kernel

private theorem box27702_8_gram20_run : box27702_8_gram19_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram19_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram19_left

private def box27702_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram19_left 0 0 3 11 (-136965019073447) false).map Grid.toRows)
private def box27702_8_gram20_left : Option (Grid 12) := box27702_8_gram20_leftRows.map Grid.ofRows
private theorem box27702_8_gram20_left_eq : splitChild? row27702Orientation.signs box27702_8_gram19_left 0 0 3 11 (-136965019073447) false = box27702_8_gram20_left := by decide +kernel

private def box27702_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram19_left 0 0 3 11 (-136965019073447) true).map Grid.toRows)
private def box27702_8_gram20_right : Option (Grid 12) := box27702_8_gram20_rightRows.map Grid.ofRows
private theorem box27702_8_gram20_right_eq : splitChild? row27702Orientation.signs box27702_8_gram19_left 0 0 3 11 (-136965019073447) true = box27702_8_gram20_right := by decide +kernel

private def box27702_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram20_left.bind (run row27702Orientation.signs 30 0xb062b24042a7a263325052b0b06250b1b261b031216052b6a6b365b361b3a493ba83a9836183b083608380b1809186b963b9a3b898b3ba5343b1b031))).map Grid.toRows)
private def box27702_8_gram21_run0 : Option (Grid 12) := box27702_8_gram21_run0Rows.map Grid.ofRows
private theorem box27702_8_gram21_run0_eq : (box27702_8_gram20_left.bind (run row27702Orientation.signs 30 0xb062b24042a7a263325052b0b06250b1b261b031216052b6a6b365b361b3a493ba83a9836183b083608380b1809186b963b9a3b898b3ba5343b1b031)) = box27702_8_gram21_run0 := by decide +kernel

private theorem box27702_8_gram21_run : box27702_8_gram20_left.bind (run row27702Orientation.signs 30 0xb062b24042a7a263325052b0b06250b1b261b031216052b6a6b365b361b3a493ba83a9836183b083608380b1809186b963b9a3b898b3ba5343b1b031) = box27702_8_gram21_run0 :=
  box27702_8_gram21_run0_eq

def box27702_8_gram21 : Tree 12 := .close 30 0xb062b24042a7a263325052b0b06250b1b261b031216052b6a6b365b361b3a493ba83a9836183b083608380b1809186b963b9a3b898b3ba5343b1b031
private theorem box27702_8_gram21_checked : box27702_8_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram21_run (by decide +kernel)

private def box27702_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram20_right.bind (run row27702Orientation.signs 29 0xb42042a7a263a65365b1a2b1b26121b0321061b965b391b361b3a493a983b261403121b063b961b9a1b891b8a1b598b391b381b361b343b1b031))).map Grid.toRows)
private def box27702_8_gram22_run0 : Option (Grid 12) := box27702_8_gram22_run0Rows.map Grid.ofRows
private theorem box27702_8_gram22_run0_eq : (box27702_8_gram20_right.bind (run row27702Orientation.signs 29 0xb42042a7a263a65365b1a2b1b26121b0321061b965b391b361b3a493a983b261403121b063b961b9a1b891b8a1b598b391b381b361b343b1b031)) = box27702_8_gram22_run0 := by decide +kernel

private theorem box27702_8_gram22_run : box27702_8_gram20_right.bind (run row27702Orientation.signs 29 0xb42042a7a263a65365b1a2b1b26121b0321061b965b391b361b3a493a983b261403121b063b961b9a1b891b8a1b598b391b381b361b343b1b031) = box27702_8_gram22_run0 :=
  box27702_8_gram22_run0_eq

def box27702_8_gram22 : Tree 12 := .close 29 0xb42042a7a263a65365b1a2b1b26121b0321061b965b391b361b3a493a983b261403121b063b961b9a1b891b8a1b598b391b381b361b343b1b031
private theorem box27702_8_gram22_checked : box27702_8_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram22_run (by decide +kernel)

def box27702_8_gram20 : Tree 12 := .split 0 0x0 3 11 (-136965019073447) box27702_8_gram21 box27702_8_gram22
private theorem box27702_8_gram20_checked : box27702_8_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram20_run box27702_8_gram20_left_eq box27702_8_gram20_right_eq box27702_8_gram21_checked box27702_8_gram22_checked

private def box27702_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram19_right.bind (run row27702Orientation.signs 11 0xb062608380b15490b083809191b343b150b1b041b031))).map Grid.toRows)
private def box27702_8_gram23_run0 : Option (Grid 12) := box27702_8_gram23_run0Rows.map Grid.ofRows
private theorem box27702_8_gram23_run0_eq : (box27702_8_gram19_right.bind (run row27702Orientation.signs 11 0xb062608380b15490b083809191b343b150b1b041b031)) = box27702_8_gram23_run0 := by decide +kernel

private theorem box27702_8_gram23_run : box27702_8_gram19_right.bind (run row27702Orientation.signs 11 0xb062608380b15490b083809191b343b150b1b041b031) = box27702_8_gram23_run0 :=
  box27702_8_gram23_run0_eq

private def box27702_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram23_run0 0 0 3 11 (-136965019073447) false).map Grid.toRows)
private def box27702_8_gram23_left : Option (Grid 12) := box27702_8_gram23_leftRows.map Grid.ofRows
private theorem box27702_8_gram23_left_eq : splitChild? row27702Orientation.signs box27702_8_gram23_run0 0 0 3 11 (-136965019073447) false = box27702_8_gram23_left := by decide +kernel

private def box27702_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram23_run0 0 0 3 11 (-136965019073447) true).map Grid.toRows)
private def box27702_8_gram23_right : Option (Grid 12) := box27702_8_gram23_rightRows.map Grid.ofRows
private theorem box27702_8_gram23_right_eq : splitChild? row27702Orientation.signs box27702_8_gram23_run0 0 0 3 11 (-136965019073447) true = box27702_8_gram23_right := by decide +kernel

private def box27702_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram23_left.bind (run row27702Orientation.signs 18 0xb062b24042a7a493a9836083a263321086b963b9a3b821b698b3a6b361b3ba83ba53b031))).map Grid.toRows)
private def box27702_8_gram24_run0 : Option (Grid 12) := box27702_8_gram24_run0Rows.map Grid.ofRows
private theorem box27702_8_gram24_run0_eq : (box27702_8_gram23_left.bind (run row27702Orientation.signs 18 0xb062b24042a7a493a9836083a263321086b963b9a3b821b698b3a6b361b3ba83ba53b031)) = box27702_8_gram24_run0 := by decide +kernel

private theorem box27702_8_gram24_run : box27702_8_gram23_left.bind (run row27702Orientation.signs 18 0xb062b24042a7a493a9836083a263321086b963b9a3b821b698b3a6b361b3ba83ba53b031) = box27702_8_gram24_run0 :=
  box27702_8_gram24_run0_eq

def box27702_8_gram24 : Tree 12 := .close 18 0xb062b24042a7a493a9836083a263321086b963b9a3b821b698b3a6b361b3ba83ba53b031
private theorem box27702_8_gram24_checked : box27702_8_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram24_run (by decide +kernel)

private def box27702_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram23_right.bind (run row27702Orientation.signs 32 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1b26121b080b3a653b062b26152b0216052b665b390836083ba53534180b36183b06284b154b1b49061b3849381939083608386b963b998b391b380b380b1b031))).map Grid.toRows)
private def box27702_8_gram25_run0 : Option (Grid 12) := box27702_8_gram25_run0Rows.map Grid.ofRows
private theorem box27702_8_gram25_run0_eq : (box27702_8_gram23_right.bind (run row27702Orientation.signs 32 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1b26121b080b3a653b062b26152b0216052b665b390836083ba53534180b36183b06284b154b1b49061b3849381939083608386b963b998b391b380b380b1b031)) = box27702_8_gram25_run0 := by decide +kernel

private def box27702_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram25_run0.bind (run row27702Orientation.signs 31 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1))).map Grid.toRows)
private def box27702_8_gram25_run32 : Option (Grid 12) := box27702_8_gram25_run32Rows.map Grid.ofRows
private theorem box27702_8_gram25_run32_eq : (box27702_8_gram25_run0.bind (run row27702Orientation.signs 31 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1)) = box27702_8_gram25_run32 := by decide +kernel

private theorem box27702_8_gram25_run : box27702_8_gram23_right.bind (run row27702Orientation.signs 63 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1b26121b080b3a653b062b26152b0216052b665b390836083ba53534180b36183b06284b154b1b49061b3849381939083608386b963b998b391b380b380b1b031) = box27702_8_gram25_run32 :=
  run_from_eq row27702Orientation.signs 32 31 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1b26121b080b3a653b062b26152b0216052b665b390836083ba53534180b36183b06284b154b1b49061b3849381939083608386b963b998b391b380b380b1b031 box27702_8_gram25_run0_eq (box27702_8_gram25_run32_eq)

def box27702_8_gram25 : Tree 12 := .close 63 0xb04242b140b1b26121b0b2406140b420642042a7a263a253b062b26142b021b03210a4b860835263b26152b021b0b49080b3b062b26121b03250608350b1b26121b080b3a653b062b26152b0216052b665b390836083ba53534180b36183b06284b154b1b49061b3849381939083608386b963b998b391b380b380b1b031
private theorem box27702_8_gram25_checked : box27702_8_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram25_run (by decide +kernel)

def box27702_8_gram23 : Tree 12 := .split 11 0xb062608380b15490b083809191b343b150b1b041b031 3 11 (-136965019073447) box27702_8_gram24 box27702_8_gram25
private theorem box27702_8_gram23_checked : box27702_8_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram23_run box27702_8_gram23_left_eq box27702_8_gram23_right_eq box27702_8_gram24_checked box27702_8_gram25_checked

def box27702_8_gram19 : Tree 12 := .split 6 0xb083809186b963b998b391b3 1 11 (53695232479984) box27702_8_gram20 box27702_8_gram23
private theorem box27702_8_gram19_checked : box27702_8_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram19_run box27702_8_gram19_left_eq box27702_8_gram19_right_eq box27702_8_gram20_checked box27702_8_gram23_checked

def box27702_8_gram17 : Tree 12 := .split 0 0x0 3 11 (-146986131534513) box27702_8_gram18 box27702_8_gram19
private theorem box27702_8_gram17_checked : box27702_8_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram17_run box27702_8_gram17_left_eq box27702_8_gram17_right_eq box27702_8_gram18_checked box27702_8_gram19_checked

def box27702_8_gram5 : Tree 12 := .split 6 0xa6b565b39863a95363b9a3b8 1 11 (43207166452687) box27702_8_gram6 box27702_8_gram17
private theorem box27702_8_gram5_checked : box27702_8_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram5_run box27702_8_gram5_left_eq box27702_8_gram5_right_eq box27702_8_gram6_checked box27702_8_gram17_checked

def box27702_8_gram3 : Tree 12 := .split 0 0x0 3 11 (-167028356456645) box27702_8_gram4 box27702_8_gram5
private theorem box27702_8_gram3_checked : box27702_8_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram3_run box27702_8_gram3_left_eq box27702_8_gram3_right_eq box27702_8_gram4_checked box27702_8_gram5_checked

private def box27702_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041))).map Grid.toRows)
private def box27702_8_gram26_run0 : Option (Grid 12) := box27702_8_gram26_run0Rows.map Grid.ofRows
private theorem box27702_8_gram26_run0_eq : (box27702_8_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041)) = box27702_8_gram26_run0 := by decide +kernel

private theorem box27702_8_gram26_run : box27702_8_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041) = box27702_8_gram26_run0 :=
  box27702_8_gram26_run0_eq

private def box27702_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram26_run0 0 0 3 11 (-158164569828313) false).map Grid.toRows)
private def box27702_8_gram26_left : Option (Grid 12) := box27702_8_gram26_leftRows.map Grid.ofRows
private theorem box27702_8_gram26_left_eq : splitChild? row27702Orientation.signs box27702_8_gram26_run0 0 0 3 11 (-158164569828313) false = box27702_8_gram26_left := by decide +kernel

private def box27702_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram26_run0 0 0 3 11 (-158164569828313) true).map Grid.toRows)
private def box27702_8_gram26_right : Option (Grid 12) := box27702_8_gram26_rightRows.map Grid.ofRows
private theorem box27702_8_gram26_right_eq : splitChild? row27702Orientation.signs box27702_8_gram26_run0 0 0 3 11 (-158164569828313) true = box27702_8_gram26_right := by decide +kernel

private def box27702_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram26_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_8_gram27_run0 : Option (Grid 12) := box27702_8_gram27_run0Rows.map Grid.ofRows
private theorem box27702_8_gram27_run0_eq : (box27702_8_gram26_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_8_gram27_run0 := by decide +kernel

private theorem box27702_8_gram27_run : box27702_8_gram26_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_8_gram27_run0 :=
  box27702_8_gram27_run0_eq

def box27702_8_gram27 : Tree 12 := .close 1 0xb031
private theorem box27702_8_gram27_checked : box27702_8_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram27_run (by decide +kernel)

private def box27702_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram26_right.bind (run row27702Orientation.signs 2 0xa6b565b3))).map Grid.toRows)
private def box27702_8_gram28_run0 : Option (Grid 12) := box27702_8_gram28_run0Rows.map Grid.ofRows
private theorem box27702_8_gram28_run0_eq : (box27702_8_gram26_right.bind (run row27702Orientation.signs 2 0xa6b565b3)) = box27702_8_gram28_run0 := by decide +kernel

private theorem box27702_8_gram28_run : box27702_8_gram26_right.bind (run row27702Orientation.signs 2 0xa6b565b3) = box27702_8_gram28_run0 :=
  box27702_8_gram28_run0_eq

private def box27702_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram28_run0 0 0 1 11 (85159430561877) false).map Grid.toRows)
private def box27702_8_gram28_left : Option (Grid 12) := box27702_8_gram28_leftRows.map Grid.ofRows
private theorem box27702_8_gram28_left_eq : splitChild? row27702Orientation.signs box27702_8_gram28_run0 0 0 1 11 (85159430561877) false = box27702_8_gram28_left := by decide +kernel

private def box27702_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram28_run0 0 0 1 11 (85159430561877) true).map Grid.toRows)
private def box27702_8_gram28_right : Option (Grid 12) := box27702_8_gram28_rightRows.map Grid.ofRows
private theorem box27702_8_gram28_right_eq : splitChild? row27702Orientation.signs box27702_8_gram28_run0 0 0 1 11 (85159430561877) true = box27702_8_gram28_right := by decide +kernel

private def box27702_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram28_left.bind (run row27702Orientation.signs 3 0x549050b1b031))).map Grid.toRows)
private def box27702_8_gram29_run0 : Option (Grid 12) := box27702_8_gram29_run0Rows.map Grid.ofRows
private theorem box27702_8_gram29_run0_eq : (box27702_8_gram28_left.bind (run row27702Orientation.signs 3 0x549050b1b031)) = box27702_8_gram29_run0 := by decide +kernel

private theorem box27702_8_gram29_run : box27702_8_gram28_left.bind (run row27702Orientation.signs 3 0x549050b1b031) = box27702_8_gram29_run0 :=
  box27702_8_gram29_run0_eq

private def box27702_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram29_run0 0 0 3 11 (-142554238220347) false).map Grid.toRows)
private def box27702_8_gram29_left : Option (Grid 12) := box27702_8_gram29_leftRows.map Grid.ofRows
private theorem box27702_8_gram29_left_eq : splitChild? row27702Orientation.signs box27702_8_gram29_run0 0 0 3 11 (-142554238220347) false = box27702_8_gram29_left := by decide +kernel

private def box27702_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram29_run0 0 0 3 11 (-142554238220347) true).map Grid.toRows)
private def box27702_8_gram29_right : Option (Grid 12) := box27702_8_gram29_rightRows.map Grid.ofRows
private theorem box27702_8_gram29_right_eq : splitChild? row27702Orientation.signs box27702_8_gram29_run0 0 0 3 11 (-142554238220347) true = box27702_8_gram29_right := by decide +kernel

private def box27702_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram29_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_8_gram30_run0 : Option (Grid 12) := box27702_8_gram30_run0Rows.map Grid.ofRows
private theorem box27702_8_gram30_run0_eq : (box27702_8_gram29_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_8_gram30_run0 := by decide +kernel

private theorem box27702_8_gram30_run : box27702_8_gram29_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_8_gram30_run0 :=
  box27702_8_gram30_run0_eq

def box27702_8_gram30 : Tree 12 := .close 1 0xb031
private theorem box27702_8_gram30_checked : box27702_8_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram30_run (by decide +kernel)

private def box27702_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram29_right.bind (run row27702Orientation.signs 21 0x8541534152b0b49061839083b06284b154b152b665b361b38593849381936083809186b963b998b391b3))).map Grid.toRows)
private def box27702_8_gram31_run0 : Option (Grid 12) := box27702_8_gram31_run0Rows.map Grid.ofRows
private theorem box27702_8_gram31_run0_eq : (box27702_8_gram29_right.bind (run row27702Orientation.signs 21 0x8541534152b0b49061839083b06284b154b152b665b361b38593849381936083809186b963b998b391b3)) = box27702_8_gram31_run0 := by decide +kernel

private theorem box27702_8_gram31_run : box27702_8_gram29_right.bind (run row27702Orientation.signs 21 0x8541534152b0b49061839083b06284b154b152b665b361b38593849381936083809186b963b998b391b3) = box27702_8_gram31_run0 :=
  box27702_8_gram31_run0_eq

private def box27702_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram31_run0 0 0 1 11 (74671364534579) false).map Grid.toRows)
private def box27702_8_gram31_left : Option (Grid 12) := box27702_8_gram31_leftRows.map Grid.ofRows
private theorem box27702_8_gram31_left_eq : splitChild? row27702Orientation.signs box27702_8_gram31_run0 0 0 1 11 (74671364534579) false = box27702_8_gram31_left := by decide +kernel

private def box27702_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram31_run0 0 0 1 11 (74671364534579) true).map Grid.toRows)
private def box27702_8_gram31_right : Option (Grid 12) := box27702_8_gram31_rightRows.map Grid.ofRows
private theorem box27702_8_gram31_right_eq : splitChild? row27702Orientation.signs box27702_8_gram31_run0 0 0 1 11 (74671364534579) true = box27702_8_gram31_right := by decide +kernel

private def box27702_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram31_left.bind (run row27702Orientation.signs 15 0xb062b24042a7a263a65353413250a4b8ba8585b165b184b154b150b1b031))).map Grid.toRows)
private def box27702_8_gram32_run0 : Option (Grid 12) := box27702_8_gram32_run0Rows.map Grid.ofRows
private theorem box27702_8_gram32_run0_eq : (box27702_8_gram31_left.bind (run row27702Orientation.signs 15 0xb062b24042a7a263a65353413250a4b8ba8585b165b184b154b150b1b031)) = box27702_8_gram32_run0 := by decide +kernel

private theorem box27702_8_gram32_run : box27702_8_gram31_left.bind (run row27702Orientation.signs 15 0xb062b24042a7a263a65353413250a4b8ba8585b165b184b154b150b1b031) = box27702_8_gram32_run0 :=
  box27702_8_gram32_run0_eq

def box27702_8_gram32 : Tree 12 := .close 15 0xb062b24042a7a263a65353413250a4b8ba8585b165b184b154b150b1b031
private theorem box27702_8_gram32_checked : box27702_8_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram32_run (by decide +kernel)

private def box27702_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram31_right.bind (run row27702Orientation.signs 27 0xa472a2b142b1ba81b26142b061b021b0b490b260612060b9a4b821b6a1b5ba8561b3b49390838463b063806360b285b143b180b1b031))).map Grid.toRows)
private def box27702_8_gram33_run0 : Option (Grid 12) := box27702_8_gram33_run0Rows.map Grid.ofRows
private theorem box27702_8_gram33_run0_eq : (box27702_8_gram31_right.bind (run row27702Orientation.signs 27 0xa472a2b142b1ba81b26142b061b021b0b490b260612060b9a4b821b6a1b5ba8561b3b49390838463b063806360b285b143b180b1b031)) = box27702_8_gram33_run0 := by decide +kernel

private theorem box27702_8_gram33_run : box27702_8_gram31_right.bind (run row27702Orientation.signs 27 0xa472a2b142b1ba81b26142b061b021b0b490b260612060b9a4b821b6a1b5ba8561b3b49390838463b063806360b285b143b180b1b031) = box27702_8_gram33_run0 :=
  box27702_8_gram33_run0_eq

def box27702_8_gram33 : Tree 12 := .close 27 0xa472a2b142b1ba81b26142b061b021b0b490b260612060b9a4b821b6a1b5ba8561b3b49390838463b063806360b285b143b180b1b031
private theorem box27702_8_gram33_checked : box27702_8_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram33_run (by decide +kernel)

def box27702_8_gram31 : Tree 12 := .split 21 0x8541534152b0b49061839083b06284b154b152b665b361b38593849381936083809186b963b998b391b3 1 11 (74671364534579) box27702_8_gram32 box27702_8_gram33
private theorem box27702_8_gram31_checked : box27702_8_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram31_run box27702_8_gram31_left_eq box27702_8_gram31_right_eq box27702_8_gram32_checked box27702_8_gram33_checked

def box27702_8_gram29 : Tree 12 := .split 3 0x549050b1b031 3 11 (-142554238220347) box27702_8_gram30 box27702_8_gram31
private theorem box27702_8_gram29_checked : box27702_8_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram29_run box27702_8_gram29_left_eq box27702_8_gram29_right_eq box27702_8_gram30_checked box27702_8_gram31_checked

private def box27702_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram28_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_8_gram34_run0 : Option (Grid 12) := box27702_8_gram34_run0Rows.map Grid.ofRows
private theorem box27702_8_gram34_run0_eq : (box27702_8_gram28_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_8_gram34_run0 := by decide +kernel

private theorem box27702_8_gram34_run : box27702_8_gram28_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_8_gram34_run0 :=
  box27702_8_gram34_run0_eq

def box27702_8_gram34 : Tree 12 := .close 1 0xb031
private theorem box27702_8_gram34_checked : box27702_8_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram34_run (by decide +kernel)

def box27702_8_gram28 : Tree 12 := .split 2 0xa6b565b3 1 11 (85159430561877) box27702_8_gram29 box27702_8_gram34
private theorem box27702_8_gram28_checked : box27702_8_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram28_run box27702_8_gram28_left_eq box27702_8_gram28_right_eq box27702_8_gram29_checked box27702_8_gram34_checked

def box27702_8_gram26 : Tree 12 := .split 2 0x43b1b041 3 11 (-158164569828313) box27702_8_gram27 box27702_8_gram28
private theorem box27702_8_gram26_checked : box27702_8_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram26_run box27702_8_gram26_left_eq box27702_8_gram26_right_eq box27702_8_gram27_checked box27702_8_gram28_checked

def box27702_8_gram2 : Tree 12 := .split 2 0xa3b8ba53 1 11 (64183298507282) box27702_8_gram3 box27702_8_gram26
theorem box27702_8_gram2_checked : box27702_8_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram2_run box27702_8_gram2_left_eq box27702_8_gram2_right_eq box27702_8_gram3_checked box27702_8_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
