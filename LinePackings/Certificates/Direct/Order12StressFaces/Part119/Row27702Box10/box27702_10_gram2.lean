module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

/-! # Gram checks for row 27702 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_10_gram2_run0 : Option (Grid 12) := box27702_10_gram2_run0Rows.map Grid.ofRows
private theorem box27702_10_gram2_run0_eq : (box27702_10_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_10_gram2_run0 := by decide +kernel

private theorem box27702_10_gram2_run : box27702_10_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_10_gram2_run0 :=
  box27702_10_gram2_run0_eq

private def box27702_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram2_run0 0 0 1 11 (65430820567061) false).map Grid.toRows)
private def box27702_10_gram2_left : Option (Grid 12) := box27702_10_gram2_leftRows.map Grid.ofRows
private theorem box27702_10_gram2_left_eq : splitChild? row27702Orientation.signs box27702_10_gram2_run0 0 0 1 11 (65430820567061) false = box27702_10_gram2_left := by decide +kernel

private def box27702_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram2_run0 0 0 1 11 (65430820567061) true).map Grid.toRows)
private def box27702_10_gram2_right : Option (Grid 12) := box27702_10_gram2_rightRows.map Grid.ofRows
private theorem box27702_10_gram2_right_eq : splitChild? row27702Orientation.signs box27702_10_gram2_run0 0 0 1 11 (65430820567061) true = box27702_10_gram2_right := by decide +kernel

private theorem box27702_10_gram3_run : box27702_10_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram2_left

private def box27702_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram2_left 0 0 3 11 (-167964574620426) false).map Grid.toRows)
private def box27702_10_gram3_left : Option (Grid 12) := box27702_10_gram3_leftRows.map Grid.ofRows
private theorem box27702_10_gram3_left_eq : splitChild? row27702Orientation.signs box27702_10_gram2_left 0 0 3 11 (-167964574620426) false = box27702_10_gram3_left := by decide +kernel

private def box27702_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram2_left 0 0 3 11 (-167964574620426) true).map Grid.toRows)
private def box27702_10_gram3_right : Option (Grid 12) := box27702_10_gram3_rightRows.map Grid.ofRows
private theorem box27702_10_gram3_right_eq : splitChild? row27702Orientation.signs box27702_10_gram2_left 0 0 3 11 (-167964574620426) true = box27702_10_gram3_right := by decide +kernel

private def box27702_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53))).map Grid.toRows)
private def box27702_10_gram4_run0 : Option (Grid 12) := box27702_10_gram4_run0Rows.map Grid.ofRows
private theorem box27702_10_gram4_run0_eq : (box27702_10_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53)) = box27702_10_gram4_run0 := by decide +kernel

private theorem box27702_10_gram4_run : box27702_10_gram3_left.bind (run row27702Orientation.signs 3 0xb3a8a3b5ba53) = box27702_10_gram4_run0 :=
  box27702_10_gram4_run0_eq

def box27702_10_gram4 : Tree 12 := .close 3 0xb3a8a3b5ba53
private theorem box27702_10_gram4_checked : box27702_10_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram4_run (by decide +kernel)

private def box27702_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram3_right.bind (run row27702Orientation.signs 7 0xa6b565b382a39863a95363b9a3b8))).map Grid.toRows)
private def box27702_10_gram5_run0 : Option (Grid 12) := box27702_10_gram5_run0Rows.map Grid.ofRows
private theorem box27702_10_gram5_run0_eq : (box27702_10_gram3_right.bind (run row27702Orientation.signs 7 0xa6b565b382a39863a95363b9a3b8)) = box27702_10_gram5_run0 := by decide +kernel

private theorem box27702_10_gram5_run : box27702_10_gram3_right.bind (run row27702Orientation.signs 7 0xa6b565b382a39863a95363b9a3b8) = box27702_10_gram5_run0 :=
  box27702_10_gram5_run0_eq

private def box27702_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram5_run0 0 0 1 11 (44918269715655) false).map Grid.toRows)
private def box27702_10_gram5_left : Option (Grid 12) := box27702_10_gram5_leftRows.map Grid.ofRows
private theorem box27702_10_gram5_left_eq : splitChild? row27702Orientation.signs box27702_10_gram5_run0 0 0 1 11 (44918269715655) false = box27702_10_gram5_left := by decide +kernel

private def box27702_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram5_run0 0 0 1 11 (44918269715655) true).map Grid.toRows)
private def box27702_10_gram5_right : Option (Grid 12) := box27702_10_gram5_rightRows.map Grid.ofRows
private theorem box27702_10_gram5_right_eq : splitChild? row27702Orientation.signs box27702_10_gram5_run0 0 0 1 11 (44918269715655) true = box27702_10_gram5_right := by decide +kernel

private theorem box27702_10_gram6_run : box27702_10_gram5_left.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram5_left :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram5_left

private def box27702_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram5_left 0 0 3 11 (-148021022873252) false).map Grid.toRows)
private def box27702_10_gram6_left : Option (Grid 12) := box27702_10_gram6_leftRows.map Grid.ofRows
private theorem box27702_10_gram6_left_eq : splitChild? row27702Orientation.signs box27702_10_gram5_left 0 0 3 11 (-148021022873252) false = box27702_10_gram6_left := by decide +kernel

private def box27702_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram5_left 0 0 3 11 (-148021022873252) true).map Grid.toRows)
private def box27702_10_gram6_right : Option (Grid 12) := box27702_10_gram6_rightRows.map Grid.ofRows
private theorem box27702_10_gram6_right_eq : splitChild? row27702Orientation.signs box27702_10_gram5_left 0 0 3 11 (-148021022873252) true = box27702_10_gram6_right := by decide +kernel

private def box27702_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram6_left.bind (run row27702Orientation.signs 15 0xb062a3b8608380b186b98093ba83b0839863809163b998b391b3ba53b031))).map Grid.toRows)
private def box27702_10_gram7_run0 : Option (Grid 12) := box27702_10_gram7_run0Rows.map Grid.ofRows
private theorem box27702_10_gram7_run0_eq : (box27702_10_gram6_left.bind (run row27702Orientation.signs 15 0xb062a3b8608380b186b98093ba83b0839863809163b998b391b3ba53b031)) = box27702_10_gram7_run0 := by decide +kernel

private theorem box27702_10_gram7_run : box27702_10_gram6_left.bind (run row27702Orientation.signs 15 0xb062a3b8608380b186b98093ba83b0839863809163b998b391b3ba53b031) = box27702_10_gram7_run0 :=
  box27702_10_gram7_run0_eq

private def box27702_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram7_run0 0 0 1 11 (34661994289952) false).map Grid.toRows)
private def box27702_10_gram7_left : Option (Grid 12) := box27702_10_gram7_leftRows.map Grid.ofRows
private theorem box27702_10_gram7_left_eq : splitChild? row27702Orientation.signs box27702_10_gram7_run0 0 0 1 11 (34661994289952) false = box27702_10_gram7_left := by decide +kernel

private def box27702_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram7_run0 0 0 1 11 (34661994289952) true).map Grid.toRows)
private def box27702_10_gram7_right : Option (Grid 12) := box27702_10_gram7_rightRows.map Grid.ofRows
private theorem box27702_10_gram7_right_eq : splitChild? row27702Orientation.signs box27702_10_gram7_run0 0 0 1 11 (34661994289952) true = box27702_10_gram7_right := by decide +kernel

private def box27702_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram7_left.bind (run row27702Orientation.signs 5 0x91b0b062608380b1b031))).map Grid.toRows)
private def box27702_10_gram8_run0 : Option (Grid 12) := box27702_10_gram8_run0Rows.map Grid.ofRows
private theorem box27702_10_gram8_run0_eq : (box27702_10_gram7_left.bind (run row27702Orientation.signs 5 0x91b0b062608380b1b031)) = box27702_10_gram8_run0 := by decide +kernel

private theorem box27702_10_gram8_run : box27702_10_gram7_left.bind (run row27702Orientation.signs 5 0x91b0b062608380b1b031) = box27702_10_gram8_run0 :=
  box27702_10_gram8_run0_eq

private def box27702_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram8_run0 0 0 3 11 (-157992798746839) false).map Grid.toRows)
private def box27702_10_gram8_left : Option (Grid 12) := box27702_10_gram8_leftRows.map Grid.ofRows
private theorem box27702_10_gram8_left_eq : splitChild? row27702Orientation.signs box27702_10_gram8_run0 0 0 3 11 (-157992798746839) false = box27702_10_gram8_left := by decide +kernel

private def box27702_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram8_run0 0 0 3 11 (-157992798746839) true).map Grid.toRows)
private def box27702_10_gram8_right : Option (Grid 12) := box27702_10_gram8_rightRows.map Grid.ofRows
private theorem box27702_10_gram8_right_eq : splitChild? row27702Orientation.signs box27702_10_gram8_run0 0 0 3 11 (-157992798746839) true = box27702_10_gram8_right := by decide +kernel

private def box27702_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram8_left.bind (run row27702Orientation.signs 24 0x42a7a274a263a4b142b1b26161b021b0b490b260321063b9a3b8a1b821b6a6b5a1b565b361b3ba8360b253b140b1b031))).map Grid.toRows)
private def box27702_10_gram9_run0 : Option (Grid 12) := box27702_10_gram9_run0Rows.map Grid.ofRows
private theorem box27702_10_gram9_run0_eq : (box27702_10_gram8_left.bind (run row27702Orientation.signs 24 0x42a7a274a263a4b142b1b26161b021b0b490b260321063b9a3b8a1b821b6a6b5a1b565b361b3ba8360b253b140b1b031)) = box27702_10_gram9_run0 := by decide +kernel

private theorem box27702_10_gram9_run : box27702_10_gram8_left.bind (run row27702Orientation.signs 24 0x42a7a274a263a4b142b1b26161b021b0b490b260321063b9a3b8a1b821b6a6b5a1b565b361b3ba8360b253b140b1b031) = box27702_10_gram9_run0 :=
  box27702_10_gram9_run0_eq

def box27702_10_gram9 : Tree 12 := .close 24 0x42a7a274a263a4b142b1b26161b021b0b490b260321063b9a3b8a1b821b6a6b5a1b565b361b3ba8360b253b140b1b031
private theorem box27702_10_gram9_checked : box27702_10_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram9_run (by decide +kernel)

private def box27702_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram8_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b140b1b26121b0b49061b3a493a1936193ba83a9834391b261216063b961b9a3b891b361b3b031))).map Grid.toRows)
private def box27702_10_gram10_run0 : Option (Grid 12) := box27702_10_gram10_run0Rows.map Grid.ofRows
private theorem box27702_10_gram10_run0_eq : (box27702_10_gram8_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b140b1b26121b0b49061b3a493a1936193ba83a9834391b261216063b961b9a3b891b361b3b031)) = box27702_10_gram10_run0 := by decide +kernel

private theorem box27702_10_gram10_run : box27702_10_gram8_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b140b1b26121b0b49061b3a493a1936193ba83a9834391b261216063b961b9a3b891b361b3b031) = box27702_10_gram10_run0 :=
  box27702_10_gram10_run0_eq

def box27702_10_gram10 : Tree 12 := .close 22 0xb42042a7a2b140b1b26121b0b49061b3a493a1936193ba83a9834391b261216063b961b9a3b891b361b3b031
private theorem box27702_10_gram10_checked : box27702_10_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram10_run (by decide +kernel)

def box27702_10_gram8 : Tree 12 := .split 5 0x91b0b062608380b1b031 3 11 (-157992798746839) box27702_10_gram9 box27702_10_gram10
private theorem box27702_10_gram8_checked : box27702_10_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram8_run box27702_10_gram8_left_eq box27702_10_gram8_right_eq box27702_10_gram9_checked box27702_10_gram10_checked

private def box27702_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram7_right.bind (run row27702Orientation.signs 11 0x321021606183b490b06261b3608360b243b180b1b031))).map Grid.toRows)
private def box27702_10_gram11_run0 : Option (Grid 12) := box27702_10_gram11_run0Rows.map Grid.ofRows
private theorem box27702_10_gram11_run0_eq : (box27702_10_gram7_right.bind (run row27702Orientation.signs 11 0x321021606183b490b06261b3608360b243b180b1b031)) = box27702_10_gram11_run0 := by decide +kernel

private theorem box27702_10_gram11_run : box27702_10_gram7_right.bind (run row27702Orientation.signs 11 0x321021606183b490b06261b3608360b243b180b1b031) = box27702_10_gram11_run0 :=
  box27702_10_gram11_run0_eq

private def box27702_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram11_run0 0 0 3 11 (-157992798746839) false).map Grid.toRows)
private def box27702_10_gram11_left : Option (Grid 12) := box27702_10_gram11_leftRows.map Grid.ofRows
private theorem box27702_10_gram11_left_eq : splitChild? row27702Orientation.signs box27702_10_gram11_run0 0 0 3 11 (-157992798746839) false = box27702_10_gram11_left := by decide +kernel

private def box27702_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram11_run0 0 0 3 11 (-157992798746839) true).map Grid.toRows)
private def box27702_10_gram11_right : Option (Grid 12) := box27702_10_gram11_rightRows.map Grid.ofRows
private theorem box27702_10_gram11_right_eq : splitChild? row27702Orientation.signs box27702_10_gram11_run0 0 0 3 11 (-157992798746839) true = box27702_10_gram11_right := by decide +kernel

private def box27702_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031))).map Grid.toRows)
private def box27702_10_gram12_run0 : Option (Grid 12) := box27702_10_gram12_run0Rows.map Grid.ofRows
private theorem box27702_10_gram12_run0_eq : (box27702_10_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031)) = box27702_10_gram12_run0 := by decide +kernel

private theorem box27702_10_gram12_run : box27702_10_gram11_left.bind (run row27702Orientation.signs 5 0xb062b21021b661b3b031) = box27702_10_gram12_run0 :=
  box27702_10_gram12_run0_eq

def box27702_10_gram12 : Tree 12 := .close 5 0xb062b21021b661b3b031
private theorem box27702_10_gram12_checked : box27702_10_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram12_run (by decide +kernel)

private def box27702_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram11_right.bind (run row27702Orientation.signs 13 0xb062b24042a7a493a9836083a26386b963b9a3b898b3a6b3ba83))).map Grid.toRows)
private def box27702_10_gram13_run0 : Option (Grid 12) := box27702_10_gram13_run0Rows.map Grid.ofRows
private theorem box27702_10_gram13_run0_eq : (box27702_10_gram11_right.bind (run row27702Orientation.signs 13 0xb062b24042a7a493a9836083a26386b963b9a3b898b3a6b3ba83)) = box27702_10_gram13_run0 := by decide +kernel

private theorem box27702_10_gram13_run : box27702_10_gram11_right.bind (run row27702Orientation.signs 13 0xb062b24042a7a493a9836083a26386b963b9a3b898b3a6b3ba83) = box27702_10_gram13_run0 :=
  box27702_10_gram13_run0_eq

def box27702_10_gram13 : Tree 12 := .close 13 0xb062b24042a7a493a9836083a26386b963b9a3b898b3a6b3ba83
private theorem box27702_10_gram13_checked : box27702_10_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram13_run (by decide +kernel)

def box27702_10_gram11 : Tree 12 := .split 11 0x321021606183b490b06261b3608360b243b180b1b031 3 11 (-157992798746839) box27702_10_gram12 box27702_10_gram13
private theorem box27702_10_gram11_checked : box27702_10_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram11_run box27702_10_gram11_left_eq box27702_10_gram11_right_eq box27702_10_gram12_checked box27702_10_gram13_checked

def box27702_10_gram7 : Tree 12 := .split 15 0xb062a3b8608380b186b98093ba83b0839863809163b998b391b3ba53b031 1 11 (34661994289952) box27702_10_gram8 box27702_10_gram11
private theorem box27702_10_gram7_checked : box27702_10_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram7_run box27702_10_gram7_left_eq box27702_10_gram7_right_eq box27702_10_gram8_checked box27702_10_gram11_checked

private def box27702_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram6_right.bind (run row27702Orientation.signs 6 0x8093a98363b991b898b361b3))).map Grid.toRows)
private def box27702_10_gram14_run0 : Option (Grid 12) := box27702_10_gram14_run0Rows.map Grid.ofRows
private theorem box27702_10_gram14_run0_eq : (box27702_10_gram6_right.bind (run row27702Orientation.signs 6 0x8093a98363b991b898b361b3)) = box27702_10_gram14_run0 := by decide +kernel

private theorem box27702_10_gram14_run : box27702_10_gram6_right.bind (run row27702Orientation.signs 6 0x8093a98363b991b898b361b3) = box27702_10_gram14_run0 :=
  box27702_10_gram14_run0_eq

private def box27702_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram14_run0 0 0 1 11 (34661994289952) false).map Grid.toRows)
private def box27702_10_gram14_left : Option (Grid 12) := box27702_10_gram14_leftRows.map Grid.ofRows
private theorem box27702_10_gram14_left_eq : splitChild? row27702Orientation.signs box27702_10_gram14_run0 0 0 1 11 (34661994289952) false = box27702_10_gram14_left := by decide +kernel

private def box27702_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram14_run0 0 0 1 11 (34661994289952) true).map Grid.toRows)
private def box27702_10_gram14_right : Option (Grid 12) := box27702_10_gram14_rightRows.map Grid.ofRows
private theorem box27702_10_gram14_right_eq : splitChild? row27702Orientation.signs box27702_10_gram14_run0 0 0 1 11 (34661994289952) true = box27702_10_gram14_right := by decide +kernel

private def box27702_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram14_left.bind (run row27702Orientation.signs 32 0x419391b29142b2419241432121b0321032b942a792b6a28382b142b1b26121b0a490321032b992b6a083816386b1b26121b061b38193b263b261321061b991b321b091b8a09543b180b150b140b1b031))).map Grid.toRows)
private def box27702_10_gram15_run0 : Option (Grid 12) := box27702_10_gram15_run0Rows.map Grid.ofRows
private theorem box27702_10_gram15_run0_eq : (box27702_10_gram14_left.bind (run row27702Orientation.signs 32 0x419391b29142b2419241432121b0321032b942a792b6a28382b142b1b26121b0a490321032b992b6a083816386b1b26121b061b38193b263b261321061b991b321b091b8a09543b180b150b140b1b031)) = box27702_10_gram15_run0 := by decide +kernel

private def box27702_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram15_run0.bind (run row27702Orientation.signs 8 0x419391b29142b2419241432121b03210))).map Grid.toRows)
private def box27702_10_gram15_run32 : Option (Grid 12) := box27702_10_gram15_run32Rows.map Grid.ofRows
private theorem box27702_10_gram15_run32_eq : (box27702_10_gram15_run0.bind (run row27702Orientation.signs 8 0x419391b29142b2419241432121b03210)) = box27702_10_gram15_run32 := by decide +kernel

private theorem box27702_10_gram15_run : box27702_10_gram14_left.bind (run row27702Orientation.signs 40 0x419391b29142b2419241432121b0321032b942a792b6a28382b142b1b26121b0a490321032b992b6a083816386b1b26121b061b38193b263b261321061b991b321b091b8a09543b180b150b140b1b031) = box27702_10_gram15_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x419391b29142b2419241432121b0321032b942a792b6a28382b142b1b26121b0a490321032b992b6a083816386b1b26121b061b38193b263b261321061b991b321b091b8a09543b180b150b140b1b031 box27702_10_gram15_run0_eq (box27702_10_gram15_run32_eq)

def box27702_10_gram15 : Tree 12 := .close 40 0x419391b29142b2419241432121b0321032b942a792b6a28382b142b1b26121b0a490321032b992b6a083816386b1b26121b061b38193b263b261321061b991b321b091b8a09543b180b150b140b1b031
private theorem box27702_10_gram15_checked : box27702_10_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram15_run (by decide +kernel)

private theorem box27702_10_gram16_run : box27702_10_gram14_right.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram14_right :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram14_right

private def box27702_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram14_right 0 0 3 11 (-138049246999665) false).map Grid.toRows)
private def box27702_10_gram16_left : Option (Grid 12) := box27702_10_gram16_leftRows.map Grid.ofRows
private theorem box27702_10_gram16_left_eq : splitChild? row27702Orientation.signs box27702_10_gram14_right 0 0 3 11 (-138049246999665) false = box27702_10_gram16_left := by decide +kernel

private def box27702_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram14_right 0 0 3 11 (-138049246999665) true).map Grid.toRows)
private def box27702_10_gram16_right : Option (Grid 12) := box27702_10_gram16_rightRows.map Grid.ofRows
private theorem box27702_10_gram16_right_eq : splitChild? row27702Orientation.signs box27702_10_gram14_right 0 0 3 11 (-138049246999665) true = box27702_10_gram16_right := by decide +kernel

private def box27702_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram16_left.bind (run row27702Orientation.signs 32 0x42a7a49343b1a2b142b1b26121b0b49061b3908380b1b26121b061b991b361b380b38193b031403163b9a9b8a3b8a1b891b8a1b598b391b381b3ba83b083ba5343b1))).map Grid.toRows)
private def box27702_10_gram17_run0 : Option (Grid 12) := box27702_10_gram17_run0Rows.map Grid.ofRows
private theorem box27702_10_gram17_run0_eq : (box27702_10_gram16_left.bind (run row27702Orientation.signs 32 0x42a7a49343b1a2b142b1b26121b0b49061b3908380b1b26121b061b991b361b380b38193b031403163b9a9b8a3b8a1b891b8a1b598b391b381b3ba83b083ba5343b1)) = box27702_10_gram17_run0 := by decide +kernel

private def box27702_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram17_run0.bind (run row27702Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27702_10_gram17_run32 : Option (Grid 12) := box27702_10_gram17_run32Rows.map Grid.ofRows
private theorem box27702_10_gram17_run32_eq : (box27702_10_gram17_run0.bind (run row27702Orientation.signs 1 0x42a7)) = box27702_10_gram17_run32 := by decide +kernel

private theorem box27702_10_gram17_run : box27702_10_gram16_left.bind (run row27702Orientation.signs 33 0x42a7a49343b1a2b142b1b26121b0b49061b3908380b1b26121b061b991b361b380b38193b031403163b9a9b8a3b8a1b891b8a1b598b391b381b3ba83b083ba5343b1) = box27702_10_gram17_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0x42a7a49343b1a2b142b1b26121b0b49061b3908380b1b26121b061b991b361b380b38193b031403163b9a9b8a3b8a1b891b8a1b598b391b381b3ba83b083ba5343b1 box27702_10_gram17_run0_eq (box27702_10_gram17_run32_eq)

def box27702_10_gram17 : Tree 12 := .close 33 0x42a7a49343b1a2b142b1b26121b0b49061b3908380b1b26121b061b991b361b380b38193b031403163b9a9b8a3b8a1b891b8a1b598b391b381b3ba83b083ba5343b1
private theorem box27702_10_gram17_checked : box27702_10_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram17_run (by decide +kernel)

private def box27702_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram16_right.bind (run row27702Orientation.signs 21 0x42a7a263a65365b142b0a4903210a09565b361b3b261a051903121b063b961b991b361b350b140b1b031))).map Grid.toRows)
private def box27702_10_gram18_run0 : Option (Grid 12) := box27702_10_gram18_run0Rows.map Grid.ofRows
private theorem box27702_10_gram18_run0_eq : (box27702_10_gram16_right.bind (run row27702Orientation.signs 21 0x42a7a263a65365b142b0a4903210a09565b361b3b261a051903121b063b961b991b361b350b140b1b031)) = box27702_10_gram18_run0 := by decide +kernel

private theorem box27702_10_gram18_run : box27702_10_gram16_right.bind (run row27702Orientation.signs 21 0x42a7a263a65365b142b0a4903210a09565b361b3b261a051903121b063b961b991b361b350b140b1b031) = box27702_10_gram18_run0 :=
  box27702_10_gram18_run0_eq

def box27702_10_gram18 : Tree 12 := .close 21 0x42a7a263a65365b142b0a4903210a09565b361b3b261a051903121b063b961b991b361b350b140b1b031
private theorem box27702_10_gram18_checked : box27702_10_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram18_run (by decide +kernel)

def box27702_10_gram16 : Tree 12 := .split 0 0x0 3 11 (-138049246999665) box27702_10_gram17 box27702_10_gram18
private theorem box27702_10_gram16_checked : box27702_10_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram16_run box27702_10_gram16_left_eq box27702_10_gram16_right_eq box27702_10_gram17_checked box27702_10_gram18_checked

def box27702_10_gram14 : Tree 12 := .split 6 0x8093a98363b991b898b361b3 1 11 (34661994289952) box27702_10_gram15 box27702_10_gram16
private theorem box27702_10_gram14_checked : box27702_10_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram14_run box27702_10_gram14_left_eq box27702_10_gram14_right_eq box27702_10_gram15_checked box27702_10_gram16_checked

def box27702_10_gram6 : Tree 12 := .split 0 0x0 3 11 (-148021022873252) box27702_10_gram7 box27702_10_gram14
private theorem box27702_10_gram6_checked : box27702_10_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram6_run box27702_10_gram6_left_eq box27702_10_gram6_right_eq box27702_10_gram7_checked box27702_10_gram14_checked

private theorem box27702_10_gram19_run : box27702_10_gram5_right.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram5_right :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram5_right

private def box27702_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram5_right 0 0 3 11 (-148021022873252) false).map Grid.toRows)
private def box27702_10_gram19_left : Option (Grid 12) := box27702_10_gram19_leftRows.map Grid.ofRows
private theorem box27702_10_gram19_left_eq : splitChild? row27702Orientation.signs box27702_10_gram5_right 0 0 3 11 (-148021022873252) false = box27702_10_gram19_left := by decide +kernel

private def box27702_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram5_right 0 0 3 11 (-148021022873252) true).map Grid.toRows)
private def box27702_10_gram19_right : Option (Grid 12) := box27702_10_gram19_rightRows.map Grid.ofRows
private theorem box27702_10_gram19_right_eq : splitChild? row27702Orientation.signs box27702_10_gram5_right 0 0 3 11 (-148021022873252) true = box27702_10_gram19_right := by decide +kernel

private def box27702_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram19_left.bind (run row27702Orientation.signs 32 0xb26121b02160b2406140642042a7a493a26360b2b0623210a3b821b6a6b5a6b365b361b3ba83a9836083809140312130321086b963b9a3b821b698b391b361b3ba83ba5353b143b1b031))).map Grid.toRows)
private def box27702_10_gram20_run0 : Option (Grid 12) := box27702_10_gram20_run0Rows.map Grid.ofRows
private theorem box27702_10_gram20_run0_eq : (box27702_10_gram19_left.bind (run row27702Orientation.signs 32 0xb26121b02160b2406140642042a7a493a26360b2b0623210a3b821b6a6b5a6b365b361b3ba83a9836083809140312130321086b963b9a3b821b698b391b361b3ba83ba5353b143b1b031)) = box27702_10_gram20_run0 := by decide +kernel

private def box27702_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram20_run0.bind (run row27702Orientation.signs 5 0xb26121b02160b2406140))).map Grid.toRows)
private def box27702_10_gram20_run32 : Option (Grid 12) := box27702_10_gram20_run32Rows.map Grid.ofRows
private theorem box27702_10_gram20_run32_eq : (box27702_10_gram20_run0.bind (run row27702Orientation.signs 5 0xb26121b02160b2406140)) = box27702_10_gram20_run32 := by decide +kernel

private theorem box27702_10_gram20_run : box27702_10_gram19_left.bind (run row27702Orientation.signs 37 0xb26121b02160b2406140642042a7a493a26360b2b0623210a3b821b6a6b5a6b365b361b3ba83a9836083809140312130321086b963b9a3b821b698b391b361b3ba83ba5353b143b1b031) = box27702_10_gram20_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb26121b02160b2406140642042a7a493a26360b2b0623210a3b821b6a6b5a6b365b361b3ba83a9836083809140312130321086b963b9a3b821b698b391b361b3ba83ba5353b143b1b031 box27702_10_gram20_run0_eq (box27702_10_gram20_run32_eq)

def box27702_10_gram20 : Tree 12 := .close 37 0xb26121b02160b2406140642042a7a493a26360b2b0623210a3b821b6a6b5a6b365b361b3ba83a9836083809140312130321086b963b9a3b821b698b391b361b3ba83ba5353b143b1b031
private theorem box27702_10_gram20_checked : box27702_10_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram20_run (by decide +kernel)

private def box27702_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram19_right.bind (run row27702Orientation.signs 6 0x8091986386b963b998b391b3))).map Grid.toRows)
private def box27702_10_gram21_run0 : Option (Grid 12) := box27702_10_gram21_run0Rows.map Grid.ofRows
private theorem box27702_10_gram21_run0_eq : (box27702_10_gram19_right.bind (run row27702Orientation.signs 6 0x8091986386b963b998b391b3)) = box27702_10_gram21_run0 := by decide +kernel

private theorem box27702_10_gram21_run : box27702_10_gram19_right.bind (run row27702Orientation.signs 6 0x8091986386b963b998b391b3) = box27702_10_gram21_run0 :=
  box27702_10_gram21_run0_eq

private def box27702_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram21_run0 0 0 1 11 (55174545141358) false).map Grid.toRows)
private def box27702_10_gram21_left : Option (Grid 12) := box27702_10_gram21_leftRows.map Grid.ofRows
private theorem box27702_10_gram21_left_eq : splitChild? row27702Orientation.signs box27702_10_gram21_run0 0 0 1 11 (55174545141358) false = box27702_10_gram21_left := by decide +kernel

private def box27702_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram21_run0 0 0 1 11 (55174545141358) true).map Grid.toRows)
private def box27702_10_gram21_right : Option (Grid 12) := box27702_10_gram21_rightRows.map Grid.ofRows
private theorem box27702_10_gram21_right_eq : splitChild? row27702Orientation.signs box27702_10_gram21_run0 0 0 1 11 (55174545141358) true = box27702_10_gram21_right := by decide +kernel

private def box27702_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram21_left.bind (run row27702Orientation.signs 5 0xb08380b1b08354b1b031))).map Grid.toRows)
private def box27702_10_gram22_run0 : Option (Grid 12) := box27702_10_gram22_run0Rows.map Grid.ofRows
private theorem box27702_10_gram22_run0_eq : (box27702_10_gram21_left.bind (run row27702Orientation.signs 5 0xb08380b1b08354b1b031)) = box27702_10_gram22_run0 := by decide +kernel

private theorem box27702_10_gram22_run : box27702_10_gram21_left.bind (run row27702Orientation.signs 5 0xb08380b1b08354b1b031) = box27702_10_gram22_run0 :=
  box27702_10_gram22_run0_eq

private def box27702_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram22_run0 0 0 3 11 (-138049246999665) false).map Grid.toRows)
private def box27702_10_gram22_left : Option (Grid 12) := box27702_10_gram22_leftRows.map Grid.ofRows
private theorem box27702_10_gram22_left_eq : splitChild? row27702Orientation.signs box27702_10_gram22_run0 0 0 3 11 (-138049246999665) false = box27702_10_gram22_left := by decide +kernel

private def box27702_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram22_run0 0 0 3 11 (-138049246999665) true).map Grid.toRows)
private def box27702_10_gram22_right : Option (Grid 12) := box27702_10_gram22_rightRows.map Grid.ofRows
private theorem box27702_10_gram22_right_eq : splitChild? row27702Orientation.signs box27702_10_gram22_run0 0 0 3 11 (-138049246999665) true = box27702_10_gram22_right := by decide +kernel

private def box27702_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram22_left.bind (run row27702Orientation.signs 32 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083b06250b1b261534154902160a6b386b361b38193ba83a983618390836083b06250b1403186b963b9a3b898b391b380b3ba83b0836083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_10_gram23_run0 : Option (Grid 12) := box27702_10_gram23_run0Rows.map Grid.ofRows
private theorem box27702_10_gram23_run0_eq : (box27702_10_gram22_left.bind (run row27702Orientation.signs 32 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083b06250b1b261534154902160a6b386b361b38193ba83a983618390836083b06250b1403186b963b9a3b898b391b380b3ba83b0836083ba5360b243b180b1b031)) = box27702_10_gram23_run0 := by decide +kernel

private def box27702_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram23_run0.bind (run row27702Orientation.signs 19 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083))).map Grid.toRows)
private def box27702_10_gram23_run32 : Option (Grid 12) := box27702_10_gram23_run32Rows.map Grid.ofRows
private theorem box27702_10_gram23_run32_eq : (box27702_10_gram23_run0.bind (run row27702Orientation.signs 19 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083)) = box27702_10_gram23_run32 := by decide +kernel

private theorem box27702_10_gram23_run : box27702_10_gram22_left.bind (run row27702Orientation.signs 51 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083b06250b1b261534154902160a6b386b361b38193ba83a983618390836083b06250b1403186b963b9a3b898b391b380b3ba83b0836083ba5360b243b180b1b031) = box27702_10_gram23_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083b06250b1b261534154902160a6b386b361b38193ba83a983618390836083b06250b1403186b963b9a3b898b391b380b3ba83b0836083ba5360b243b180b1b031 box27702_10_gram23_run0_eq (box27702_10_gram23_run32_eq)

def box27702_10_gram23 : Tree 12 := .close 51 0xb42042a7a493b263a263a953a653b062b261534121b0549032505210321052b665b361836083b06250b1b261534154902160a6b386b361b38193ba83a983618390836083b06250b1403186b963b9a3b898b391b380b3ba83b0836083ba5360b243b180b1b031
private theorem box27702_10_gram23_checked : box27702_10_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram23_run (by decide +kernel)

private def box27702_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram22_right.bind (run row27702Orientation.signs 30 0xb42042a7a263a65365b1a2b1b261321061b3a49321b0b490b26061b965b391b3a9839083608380b186b963b9a1b891b8a1b598b381b3ba8343b1b031))).map Grid.toRows)
private def box27702_10_gram24_run0 : Option (Grid 12) := box27702_10_gram24_run0Rows.map Grid.ofRows
private theorem box27702_10_gram24_run0_eq : (box27702_10_gram22_right.bind (run row27702Orientation.signs 30 0xb42042a7a263a65365b1a2b1b261321061b3a49321b0b490b26061b965b391b3a9839083608380b186b963b9a1b891b8a1b598b381b3ba8343b1b031)) = box27702_10_gram24_run0 := by decide +kernel

private theorem box27702_10_gram24_run : box27702_10_gram22_right.bind (run row27702Orientation.signs 30 0xb42042a7a263a65365b1a2b1b261321061b3a49321b0b490b26061b965b391b3a9839083608380b186b963b9a1b891b8a1b598b381b3ba8343b1b031) = box27702_10_gram24_run0 :=
  box27702_10_gram24_run0_eq

def box27702_10_gram24 : Tree 12 := .close 30 0xb42042a7a263a65365b1a2b1b261321061b3a49321b0b490b26061b965b391b3a9839083608380b186b963b9a1b891b8a1b598b381b3ba8343b1b031
private theorem box27702_10_gram24_checked : box27702_10_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram24_run (by decide +kernel)

def box27702_10_gram22 : Tree 12 := .split 5 0xb08380b1b08354b1b031 3 11 (-138049246999665) box27702_10_gram23 box27702_10_gram24
private theorem box27702_10_gram22_checked : box27702_10_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram22_run box27702_10_gram22_left_eq box27702_10_gram22_right_eq box27702_10_gram23_checked box27702_10_gram24_checked

private def box27702_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram21_right.bind (run row27702Orientation.signs 11 0x54909083608380b150b1b062608343b180b1b041b031))).map Grid.toRows)
private def box27702_10_gram25_run0 : Option (Grid 12) := box27702_10_gram25_run0Rows.map Grid.ofRows
private theorem box27702_10_gram25_run0_eq : (box27702_10_gram21_right.bind (run row27702Orientation.signs 11 0x54909083608380b150b1b062608343b180b1b041b031)) = box27702_10_gram25_run0 := by decide +kernel

private theorem box27702_10_gram25_run : box27702_10_gram21_right.bind (run row27702Orientation.signs 11 0x54909083608380b150b1b062608343b180b1b041b031) = box27702_10_gram25_run0 :=
  box27702_10_gram25_run0_eq

private def box27702_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram25_run0 0 0 3 11 (-138049246999665) false).map Grid.toRows)
private def box27702_10_gram25_left : Option (Grid 12) := box27702_10_gram25_leftRows.map Grid.ofRows
private theorem box27702_10_gram25_left_eq : splitChild? row27702Orientation.signs box27702_10_gram25_run0 0 0 3 11 (-138049246999665) false = box27702_10_gram25_left := by decide +kernel

private def box27702_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram25_run0 0 0 3 11 (-138049246999665) true).map Grid.toRows)
private def box27702_10_gram25_right : Option (Grid 12) := box27702_10_gram25_rightRows.map Grid.ofRows
private theorem box27702_10_gram25_right_eq : splitChild? row27702Orientation.signs box27702_10_gram25_run0 0 0 3 11 (-138049246999665) true = box27702_10_gram25_right := by decide +kernel

private def box27702_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram25_left.bind (run row27702Orientation.signs 11 0x312032b992b6b263b260321021b661b360b2b062b031))).map Grid.toRows)
private def box27702_10_gram26_run0 : Option (Grid 12) := box27702_10_gram26_run0Rows.map Grid.ofRows
private theorem box27702_10_gram26_run0_eq : (box27702_10_gram25_left.bind (run row27702Orientation.signs 11 0x312032b992b6b263b260321021b661b360b2b062b031)) = box27702_10_gram26_run0 := by decide +kernel

private theorem box27702_10_gram26_run : box27702_10_gram25_left.bind (run row27702Orientation.signs 11 0x312032b992b6b263b260321021b661b360b2b062b031) = box27702_10_gram26_run0 :=
  box27702_10_gram26_run0_eq

def box27702_10_gram26 : Tree 12 := .close 11 0x312032b992b6b263b260321021b661b360b2b062b031
private theorem box27702_10_gram26_checked : box27702_10_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram26_run (by decide +kernel)

private def box27702_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram25_right.bind (run row27702Orientation.signs 24 0xb062b24042a7a263a6533250a4b852b665b350b1534152b0b490b06284b154b1b49084939083608363b998b386b380b3))).map Grid.toRows)
private def box27702_10_gram27_run0 : Option (Grid 12) := box27702_10_gram27_run0Rows.map Grid.ofRows
private theorem box27702_10_gram27_run0_eq : (box27702_10_gram25_right.bind (run row27702Orientation.signs 24 0xb062b24042a7a263a6533250a4b852b665b350b1534152b0b490b06284b154b1b49084939083608363b998b386b380b3)) = box27702_10_gram27_run0 := by decide +kernel

private theorem box27702_10_gram27_run : box27702_10_gram25_right.bind (run row27702Orientation.signs 24 0xb062b24042a7a263a6533250a4b852b665b350b1534152b0b490b06284b154b1b49084939083608363b998b386b380b3) = box27702_10_gram27_run0 :=
  box27702_10_gram27_run0_eq

def box27702_10_gram27 : Tree 12 := .close 24 0xb062b24042a7a263a6533250a4b852b665b350b1534152b0b490b06284b154b1b49084939083608363b998b386b380b3
private theorem box27702_10_gram27_checked : box27702_10_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram27_run (by decide +kernel)

def box27702_10_gram25 : Tree 12 := .split 11 0x54909083608380b150b1b062608343b180b1b041b031 3 11 (-138049246999665) box27702_10_gram26 box27702_10_gram27
private theorem box27702_10_gram25_checked : box27702_10_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram25_run box27702_10_gram25_left_eq box27702_10_gram25_right_eq box27702_10_gram26_checked box27702_10_gram27_checked

def box27702_10_gram21 : Tree 12 := .split 6 0x8091986386b963b998b391b3 1 11 (55174545141358) box27702_10_gram22 box27702_10_gram25
private theorem box27702_10_gram21_checked : box27702_10_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram21_run box27702_10_gram21_left_eq box27702_10_gram21_right_eq box27702_10_gram22_checked box27702_10_gram25_checked

def box27702_10_gram19 : Tree 12 := .split 0 0x0 3 11 (-148021022873252) box27702_10_gram20 box27702_10_gram21
private theorem box27702_10_gram19_checked : box27702_10_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram19_run box27702_10_gram19_left_eq box27702_10_gram19_right_eq box27702_10_gram20_checked box27702_10_gram21_checked

def box27702_10_gram5 : Tree 12 := .split 7 0xa6b565b382a39863a95363b9a3b8 1 11 (44918269715655) box27702_10_gram6 box27702_10_gram19
private theorem box27702_10_gram5_checked : box27702_10_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram5_run box27702_10_gram5_left_eq box27702_10_gram5_right_eq box27702_10_gram6_checked box27702_10_gram19_checked

def box27702_10_gram3 : Tree 12 := .split 0 0x0 3 11 (-167964574620426) box27702_10_gram4 box27702_10_gram5
private theorem box27702_10_gram3_checked : box27702_10_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram3_run box27702_10_gram3_left_eq box27702_10_gram3_right_eq box27702_10_gram4_checked box27702_10_gram5_checked

private def box27702_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041))).map Grid.toRows)
private def box27702_10_gram28_run0 : Option (Grid 12) := box27702_10_gram28_run0Rows.map Grid.ofRows
private theorem box27702_10_gram28_run0_eq : (box27702_10_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041)) = box27702_10_gram28_run0 := by decide +kernel

private theorem box27702_10_gram28_run : box27702_10_gram2_right.bind (run row27702Orientation.signs 2 0x43b1b041) = box27702_10_gram28_run0 :=
  box27702_10_gram28_run0_eq

private def box27702_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram28_run0 0 0 3 11 (-157210231575697) false).map Grid.toRows)
private def box27702_10_gram28_left : Option (Grid 12) := box27702_10_gram28_leftRows.map Grid.ofRows
private theorem box27702_10_gram28_left_eq : splitChild? row27702Orientation.signs box27702_10_gram28_run0 0 0 3 11 (-157210231575697) false = box27702_10_gram28_left := by decide +kernel

private def box27702_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram28_run0 0 0 3 11 (-157210231575697) true).map Grid.toRows)
private def box27702_10_gram28_right : Option (Grid 12) := box27702_10_gram28_rightRows.map Grid.ofRows
private theorem box27702_10_gram28_right_eq : splitChild? row27702Orientation.signs box27702_10_gram28_run0 0 0 3 11 (-157210231575697) true = box27702_10_gram28_right := by decide +kernel

private def box27702_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram28_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_10_gram29_run0 : Option (Grid 12) := box27702_10_gram29_run0Rows.map Grid.ofRows
private theorem box27702_10_gram29_run0_eq : (box27702_10_gram28_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_10_gram29_run0 := by decide +kernel

private theorem box27702_10_gram29_run : box27702_10_gram28_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_10_gram29_run0 :=
  box27702_10_gram29_run0_eq

def box27702_10_gram29 : Tree 12 := .close 1 0xb031
private theorem box27702_10_gram29_checked : box27702_10_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram29_run (by decide +kernel)

private def box27702_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram28_right.bind (run row27702Orientation.signs 6 0x8091a3b8a6b598b365b391b3))).map Grid.toRows)
private def box27702_10_gram30_run0 : Option (Grid 12) := box27702_10_gram30_run0Rows.map Grid.ofRows
private theorem box27702_10_gram30_run0_eq : (box27702_10_gram28_right.bind (run row27702Orientation.signs 6 0x8091a3b8a6b598b365b391b3)) = box27702_10_gram30_run0 := by decide +kernel

private theorem box27702_10_gram30_run : box27702_10_gram28_right.bind (run row27702Orientation.signs 6 0x8091a3b8a6b598b365b391b3) = box27702_10_gram30_run0 :=
  box27702_10_gram30_run0_eq

private def box27702_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram30_run0 0 0 1 11 (85943371418467) false).map Grid.toRows)
private def box27702_10_gram30_left : Option (Grid 12) := box27702_10_gram30_leftRows.map Grid.ofRows
private theorem box27702_10_gram30_left_eq : splitChild? row27702Orientation.signs box27702_10_gram30_run0 0 0 1 11 (85943371418467) false = box27702_10_gram30_left := by decide +kernel

private def box27702_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram30_run0 0 0 1 11 (85943371418467) true).map Grid.toRows)
private def box27702_10_gram30_right : Option (Grid 12) := box27702_10_gram30_rightRows.map Grid.ofRows
private theorem box27702_10_gram30_right_eq : splitChild? row27702Orientation.signs box27702_10_gram30_run0 0 0 1 11 (85943371418467) true = box27702_10_gram30_right := by decide +kernel

private def box27702_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram30_left.bind (run row27702Orientation.signs 3 0x549050b1b031))).map Grid.toRows)
private def box27702_10_gram31_run0 : Option (Grid 12) := box27702_10_gram31_run0Rows.map Grid.ofRows
private theorem box27702_10_gram31_run0_eq : (box27702_10_gram30_left.bind (run row27702Orientation.signs 3 0x549050b1b031)) = box27702_10_gram31_run0 := by decide +kernel

private theorem box27702_10_gram31_run : box27702_10_gram30_left.bind (run row27702Orientation.signs 3 0x549050b1b031) = box27702_10_gram31_run0 :=
  box27702_10_gram31_run0_eq

private def box27702_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram31_run0 0 0 3 11 (-142643851350888) false).map Grid.toRows)
private def box27702_10_gram31_left : Option (Grid 12) := box27702_10_gram31_leftRows.map Grid.ofRows
private theorem box27702_10_gram31_left_eq : splitChild? row27702Orientation.signs box27702_10_gram31_run0 0 0 3 11 (-142643851350888) false = box27702_10_gram31_left := by decide +kernel

private def box27702_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram31_run0 0 0 3 11 (-142643851350888) true).map Grid.toRows)
private def box27702_10_gram31_right : Option (Grid 12) := box27702_10_gram31_rightRows.map Grid.ofRows
private theorem box27702_10_gram31_right_eq : splitChild? row27702Orientation.signs box27702_10_gram31_run0 0 0 3 11 (-142643851350888) true = box27702_10_gram31_right := by decide +kernel

private def box27702_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram31_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_10_gram32_run0 : Option (Grid 12) := box27702_10_gram32_run0Rows.map Grid.ofRows
private theorem box27702_10_gram32_run0_eq : (box27702_10_gram31_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_10_gram32_run0 := by decide +kernel

private theorem box27702_10_gram32_run : box27702_10_gram31_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_10_gram32_run0 :=
  box27702_10_gram32_run0_eq

def box27702_10_gram32 : Tree 12 := .close 1 0xb031
private theorem box27702_10_gram32_checked : box27702_10_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram32_run (by decide +kernel)

private def box27702_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram31_right.bind (run row27702Orientation.signs 29 0xb062b24042a7a263a6533250a4b852b665b365b150b1534152b0b490b06284b154b161b38493819361839083608386b963b998b380b3b493ba83))).map Grid.toRows)
private def box27702_10_gram33_run0 : Option (Grid 12) := box27702_10_gram33_run0Rows.map Grid.ofRows
private theorem box27702_10_gram33_run0_eq : (box27702_10_gram31_right.bind (run row27702Orientation.signs 29 0xb062b24042a7a263a6533250a4b852b665b365b150b1534152b0b490b06284b154b161b38493819361839083608386b963b998b380b3b493ba83)) = box27702_10_gram33_run0 := by decide +kernel

private theorem box27702_10_gram33_run : box27702_10_gram31_right.bind (run row27702Orientation.signs 29 0xb062b24042a7a263a6533250a4b852b665b365b150b1534152b0b490b06284b154b161b38493819361839083608386b963b998b380b3b493ba83) = box27702_10_gram33_run0 :=
  box27702_10_gram33_run0_eq

def box27702_10_gram33 : Tree 12 := .close 29 0xb062b24042a7a263a6533250a4b852b665b365b150b1534152b0b490b06284b154b161b38493819361839083608386b963b998b380b3b493ba83
private theorem box27702_10_gram33_checked : box27702_10_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram33_run (by decide +kernel)

def box27702_10_gram31 : Tree 12 := .split 3 0x549050b1b031 3 11 (-142643851350888) box27702_10_gram32 box27702_10_gram33
private theorem box27702_10_gram31_checked : box27702_10_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram31_run box27702_10_gram31_left_eq box27702_10_gram31_right_eq box27702_10_gram32_checked box27702_10_gram33_checked

private def box27702_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram30_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_10_gram34_run0 : Option (Grid 12) := box27702_10_gram34_run0Rows.map Grid.ofRows
private theorem box27702_10_gram34_run0_eq : (box27702_10_gram30_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_10_gram34_run0 := by decide +kernel

private theorem box27702_10_gram34_run : box27702_10_gram30_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_10_gram34_run0 :=
  box27702_10_gram34_run0_eq

def box27702_10_gram34 : Tree 12 := .close 1 0xb031
private theorem box27702_10_gram34_checked : box27702_10_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram34_run (by decide +kernel)

def box27702_10_gram30 : Tree 12 := .split 6 0x8091a3b8a6b598b365b391b3 1 11 (85943371418467) box27702_10_gram31 box27702_10_gram34
private theorem box27702_10_gram30_checked : box27702_10_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram30_run box27702_10_gram30_left_eq box27702_10_gram30_right_eq box27702_10_gram31_checked box27702_10_gram34_checked

def box27702_10_gram28 : Tree 12 := .split 2 0x43b1b041 3 11 (-157210231575697) box27702_10_gram29 box27702_10_gram30
private theorem box27702_10_gram28_checked : box27702_10_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram28_run box27702_10_gram28_left_eq box27702_10_gram28_right_eq box27702_10_gram29_checked box27702_10_gram30_checked

def box27702_10_gram2 : Tree 12 := .split 1 0xba53 1 11 (65430820567061) box27702_10_gram3 box27702_10_gram28
theorem box27702_10_gram2_checked : box27702_10_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram2_run box27702_10_gram2_left_eq box27702_10_gram2_right_eq box27702_10_gram3_checked box27702_10_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
