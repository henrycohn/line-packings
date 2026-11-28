module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds

/-! # Gram checks for row 27702 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram1_left.bind (run row27702Orientation.signs 1 0xba53))).map Grid.toRows)
private def box27702_0_gram2_run0 : Option (Grid 12) := box27702_0_gram2_run0Rows.map Grid.ofRows
private theorem box27702_0_gram2_run0_eq : (box27702_0_gram1_left.bind (run row27702Orientation.signs 1 0xba53)) = box27702_0_gram2_run0 := by decide +kernel

private theorem box27702_0_gram2_run : box27702_0_gram1_left.bind (run row27702Orientation.signs 1 0xba53) = box27702_0_gram2_run0 :=
  box27702_0_gram2_run0_eq

private def box27702_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram2_run0 0 0 1 11 (59132926461447) false).map Grid.toRows)
private def box27702_0_gram2_left : Option (Grid 12) := box27702_0_gram2_leftRows.map Grid.ofRows
private theorem box27702_0_gram2_left_eq : splitChild? row27702Orientation.signs box27702_0_gram2_run0 0 0 1 11 (59132926461447) false = box27702_0_gram2_left := by decide +kernel

private def box27702_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram2_run0 0 0 1 11 (59132926461447) true).map Grid.toRows)
private def box27702_0_gram2_right : Option (Grid 12) := box27702_0_gram2_rightRows.map Grid.ofRows
private theorem box27702_0_gram2_right_eq : splitChild? row27702Orientation.signs box27702_0_gram2_run0 0 0 1 11 (59132926461447) true = box27702_0_gram2_right := by decide +kernel

private theorem box27702_0_gram3_run : box27702_0_gram2_left.bind (run row27702Orientation.signs 0 0x0) = box27702_0_gram2_left :=
  run_from_zero row27702Orientation.signs 0 box27702_0_gram2_left

private def box27702_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram2_left 0 0 3 11 (-163309421201131) false).map Grid.toRows)
private def box27702_0_gram3_left : Option (Grid 12) := box27702_0_gram3_leftRows.map Grid.ofRows
private theorem box27702_0_gram3_left_eq : splitChild? row27702Orientation.signs box27702_0_gram2_left 0 0 3 11 (-163309421201131) false = box27702_0_gram3_left := by decide +kernel

private def box27702_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram2_left 0 0 3 11 (-163309421201131) true).map Grid.toRows)
private def box27702_0_gram3_right : Option (Grid 12) := box27702_0_gram3_rightRows.map Grid.ofRows
private theorem box27702_0_gram3_right_eq : splitChild? row27702Orientation.signs box27702_0_gram2_left 0 0 3 11 (-163309421201131) true = box27702_0_gram3_right := by decide +kernel

private def box27702_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram3_left.bind (run row27702Orientation.signs 26 0x6183b06286b998b361b36083986363b9a6b5b3a5a4938093ba83a9b8a3b8b3a598b365b3ba83a3b8ba83a953a3b8b3a8ba5343b1))).map Grid.toRows)
private def box27702_0_gram4_run0 : Option (Grid 12) := box27702_0_gram4_run0Rows.map Grid.ofRows
private theorem box27702_0_gram4_run0_eq : (box27702_0_gram3_left.bind (run row27702Orientation.signs 26 0x6183b06286b998b361b36083986363b9a6b5b3a5a4938093ba83a9b8a3b8b3a598b365b3ba83a3b8ba83a953a3b8b3a8ba5343b1)) = box27702_0_gram4_run0 := by decide +kernel

private theorem box27702_0_gram4_run : box27702_0_gram3_left.bind (run row27702Orientation.signs 26 0x6183b06286b998b361b36083986363b9a6b5b3a5a4938093ba83a9b8a3b8b3a598b365b3ba83a3b8ba83a953a3b8b3a8ba5343b1) = box27702_0_gram4_run0 :=
  box27702_0_gram4_run0_eq

private def box27702_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram4_run0 0 0 1 11 (36371402267678) false).map Grid.toRows)
private def box27702_0_gram4_left : Option (Grid 12) := box27702_0_gram4_leftRows.map Grid.ofRows
private theorem box27702_0_gram4_left_eq : splitChild? row27702Orientation.signs box27702_0_gram4_run0 0 0 1 11 (36371402267678) false = box27702_0_gram4_left := by decide +kernel

private def box27702_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram4_run0 0 0 1 11 (36371402267678) true).map Grid.toRows)
private def box27702_0_gram4_right : Option (Grid 12) := box27702_0_gram4_rightRows.map Grid.ofRows
private theorem box27702_0_gram4_right_eq : splitChild? row27702Orientation.signs box27702_0_gram4_run0 0 0 1 11 (36371402267678) true = box27702_0_gram4_right := by decide +kernel

private def box27702_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram4_left.bind (run row27702Orientation.signs 21 0x42a7a274a263a4b1a2b142b1b26161b021b0b490b260321060b2b062b2612160a1b8608360b280b1b031))).map Grid.toRows)
private def box27702_0_gram5_run0 : Option (Grid 12) := box27702_0_gram5_run0Rows.map Grid.ofRows
private theorem box27702_0_gram5_run0_eq : (box27702_0_gram4_left.bind (run row27702Orientation.signs 21 0x42a7a274a263a4b1a2b142b1b26161b021b0b490b260321060b2b062b2612160a1b8608360b280b1b031)) = box27702_0_gram5_run0 := by decide +kernel

private theorem box27702_0_gram5_run : box27702_0_gram4_left.bind (run row27702Orientation.signs 21 0x42a7a274a263a4b1a2b142b1b26161b021b0b490b260321060b2b062b2612160a1b8608360b280b1b031) = box27702_0_gram5_run0 :=
  box27702_0_gram5_run0_eq

def box27702_0_gram5 : Tree 12 := .close 21 0x42a7a274a263a4b1a2b142b1b26161b021b0b490b260321060b2b062b2612160a1b8608360b280b1b031
private theorem box27702_0_gram5_checked : box27702_0_gram5.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram5_run (by decide +kernel)

private def box27702_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram4_right.bind (run row27702Orientation.signs 8 0xb062b21021b661b3b083608380b1b031))).map Grid.toRows)
private def box27702_0_gram6_run0 : Option (Grid 12) := box27702_0_gram6_run0Rows.map Grid.ofRows
private theorem box27702_0_gram6_run0_eq : (box27702_0_gram4_right.bind (run row27702Orientation.signs 8 0xb062b21021b661b3b083608380b1b031)) = box27702_0_gram6_run0 := by decide +kernel

private theorem box27702_0_gram6_run : box27702_0_gram4_right.bind (run row27702Orientation.signs 8 0xb062b21021b661b3b083608380b1b031) = box27702_0_gram6_run0 :=
  box27702_0_gram6_run0_eq

def box27702_0_gram6 : Tree 12 := .close 8 0xb062b21021b661b3b083608380b1b031
private theorem box27702_0_gram6_checked : box27702_0_gram6.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram6_run (by decide +kernel)

def box27702_0_gram4 : Tree 12 := .split 26 0x6183b06286b998b361b36083986363b9a6b5b3a5a4938093ba83a9b8a3b8b3a598b365b3ba83a3b8ba83a953a3b8b3a8ba5343b1 1 11 (36371402267678) box27702_0_gram5 box27702_0_gram6
private theorem box27702_0_gram4_checked : box27702_0_gram4.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram4_run box27702_0_gram4_left_eq box27702_0_gram4_right_eq box27702_0_gram5_checked box27702_0_gram6_checked

private def box27702_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram3_right.bind (run row27702Orientation.signs 5 0xb08382a38093a3b898b3))).map Grid.toRows)
private def box27702_0_gram7_run0 : Option (Grid 12) := box27702_0_gram7_run0Rows.map Grid.ofRows
private theorem box27702_0_gram7_run0_eq : (box27702_0_gram3_right.bind (run row27702Orientation.signs 5 0xb08382a38093a3b898b3)) = box27702_0_gram7_run0 := by decide +kernel

private theorem box27702_0_gram7_run : box27702_0_gram3_right.bind (run row27702Orientation.signs 5 0xb08382a38093a3b898b3) = box27702_0_gram7_run0 :=
  box27702_0_gram7_run0_eq

private def box27702_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram7_run0 0 0 1 11 (36371402267678) false).map Grid.toRows)
private def box27702_0_gram7_left : Option (Grid 12) := box27702_0_gram7_leftRows.map Grid.ofRows
private theorem box27702_0_gram7_left_eq : splitChild? row27702Orientation.signs box27702_0_gram7_run0 0 0 1 11 (36371402267678) false = box27702_0_gram7_left := by decide +kernel

private def box27702_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram7_run0 0 0 1 11 (36371402267678) true).map Grid.toRows)
private def box27702_0_gram7_right : Option (Grid 12) := box27702_0_gram7_rightRows.map Grid.ofRows
private theorem box27702_0_gram7_right_eq : splitChild? row27702Orientation.signs box27702_0_gram7_run0 0 0 1 11 (36371402267678) true = box27702_0_gram7_right := by decide +kernel

private theorem box27702_0_gram8_run : box27702_0_gram7_left.bind (run row27702Orientation.signs 0 0x0) = box27702_0_gram7_left :=
  run_from_zero row27702Orientation.signs 0 box27702_0_gram7_left

private def box27702_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram7_left 0 0 3 11 (-142885472278973) false).map Grid.toRows)
private def box27702_0_gram8_left : Option (Grid 12) := box27702_0_gram8_leftRows.map Grid.ofRows
private theorem box27702_0_gram8_left_eq : splitChild? row27702Orientation.signs box27702_0_gram7_left 0 0 3 11 (-142885472278973) false = box27702_0_gram8_left := by decide +kernel

private def box27702_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram7_left 0 0 3 11 (-142885472278973) true).map Grid.toRows)
private def box27702_0_gram8_right : Option (Grid 12) := box27702_0_gram8_rightRows.map Grid.ofRows
private theorem box27702_0_gram8_right_eq : splitChild? row27702Orientation.signs box27702_0_gram7_left 0 0 3 11 (-142885472278973) true = box27702_0_gram8_right := by decide +kernel

private def box27702_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram8_left.bind (run row27702Orientation.signs 19 0xb0626083ba83a983a65386b9a3b891b865b38093ba839863a95363b9a3b8a6b598b365b3ba53))).map Grid.toRows)
private def box27702_0_gram9_run0 : Option (Grid 12) := box27702_0_gram9_run0Rows.map Grid.ofRows
private theorem box27702_0_gram9_run0_eq : (box27702_0_gram8_left.bind (run row27702Orientation.signs 19 0xb0626083ba83a983a65386b9a3b891b865b38093ba839863a95363b9a3b8a6b598b365b3ba53)) = box27702_0_gram9_run0 := by decide +kernel

private theorem box27702_0_gram9_run : box27702_0_gram8_left.bind (run row27702Orientation.signs 19 0xb0626083ba83a983a65386b9a3b891b865b38093ba839863a95363b9a3b8a6b598b365b3ba53) = box27702_0_gram9_run0 :=
  box27702_0_gram9_run0_eq

private def box27702_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram9_run0 0 0 1 11 (24990640170794) false).map Grid.toRows)
private def box27702_0_gram9_left : Option (Grid 12) := box27702_0_gram9_leftRows.map Grid.ofRows
private theorem box27702_0_gram9_left_eq : splitChild? row27702Orientation.signs box27702_0_gram9_run0 0 0 1 11 (24990640170794) false = box27702_0_gram9_left := by decide +kernel

private def box27702_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram9_run0 0 0 1 11 (24990640170794) true).map Grid.toRows)
private def box27702_0_gram9_right : Option (Grid 12) := box27702_0_gram9_rightRows.map Grid.ofRows
private theorem box27702_0_gram9_right_eq : splitChild? row27702Orientation.signs box27702_0_gram9_run0 0 0 1 11 (24990640170794) true = box27702_0_gram9_right := by decide +kernel

private def box27702_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram9_left.bind (run row27702Orientation.signs 19 0x42a7a26342b1b26121b0b490a4903210619340b1b26121b0619861b5a09591b3a08350b1b031))).map Grid.toRows)
private def box27702_0_gram10_run0 : Option (Grid 12) := box27702_0_gram10_run0Rows.map Grid.ofRows
private theorem box27702_0_gram10_run0_eq : (box27702_0_gram9_left.bind (run row27702Orientation.signs 19 0x42a7a26342b1b26121b0b490a4903210619340b1b26121b0619861b5a09591b3a08350b1b031)) = box27702_0_gram10_run0 := by decide +kernel

private theorem box27702_0_gram10_run : box27702_0_gram9_left.bind (run row27702Orientation.signs 19 0x42a7a26342b1b26121b0b490a4903210619340b1b26121b0619861b5a09591b3a08350b1b031) = box27702_0_gram10_run0 :=
  box27702_0_gram10_run0_eq

def box27702_0_gram10 : Tree 12 := .close 19 0x42a7a26342b1b26121b0b490a4903210619340b1b26121b0619861b5a09591b3a08350b1b031
private theorem box27702_0_gram10_checked : box27702_0_gram10.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram10_run (by decide +kernel)

private def box27702_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram9_right.bind (run row27702Orientation.signs 26 0xb42042a7a263a2b140b1b26121b0b490a4903210619340b1b261a09591b3619391b021b0b062a1b561b3a083608380b150b1b031))).map Grid.toRows)
private def box27702_0_gram11_run0 : Option (Grid 12) := box27702_0_gram11_run0Rows.map Grid.ofRows
private theorem box27702_0_gram11_run0_eq : (box27702_0_gram9_right.bind (run row27702Orientation.signs 26 0xb42042a7a263a2b140b1b26121b0b490a4903210619340b1b261a09591b3619391b021b0b062a1b561b3a083608380b150b1b031)) = box27702_0_gram11_run0 := by decide +kernel

private theorem box27702_0_gram11_run : box27702_0_gram9_right.bind (run row27702Orientation.signs 26 0xb42042a7a263a2b140b1b26121b0b490a4903210619340b1b261a09591b3619391b021b0b062a1b561b3a083608380b150b1b031) = box27702_0_gram11_run0 :=
  box27702_0_gram11_run0_eq

def box27702_0_gram11 : Tree 12 := .close 26 0xb42042a7a263a2b140b1b26121b0b490a4903210619340b1b261a09591b3619391b021b0b062a1b561b3a083608380b150b1b031
private theorem box27702_0_gram11_checked : box27702_0_gram11.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram11_run (by decide +kernel)

def box27702_0_gram9 : Tree 12 := .split 19 0xb0626083ba83a983a65386b9a3b891b865b38093ba839863a95363b9a3b8a6b598b365b3ba53 1 11 (24990640170794) box27702_0_gram10 box27702_0_gram11
private theorem box27702_0_gram9_checked : box27702_0_gram9.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram9_run box27702_0_gram9_left_eq box27702_0_gram9_right_eq box27702_0_gram10_checked box27702_0_gram11_checked

private def box27702_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram8_right.bind (run row27702Orientation.signs 21 0x42a7a4b3a28382b142b132b1b2612130816361323261321061b321b063b9619464b391b3914343b1b031))).map Grid.toRows)
private def box27702_0_gram12_run0 : Option (Grid 12) := box27702_0_gram12_run0Rows.map Grid.ofRows
private theorem box27702_0_gram12_run0_eq : (box27702_0_gram8_right.bind (run row27702Orientation.signs 21 0x42a7a4b3a28382b142b132b1b2612130816361323261321061b321b063b9619464b391b3914343b1b031)) = box27702_0_gram12_run0 := by decide +kernel

private theorem box27702_0_gram12_run : box27702_0_gram8_right.bind (run row27702Orientation.signs 21 0x42a7a4b3a28382b142b132b1b2612130816361323261321061b321b063b9619464b391b3914343b1b031) = box27702_0_gram12_run0 :=
  box27702_0_gram12_run0_eq

def box27702_0_gram12 : Tree 12 := .close 21 0x42a7a4b3a28382b142b132b1b2612130816361323261321061b321b063b9619464b391b3914343b1b031
private theorem box27702_0_gram12_checked : box27702_0_gram12.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram12_run (by decide +kernel)

def box27702_0_gram8 : Tree 12 := .split 0 0x0 3 11 (-142885472278973) box27702_0_gram9 box27702_0_gram12
private theorem box27702_0_gram8_checked : box27702_0_gram8.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram8_run box27702_0_gram8_left_eq box27702_0_gram8_right_eq box27702_0_gram9_checked box27702_0_gram12_checked

private theorem box27702_0_gram13_run : box27702_0_gram7_right.bind (run row27702Orientation.signs 0 0x0) = box27702_0_gram7_right :=
  run_from_zero row27702Orientation.signs 0 box27702_0_gram7_right

private def box27702_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram7_right 0 0 3 11 (-142885472278973) false).map Grid.toRows)
private def box27702_0_gram13_left : Option (Grid 12) := box27702_0_gram13_leftRows.map Grid.ofRows
private theorem box27702_0_gram13_left_eq : splitChild? row27702Orientation.signs box27702_0_gram7_right 0 0 3 11 (-142885472278973) false = box27702_0_gram13_left := by decide +kernel

private def box27702_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram7_right 0 0 3 11 (-142885472278973) true).map Grid.toRows)
private def box27702_0_gram13_right : Option (Grid 12) := box27702_0_gram13_rightRows.map Grid.ofRows
private theorem box27702_0_gram13_right_eq : splitChild? row27702Orientation.signs box27702_0_gram7_right 0 0 3 11 (-142885472278973) true = box27702_0_gram13_right := by decide +kernel

private def box27702_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram13_left.bind (run row27702Orientation.signs 28 0xb062608380b1b062608380b1b0626183608380b150b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b365b391b3ba53b031))).map Grid.toRows)
private def box27702_0_gram14_run0 : Option (Grid 12) := box27702_0_gram14_run0Rows.map Grid.ofRows
private theorem box27702_0_gram14_run0_eq : (box27702_0_gram13_left.bind (run row27702Orientation.signs 28 0xb062608380b1b062608380b1b0626183608380b150b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b365b391b3ba53b031)) = box27702_0_gram14_run0 := by decide +kernel

private theorem box27702_0_gram14_run : box27702_0_gram13_left.bind (run row27702Orientation.signs 28 0xb062608380b1b062608380b1b0626183608380b150b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b365b391b3ba53b031) = box27702_0_gram14_run0 :=
  box27702_0_gram14_run0_eq

private def box27702_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram14_run0 0 0 1 11 (47752164364562) false).map Grid.toRows)
private def box27702_0_gram14_left : Option (Grid 12) := box27702_0_gram14_leftRows.map Grid.ofRows
private theorem box27702_0_gram14_left_eq : splitChild? row27702Orientation.signs box27702_0_gram14_run0 0 0 1 11 (47752164364562) false = box27702_0_gram14_left := by decide +kernel

private def box27702_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram14_run0 0 0 1 11 (47752164364562) true).map Grid.toRows)
private def box27702_0_gram14_right : Option (Grid 12) := box27702_0_gram14_rightRows.map Grid.ofRows
private theorem box27702_0_gram14_right_eq : splitChild? row27702Orientation.signs box27702_0_gram14_run0 0 0 1 11 (47752164364562) true = box27702_0_gram14_right := by decide +kernel

private def box27702_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram14_left.bind (run row27702Orientation.signs 28 0xb42142b021b0b240b42042a7a493a263a953a653a253b06240b1b261534152b021b03210608354b143b180b150b1b261b03121b0b4905490))).map Grid.toRows)
private def box27702_0_gram15_run0 : Option (Grid 12) := box27702_0_gram15_run0Rows.map Grid.ofRows
private theorem box27702_0_gram15_run0_eq : (box27702_0_gram14_left.bind (run row27702Orientation.signs 28 0xb42142b021b0b240b42042a7a493a263a953a653a253b06240b1b261534152b021b03210608354b143b180b150b1b261b03121b0b4905490)) = box27702_0_gram15_run0 := by decide +kernel

private theorem box27702_0_gram15_run : box27702_0_gram14_left.bind (run row27702Orientation.signs 28 0xb42142b021b0b240b42042a7a493a263a953a653a253b06240b1b261534152b021b03210608354b143b180b150b1b261b03121b0b4905490) = box27702_0_gram15_run0 :=
  box27702_0_gram15_run0_eq

def box27702_0_gram15 : Tree 12 := .close 28 0xb42142b021b0b240b42042a7a493a263a953a653a253b06240b1b261534152b021b03210608354b143b180b150b1b261b03121b0b4905490
private theorem box27702_0_gram15_checked : box27702_0_gram15.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram15_run (by decide +kernel)

private def box27702_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram14_right.bind (run row27702Orientation.signs 32 0xa274a493a263a953a653a472a63265b1a2b1ba81b2615341423195b042b061b021b0b490b260321021b6a1b561b36083a65360b254b143b180b150b1b261b03121b05490))).map Grid.toRows)
private def box27702_0_gram16_run0 : Option (Grid 12) := box27702_0_gram16_run0Rows.map Grid.ofRows
private theorem box27702_0_gram16_run0_eq : (box27702_0_gram14_right.bind (run row27702Orientation.signs 32 0xa274a493a263a953a653a472a63265b1a2b1ba81b2615341423195b042b061b021b0b490b260321021b6a1b561b36083a65360b254b143b180b150b1b261b03121b05490)) = box27702_0_gram16_run0 := by decide +kernel

private def box27702_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram16_run0.bind (run row27702Orientation.signs 2 0xa274a493))).map Grid.toRows)
private def box27702_0_gram16_run32 : Option (Grid 12) := box27702_0_gram16_run32Rows.map Grid.ofRows
private theorem box27702_0_gram16_run32_eq : (box27702_0_gram16_run0.bind (run row27702Orientation.signs 2 0xa274a493)) = box27702_0_gram16_run32 := by decide +kernel

private theorem box27702_0_gram16_run : box27702_0_gram14_right.bind (run row27702Orientation.signs 34 0xa274a493a263a953a653a472a63265b1a2b1ba81b2615341423195b042b061b021b0b490b260321021b6a1b561b36083a65360b254b143b180b150b1b261b03121b05490) = box27702_0_gram16_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xa274a493a263a953a653a472a63265b1a2b1ba81b2615341423195b042b061b021b0b490b260321021b6a1b561b36083a65360b254b143b180b150b1b261b03121b05490 box27702_0_gram16_run0_eq (box27702_0_gram16_run32_eq)

def box27702_0_gram16 : Tree 12 := .close 34 0xa274a493a263a953a653a472a63265b1a2b1ba81b2615341423195b042b061b021b0b490b260321021b6a1b561b36083a65360b254b143b180b150b1b261b03121b05490
private theorem box27702_0_gram16_checked : box27702_0_gram16.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram16_run (by decide +kernel)

def box27702_0_gram14 : Tree 12 := .split 28 0xb062608380b1b062608380b1b0626183608380b150b186b9a3b865b361b3ba83a983b0839863809163b9a3b8a6b598b365b391b3ba53b031 1 11 (47752164364562) box27702_0_gram15 box27702_0_gram16
private theorem box27702_0_gram14_checked : box27702_0_gram14.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram14_run box27702_0_gram14_left_eq box27702_0_gram14_right_eq box27702_0_gram15_checked box27702_0_gram16_checked

private def box27702_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram13_right.bind (run row27702Orientation.signs 5 0xb08361b3809363b998b3))).map Grid.toRows)
private def box27702_0_gram17_run0 : Option (Grid 12) := box27702_0_gram17_run0Rows.map Grid.ofRows
private theorem box27702_0_gram17_run0_eq : (box27702_0_gram13_right.bind (run row27702Orientation.signs 5 0xb08361b3809363b998b3)) = box27702_0_gram17_run0 := by decide +kernel

private theorem box27702_0_gram17_run : box27702_0_gram13_right.bind (run row27702Orientation.signs 5 0xb08361b3809363b998b3) = box27702_0_gram17_run0 :=
  box27702_0_gram17_run0_eq

private def box27702_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram17_run0 0 0 1 11 (47752164364562) false).map Grid.toRows)
private def box27702_0_gram17_left : Option (Grid 12) := box27702_0_gram17_leftRows.map Grid.ofRows
private theorem box27702_0_gram17_left_eq : splitChild? row27702Orientation.signs box27702_0_gram17_run0 0 0 1 11 (47752164364562) false = box27702_0_gram17_left := by decide +kernel

private def box27702_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram17_run0 0 0 1 11 (47752164364562) true).map Grid.toRows)
private def box27702_0_gram17_right : Option (Grid 12) := box27702_0_gram17_rightRows.map Grid.ofRows
private theorem box27702_0_gram17_right_eq : splitChild? row27702Orientation.signs box27702_0_gram17_run0 0 0 1 11 (47752164364562) true = box27702_0_gram17_right := by decide +kernel

private def box27702_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram17_left.bind (run row27702Orientation.signs 18 0x42a7a25352b152b042b021b0b263b261321061b991b321b091b8a4b343b150b140b1b031))).map Grid.toRows)
private def box27702_0_gram18_run0 : Option (Grid 12) := box27702_0_gram18_run0Rows.map Grid.ofRows
private theorem box27702_0_gram18_run0_eq : (box27702_0_gram17_left.bind (run row27702Orientation.signs 18 0x42a7a25352b152b042b021b0b263b261321061b991b321b091b8a4b343b150b140b1b031)) = box27702_0_gram18_run0 := by decide +kernel

private theorem box27702_0_gram18_run : box27702_0_gram17_left.bind (run row27702Orientation.signs 18 0x42a7a25352b152b042b021b0b263b261321061b991b321b091b8a4b343b150b140b1b031) = box27702_0_gram18_run0 :=
  box27702_0_gram18_run0_eq

def box27702_0_gram18 : Tree 12 := .close 18 0x42a7a25352b152b042b021b0b263b261321061b991b321b091b8a4b343b150b140b1b031
private theorem box27702_0_gram18_checked : box27702_0_gram18.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram18_run (by decide +kernel)

private def box27702_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram17_right.bind (run row27702Orientation.signs 11 0x856365b3534154b154908493b08343b180b150b1b031))).map Grid.toRows)
private def box27702_0_gram19_run0 : Option (Grid 12) := box27702_0_gram19_run0Rows.map Grid.ofRows
private theorem box27702_0_gram19_run0_eq : (box27702_0_gram17_right.bind (run row27702Orientation.signs 11 0x856365b3534154b154908493b08343b180b150b1b031)) = box27702_0_gram19_run0 := by decide +kernel

private theorem box27702_0_gram19_run : box27702_0_gram17_right.bind (run row27702Orientation.signs 11 0x856365b3534154b154908493b08343b180b150b1b031) = box27702_0_gram19_run0 :=
  box27702_0_gram19_run0_eq

private def box27702_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram19_run0 0 0 3 11 (-132673497817894) false).map Grid.toRows)
private def box27702_0_gram19_left : Option (Grid 12) := box27702_0_gram19_leftRows.map Grid.ofRows
private theorem box27702_0_gram19_left_eq : splitChild? row27702Orientation.signs box27702_0_gram19_run0 0 0 3 11 (-132673497817894) false = box27702_0_gram19_left := by decide +kernel

private def box27702_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram19_run0 0 0 3 11 (-132673497817894) true).map Grid.toRows)
private def box27702_0_gram19_right : Option (Grid 12) := box27702_0_gram19_rightRows.map Grid.ofRows
private theorem box27702_0_gram19_right_eq : splitChild? row27702Orientation.signs box27702_0_gram19_run0 0 0 3 11 (-132673497817894) true = box27702_0_gram19_right := by decide +kernel

private def box27702_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram19_left.bind (run row27702Orientation.signs 31 0xb42042a7b263b062a2b140b1b2612160321061b9a4b8a1b5ba8591b361b385936083ba5385b184b180b191b021b0b49086b963b998b381b3905350b1b031))).map Grid.toRows)
private def box27702_0_gram20_run0 : Option (Grid 12) := box27702_0_gram20_run0Rows.map Grid.ofRows
private theorem box27702_0_gram20_run0_eq : (box27702_0_gram19_left.bind (run row27702Orientation.signs 31 0xb42042a7b263b062a2b140b1b2612160321061b9a4b8a1b5ba8591b361b385936083ba5385b184b180b191b021b0b49086b963b998b381b3905350b1b031)) = box27702_0_gram20_run0 := by decide +kernel

private theorem box27702_0_gram20_run : box27702_0_gram19_left.bind (run row27702Orientation.signs 31 0xb42042a7b263b062a2b140b1b2612160321061b9a4b8a1b5ba8591b361b385936083ba5385b184b180b191b021b0b49086b963b998b381b3905350b1b031) = box27702_0_gram20_run0 :=
  box27702_0_gram20_run0_eq

def box27702_0_gram20 : Tree 12 := .close 31 0xb42042a7b263b062a2b140b1b2612160321061b9a4b8a1b5ba8591b361b385936083ba5385b184b180b191b021b0b49086b963b998b381b3905350b1b031
private theorem box27702_0_gram20_checked : box27702_0_gram20.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram20_run (by decide +kernel)

private def box27702_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram19_right.bind (run row27702Orientation.signs 21 0xb054b4a354a3a47243b1a2b142b1b26121b0b49042a7a1b561b565b3a4b3ba53905353b143b150b1b031))).map Grid.toRows)
private def box27702_0_gram21_run0 : Option (Grid 12) := box27702_0_gram21_run0Rows.map Grid.ofRows
private theorem box27702_0_gram21_run0_eq : (box27702_0_gram19_right.bind (run row27702Orientation.signs 21 0xb054b4a354a3a47243b1a2b142b1b26121b0b49042a7a1b561b565b3a4b3ba53905353b143b150b1b031)) = box27702_0_gram21_run0 := by decide +kernel

private theorem box27702_0_gram21_run : box27702_0_gram19_right.bind (run row27702Orientation.signs 21 0xb054b4a354a3a47243b1a2b142b1b26121b0b49042a7a1b561b565b3a4b3ba53905353b143b150b1b031) = box27702_0_gram21_run0 :=
  box27702_0_gram21_run0_eq

def box27702_0_gram21 : Tree 12 := .close 21 0xb054b4a354a3a47243b1a2b142b1b26121b0b49042a7a1b561b565b3a4b3ba53905353b143b150b1b031
private theorem box27702_0_gram21_checked : box27702_0_gram21.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram21_run (by decide +kernel)

def box27702_0_gram19 : Tree 12 := .split 11 0x856365b3534154b154908493b08343b180b150b1b031 3 11 (-132673497817894) box27702_0_gram20 box27702_0_gram21
private theorem box27702_0_gram19_checked : box27702_0_gram19.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram19_run box27702_0_gram19_left_eq box27702_0_gram19_right_eq box27702_0_gram20_checked box27702_0_gram21_checked

def box27702_0_gram17 : Tree 12 := .split 5 0xb08361b3809363b998b3 1 11 (47752164364562) box27702_0_gram18 box27702_0_gram19
private theorem box27702_0_gram17_checked : box27702_0_gram17.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram17_run box27702_0_gram17_left_eq box27702_0_gram17_right_eq box27702_0_gram18_checked box27702_0_gram19_checked

def box27702_0_gram13 : Tree 12 := .split 0 0x0 3 11 (-142885472278973) box27702_0_gram14 box27702_0_gram17
private theorem box27702_0_gram13_checked : box27702_0_gram13.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram13_run box27702_0_gram13_left_eq box27702_0_gram13_right_eq box27702_0_gram14_checked box27702_0_gram17_checked

def box27702_0_gram7 : Tree 12 := .split 5 0xb08382a38093a3b898b3 1 11 (36371402267678) box27702_0_gram8 box27702_0_gram13
private theorem box27702_0_gram7_checked : box27702_0_gram7.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram7_run box27702_0_gram7_left_eq box27702_0_gram7_right_eq box27702_0_gram8_checked box27702_0_gram13_checked

def box27702_0_gram3 : Tree 12 := .split 0 0x0 3 11 (-163309421201131) box27702_0_gram4 box27702_0_gram7
private theorem box27702_0_gram3_checked : box27702_0_gram3.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram3_run box27702_0_gram3_left_eq box27702_0_gram3_right_eq box27702_0_gram4_checked box27702_0_gram7_checked

private def box27702_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram2_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_0_gram22_run0 : Option (Grid 12) := box27702_0_gram22_run0Rows.map Grid.ofRows
private theorem box27702_0_gram22_run0_eq : (box27702_0_gram2_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_0_gram22_run0 := by decide +kernel

private theorem box27702_0_gram22_run : box27702_0_gram2_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_0_gram22_run0 :=
  box27702_0_gram22_run0_eq

private def box27702_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram22_run0 0 0 3 11 (-159791916142635) false).map Grid.toRows)
private def box27702_0_gram22_left : Option (Grid 12) := box27702_0_gram22_leftRows.map Grid.ofRows
private theorem box27702_0_gram22_left_eq : splitChild? row27702Orientation.signs box27702_0_gram22_run0 0 0 3 11 (-159791916142635) false = box27702_0_gram22_left := by decide +kernel

private def box27702_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram22_run0 0 0 3 11 (-159791916142635) true).map Grid.toRows)
private def box27702_0_gram22_right : Option (Grid 12) := box27702_0_gram22_rightRows.map Grid.ofRows
private theorem box27702_0_gram22_right_eq : splitChild? row27702Orientation.signs box27702_0_gram22_run0 0 0 3 11 (-159791916142635) true = box27702_0_gram22_right := by decide +kernel

private def box27702_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram22_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_0_gram23_run0 : Option (Grid 12) := box27702_0_gram23_run0Rows.map Grid.ofRows
private theorem box27702_0_gram23_run0_eq : (box27702_0_gram22_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_0_gram23_run0 := by decide +kernel

private theorem box27702_0_gram23_run : box27702_0_gram22_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_0_gram23_run0 :=
  box27702_0_gram23_run0_eq

def box27702_0_gram23 : Tree 12 := .close 1 0xb031
private theorem box27702_0_gram23_checked : box27702_0_gram23.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram23_run (by decide +kernel)

private def box27702_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram22_right.bind (run row27702Orientation.signs 2 0x63b9a3b8))).map Grid.toRows)
private def box27702_0_gram24_run0 : Option (Grid 12) := box27702_0_gram24_run0Rows.map Grid.ofRows
private theorem box27702_0_gram24_run0_eq : (box27702_0_gram22_right.bind (run row27702Orientation.signs 2 0x63b9a3b8)) = box27702_0_gram24_run0 := by decide +kernel

private theorem box27702_0_gram24_run : box27702_0_gram22_right.bind (run row27702Orientation.signs 2 0x63b9a3b8) = box27702_0_gram24_run0 :=
  box27702_0_gram24_run0_eq

private def box27702_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram24_run0 0 0 1 11 (81894450655215) false).map Grid.toRows)
private def box27702_0_gram24_left : Option (Grid 12) := box27702_0_gram24_leftRows.map Grid.ofRows
private theorem box27702_0_gram24_left_eq : splitChild? row27702Orientation.signs box27702_0_gram24_run0 0 0 1 11 (81894450655215) false = box27702_0_gram24_left := by decide +kernel

private def box27702_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram24_run0 0 0 1 11 (81894450655215) true).map Grid.toRows)
private def box27702_0_gram24_right : Option (Grid 12) := box27702_0_gram24_rightRows.map Grid.ofRows
private theorem box27702_0_gram24_right_eq : splitChild? row27702Orientation.signs box27702_0_gram24_run0 0 0 1 11 (81894450655215) true = box27702_0_gram24_right := by decide +kernel

private def box27702_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram24_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_0_gram25_run0 : Option (Grid 12) := box27702_0_gram25_run0Rows.map Grid.ofRows
private theorem box27702_0_gram25_run0_eq : (box27702_0_gram24_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_0_gram25_run0 := by decide +kernel

private theorem box27702_0_gram25_run : box27702_0_gram24_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_0_gram25_run0 :=
  box27702_0_gram25_run0_eq

private def box27702_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram25_run0 0 0 3 11 (-141126719749725) false).map Grid.toRows)
private def box27702_0_gram25_left : Option (Grid 12) := box27702_0_gram25_leftRows.map Grid.ofRows
private theorem box27702_0_gram25_left_eq : splitChild? row27702Orientation.signs box27702_0_gram25_run0 0 0 3 11 (-141126719749725) false = box27702_0_gram25_left := by decide +kernel

private def box27702_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram25_run0 0 0 3 11 (-141126719749725) true).map Grid.toRows)
private def box27702_0_gram25_right : Option (Grid 12) := box27702_0_gram25_rightRows.map Grid.ofRows
private theorem box27702_0_gram25_right_eq : splitChild? row27702Orientation.signs box27702_0_gram25_run0 0 0 3 11 (-141126719749725) true = box27702_0_gram25_right := by decide +kernel

private def box27702_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram25_left.bind (run row27702Orientation.signs 10 0x321032b992b6b29692b3b2632130321021b661b3))).map Grid.toRows)
private def box27702_0_gram26_run0 : Option (Grid 12) := box27702_0_gram26_run0Rows.map Grid.ofRows
private theorem box27702_0_gram26_run0_eq : (box27702_0_gram25_left.bind (run row27702Orientation.signs 10 0x321032b992b6b29692b3b2632130321021b661b3)) = box27702_0_gram26_run0 := by decide +kernel

private theorem box27702_0_gram26_run : box27702_0_gram25_left.bind (run row27702Orientation.signs 10 0x321032b992b6b29692b3b2632130321021b661b3) = box27702_0_gram26_run0 :=
  box27702_0_gram26_run0_eq

def box27702_0_gram26 : Tree 12 := .close 10 0x321032b992b6b29692b3b2632130321021b661b3
private theorem box27702_0_gram26_checked : box27702_0_gram26.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram26_run (by decide +kernel)

private def box27702_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram25_right.bind (run row27702Orientation.signs 11 0xb06260838493809186b963b9a6b598b365b391b3ba83))).map Grid.toRows)
private def box27702_0_gram27_run0 : Option (Grid 12) := box27702_0_gram27_run0Rows.map Grid.ofRows
private theorem box27702_0_gram27_run0_eq : (box27702_0_gram25_right.bind (run row27702Orientation.signs 11 0xb06260838493809186b963b9a6b598b365b391b3ba83)) = box27702_0_gram27_run0 := by decide +kernel

private theorem box27702_0_gram27_run : box27702_0_gram25_right.bind (run row27702Orientation.signs 11 0xb06260838493809186b963b9a6b598b365b391b3ba83) = box27702_0_gram27_run0 :=
  box27702_0_gram27_run0_eq

private def box27702_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram27_run0 0 0 1 11 (70513688558331) false).map Grid.toRows)
private def box27702_0_gram27_left : Option (Grid 12) := box27702_0_gram27_leftRows.map Grid.ofRows
private theorem box27702_0_gram27_left_eq : splitChild? row27702Orientation.signs box27702_0_gram27_run0 0 0 1 11 (70513688558331) false = box27702_0_gram27_left := by decide +kernel

private def box27702_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram27_run0 0 0 1 11 (70513688558331) true).map Grid.toRows)
private def box27702_0_gram27_right : Option (Grid 12) := box27702_0_gram27_rightRows.map Grid.ofRows
private theorem box27702_0_gram27_right_eq : splitChild? row27702Orientation.signs box27702_0_gram27_run0 0 0 1 11 (70513688558331) true = box27702_0_gram27_right := by decide +kernel

private def box27702_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram27_left.bind (run row27702Orientation.signs 5 0xb062608380b150b1b031))).map Grid.toRows)
private def box27702_0_gram28_run0 : Option (Grid 12) := box27702_0_gram28_run0Rows.map Grid.ofRows
private theorem box27702_0_gram28_run0_eq : (box27702_0_gram27_left.bind (run row27702Orientation.signs 5 0xb062608380b150b1b031)) = box27702_0_gram28_run0 := by decide +kernel

private theorem box27702_0_gram28_run : box27702_0_gram27_left.bind (run row27702Orientation.signs 5 0xb062608380b150b1b031) = box27702_0_gram28_run0 :=
  box27702_0_gram28_run0_eq

private def box27702_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram28_run0 0 0 3 11 (-131794121553270) false).map Grid.toRows)
private def box27702_0_gram28_left : Option (Grid 12) := box27702_0_gram28_leftRows.map Grid.ofRows
private theorem box27702_0_gram28_left_eq : splitChild? row27702Orientation.signs box27702_0_gram28_run0 0 0 3 11 (-131794121553270) false = box27702_0_gram28_left := by decide +kernel

private def box27702_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram28_run0 0 0 3 11 (-131794121553270) true).map Grid.toRows)
private def box27702_0_gram28_right : Option (Grid 12) := box27702_0_gram28_rightRows.map Grid.ofRows
private theorem box27702_0_gram28_right_eq : splitChild? row27702Orientation.signs box27702_0_gram28_run0 0 0 3 11 (-131794121553270) true = box27702_0_gram28_right := by decide +kernel

private def box27702_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram28_left.bind (run row27702Orientation.signs 13 0x312032b992b621b661b3b263325063b952b665b350b1b03152b0))).map Grid.toRows)
private def box27702_0_gram29_run0 : Option (Grid 12) := box27702_0_gram29_run0Rows.map Grid.ofRows
private theorem box27702_0_gram29_run0_eq : (box27702_0_gram28_left.bind (run row27702Orientation.signs 13 0x312032b992b621b661b3b263325063b952b665b350b1b03152b0)) = box27702_0_gram29_run0 := by decide +kernel

private theorem box27702_0_gram29_run : box27702_0_gram28_left.bind (run row27702Orientation.signs 13 0x312032b992b621b661b3b263325063b952b665b350b1b03152b0) = box27702_0_gram29_run0 :=
  box27702_0_gram29_run0_eq

def box27702_0_gram29 : Tree 12 := .close 13 0x312032b992b621b661b3b263325063b952b665b350b1b03152b0
private theorem box27702_0_gram29_checked : box27702_0_gram29.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram29_run (by decide +kernel)

private def box27702_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7a4b3a263a653a253a2b1b261321052b6a1b561b361835263ba53534152b021b086b365b381b354b1b031))).map Grid.toRows)
private def box27702_0_gram30_run0 : Option (Grid 12) := box27702_0_gram30_run0Rows.map Grid.ofRows
private theorem box27702_0_gram30_run0_eq : (box27702_0_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7a4b3a263a653a253a2b1b261321052b6a1b561b361835263ba53534152b021b086b365b381b354b1b031)) = box27702_0_gram30_run0 := by decide +kernel

private theorem box27702_0_gram30_run : box27702_0_gram28_right.bind (run row27702Orientation.signs 23 0xb42042a7a4b3a263a653a253a2b1b261321052b6a1b561b361835263ba53534152b021b086b365b381b354b1b031) = box27702_0_gram30_run0 :=
  box27702_0_gram30_run0_eq

def box27702_0_gram30 : Tree 12 := .close 23 0xb42042a7a4b3a263a653a253a2b1b261321052b6a1b561b361835263ba53534152b021b086b365b381b354b1b031
private theorem box27702_0_gram30_checked : box27702_0_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram30_run (by decide +kernel)

def box27702_0_gram28 : Tree 12 := .split 5 0xb062608380b150b1b031 3 11 (-131794121553270) box27702_0_gram29 box27702_0_gram30
private theorem box27702_0_gram28_checked : box27702_0_gram28.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram28_run box27702_0_gram28_left_eq box27702_0_gram28_right_eq box27702_0_gram29_checked box27702_0_gram30_checked

private def box27702_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram27_right.bind (run row27702Orientation.signs 26 0xb42042a7a263a2533250a4b8a65384b150b152b0b49052b665b381939083b062ba815341a1b591b380b3608354b180b150b1b031))).map Grid.toRows)
private def box27702_0_gram31_run0 : Option (Grid 12) := box27702_0_gram31_run0Rows.map Grid.ofRows
private theorem box27702_0_gram31_run0_eq : (box27702_0_gram27_right.bind (run row27702Orientation.signs 26 0xb42042a7a263a2533250a4b8a65384b150b152b0b49052b665b381939083b062ba815341a1b591b380b3608354b180b150b1b031)) = box27702_0_gram31_run0 := by decide +kernel

private theorem box27702_0_gram31_run : box27702_0_gram27_right.bind (run row27702Orientation.signs 26 0xb42042a7a263a2533250a4b8a65384b150b152b0b49052b665b381939083b062ba815341a1b591b380b3608354b180b150b1b031) = box27702_0_gram31_run0 :=
  box27702_0_gram31_run0_eq

def box27702_0_gram31 : Tree 12 := .close 26 0xb42042a7a263a2533250a4b8a65384b150b152b0b49052b665b381939083b062ba815341a1b591b380b3608354b180b150b1b031
private theorem box27702_0_gram31_checked : box27702_0_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram31_run (by decide +kernel)

def box27702_0_gram27 : Tree 12 := .split 11 0xb06260838493809186b963b9a6b598b365b391b3ba83 1 11 (70513688558331) box27702_0_gram28 box27702_0_gram31
private theorem box27702_0_gram27_checked : box27702_0_gram27.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram27_run box27702_0_gram27_left_eq box27702_0_gram27_right_eq box27702_0_gram28_checked box27702_0_gram31_checked

def box27702_0_gram25 : Tree 12 := .split 1 0x43b1 3 11 (-141126719749725) box27702_0_gram26 box27702_0_gram27
private theorem box27702_0_gram25_checked : box27702_0_gram25.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram25_run box27702_0_gram25_left_eq box27702_0_gram25_right_eq box27702_0_gram26_checked box27702_0_gram27_checked

private def box27702_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram24_right.bind (run row27702Orientation.signs 2 0x21b661b3))).map Grid.toRows)
private def box27702_0_gram32_run0 : Option (Grid 12) := box27702_0_gram32_run0Rows.map Grid.ofRows
private theorem box27702_0_gram32_run0_eq : (box27702_0_gram24_right.bind (run row27702Orientation.signs 2 0x21b661b3)) = box27702_0_gram32_run0 := by decide +kernel

private theorem box27702_0_gram32_run : box27702_0_gram24_right.bind (run row27702Orientation.signs 2 0x21b661b3) = box27702_0_gram32_run0 :=
  box27702_0_gram32_run0_eq

private def box27702_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram32_run0 0 0 3 11 (-140964615125299) false).map Grid.toRows)
private def box27702_0_gram32_left : Option (Grid 12) := box27702_0_gram32_leftRows.map Grid.ofRows
private theorem box27702_0_gram32_left_eq : splitChild? row27702Orientation.signs box27702_0_gram32_run0 0 0 3 11 (-140964615125299) false = box27702_0_gram32_left := by decide +kernel

private def box27702_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram32_run0 0 0 3 11 (-140964615125299) true).map Grid.toRows)
private def box27702_0_gram32_right : Option (Grid 12) := box27702_0_gram32_rightRows.map Grid.ofRows
private theorem box27702_0_gram32_right_eq : splitChild? row27702Orientation.signs box27702_0_gram32_run0 0 0 3 11 (-140964615125299) true = box27702_0_gram32_right := by decide +kernel

private def box27702_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram32_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_0_gram33_run0 : Option (Grid 12) := box27702_0_gram33_run0Rows.map Grid.ofRows
private theorem box27702_0_gram33_run0_eq : (box27702_0_gram32_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_0_gram33_run0 := by decide +kernel

private theorem box27702_0_gram33_run : box27702_0_gram32_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_0_gram33_run0 :=
  box27702_0_gram33_run0_eq

def box27702_0_gram33 : Tree 12 := .close 1 0xb031
private theorem box27702_0_gram33_checked : box27702_0_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram33_run (by decide +kernel)

private def box27702_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram32_right.bind (run row27702Orientation.signs 12 0x312032b992b621b661b3b263321063b921b661b321303210))).map Grid.toRows)
private def box27702_0_gram34_run0 : Option (Grid 12) := box27702_0_gram34_run0Rows.map Grid.ofRows
private theorem box27702_0_gram34_run0_eq : (box27702_0_gram32_right.bind (run row27702Orientation.signs 12 0x312032b992b621b661b3b263321063b921b661b321303210)) = box27702_0_gram34_run0 := by decide +kernel

private theorem box27702_0_gram34_run : box27702_0_gram32_right.bind (run row27702Orientation.signs 12 0x312032b992b621b661b3b263321063b921b661b321303210) = box27702_0_gram34_run0 :=
  box27702_0_gram34_run0_eq

def box27702_0_gram34 : Tree 12 := .close 12 0x312032b992b621b661b3b263321063b921b661b321303210
private theorem box27702_0_gram34_checked : box27702_0_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram34_run (by decide +kernel)

def box27702_0_gram32 : Tree 12 := .split 2 0x21b661b3 3 11 (-140964615125299) box27702_0_gram33 box27702_0_gram34
private theorem box27702_0_gram32_checked : box27702_0_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram32_run box27702_0_gram32_left_eq box27702_0_gram32_right_eq box27702_0_gram33_checked box27702_0_gram34_checked

def box27702_0_gram24 : Tree 12 := .split 2 0x63b9a3b8 1 11 (81894450655215) box27702_0_gram25 box27702_0_gram32
private theorem box27702_0_gram24_checked : box27702_0_gram24.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram24_run box27702_0_gram24_left_eq box27702_0_gram24_right_eq box27702_0_gram25_checked box27702_0_gram32_checked

def box27702_0_gram22 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-159791916142635) box27702_0_gram23 box27702_0_gram24
private theorem box27702_0_gram22_checked : box27702_0_gram22.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram22_run box27702_0_gram22_left_eq box27702_0_gram22_right_eq box27702_0_gram23_checked box27702_0_gram24_checked

def box27702_0_gram2 : Tree 12 := .split 1 0xba53 1 11 (59132926461447) box27702_0_gram3 box27702_0_gram22
theorem box27702_0_gram2_checked : box27702_0_gram2.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram2_run box27702_0_gram2_left_eq box27702_0_gram2_right_eq box27702_0_gram3_checked box27702_0_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
