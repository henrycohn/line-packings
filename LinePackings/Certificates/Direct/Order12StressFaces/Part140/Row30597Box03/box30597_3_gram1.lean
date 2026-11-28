module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03.Bounds

/-! # Gram checks for row 30597 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051))).map Grid.toRows)
private def box30597_3_gram1_run0 : Option (Grid 12) := box30597_3_gram1_run0Rows.map Grid.ofRows
private theorem box30597_3_gram1_run0_eq : (box30597_3_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051)) = box30597_3_gram1_run0 := by decide +kernel

private theorem box30597_3_gram1_run : box30597_3_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051) = box30597_3_gram1_run0 :=
  box30597_3_gram1_run0_eq

private def box30597_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram1_run0 0 0 1 2 (121738048712480) false).map Grid.toRows)
private def box30597_3_gram1_left : Option (Grid 12) := box30597_3_gram1_leftRows.map Grid.ofRows
private theorem box30597_3_gram1_left_eq : splitChild? row30597Orientation.signs box30597_3_gram1_run0 0 0 1 2 (121738048712480) false = box30597_3_gram1_left := by decide +kernel

private def box30597_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram1_run0 0 0 1 2 (121738048712480) true).map Grid.toRows)
private def box30597_3_gram1_right : Option (Grid 12) := box30597_3_gram1_rightRows.map Grid.ofRows
private theorem box30597_3_gram1_right_eq : splitChild? row30597Orientation.signs box30597_3_gram1_run0 0 0 1 2 (121738048712480) true = box30597_3_gram1_right := by decide +kernel

private def box30597_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2b1a2715270525471b761a621a421a4754275a1752175a2657154b7a2b1a271525471a6215021b5a62175a765a2657154b062645271525471a621a17521757152))).map Grid.toRows)
private def box30597_3_gram2_run0 : Option (Grid 12) := box30597_3_gram2_run0Rows.map Grid.ofRows
private theorem box30597_3_gram2_run0_eq : (box30597_3_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2b1a2715270525471b761a621a421a4754275a1752175a2657154b7a2b1a271525471a6215021b5a62175a765a2657154b062645271525471a621a17521757152)) = box30597_3_gram2_run0 := by decide +kernel

private def box30597_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram2_run0.bind (run row30597Orientation.signs 32 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2))).map Grid.toRows)
private def box30597_3_gram2_run32 : Option (Grid 12) := box30597_3_gram2_run32Rows.map Grid.ofRows
private theorem box30597_3_gram2_run32_eq : (box30597_3_gram2_run0.bind (run row30597Orientation.signs 32 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2)) = box30597_3_gram2_run32 := by decide +kernel

private def box30597_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram2_run32.bind (run row30597Orientation.signs 13 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021))).map Grid.toRows)
private def box30597_3_gram2_run64 : Option (Grid 12) := box30597_3_gram2_run64Rows.map Grid.ofRows
private theorem box30597_3_gram2_run64_eq : (box30597_3_gram2_run32.bind (run row30597Orientation.signs 13 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021)) = box30597_3_gram2_run64 := by decide +kernel

private theorem box30597_3_gram2_run : box30597_3_gram1_left.bind (run row30597Orientation.signs 77 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2b1a2715270525471b761a621a421a4754275a1752175a2657154b7a2b1a271525471a6215021b5a62175a765a2657154b062645271525471a621a17521757152) = box30597_3_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 45 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2b1a2715270525471b761a621a421a4754275a1752175a2657154b7a2b1a271525471a6215021b5a62175a765a2657154b062645271525471a621a17521757152 box30597_3_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 13 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2 box30597_3_gram2_run32_eq (box30597_3_gram2_run64_eq))

def box30597_3_gram2 : Tree 12 := .close 77 0x40b990b7b07697b4b094b4a270526052b7614051a42150214021b760b07642752175b765a265b0947154a4b2b5a2b4a2b1a27152705260525471b7614051a621a42150214021b576407664754275a1752175a2657154a4b2b4a2b1a2715270525471b761a621a421a4754275a1752175a2657154b7a2b1a271525471a6215021b5a62175a765a2657154b062645271525471a621a17521757152
private theorem box30597_3_gram2_checked : box30597_3_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram2_run (by decide +kernel)

private def box30597_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_3_gram3_run0 : Option (Grid 12) := box30597_3_gram3_run0Rows.map Grid.ofRows
private theorem box30597_3_gram3_run0_eq : (box30597_3_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_3_gram3_run0 := by decide +kernel

private theorem box30597_3_gram3_run : box30597_3_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_3_gram3_run0 :=
  box30597_3_gram3_run0_eq

private def box30597_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram3_run0 0 0 1 10 (86294604390167) false).map Grid.toRows)
private def box30597_3_gram3_left : Option (Grid 12) := box30597_3_gram3_leftRows.map Grid.ofRows
private theorem box30597_3_gram3_left_eq : splitChild? row30597Orientation.signs box30597_3_gram3_run0 0 0 1 10 (86294604390167) false = box30597_3_gram3_left := by decide +kernel

private def box30597_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram3_run0 0 0 1 10 (86294604390167) true).map Grid.toRows)
private def box30597_3_gram3_right : Option (Grid 12) := box30597_3_gram3_rightRows.map Grid.ofRows
private theorem box30597_3_gram3_right_eq : splitChild? row30597Orientation.signs box30597_3_gram3_run0 0 0 1 10 (86294604390167) true = box30597_3_gram3_right := by decide +kernel

private def box30597_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_3_gram4_run0 : Option (Grid 12) := box30597_3_gram4_run0Rows.map Grid.ofRows
private theorem box30597_3_gram4_run0_eq : (box30597_3_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_3_gram4_run0 := by decide +kernel

private theorem box30597_3_gram4_run : box30597_3_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_3_gram4_run0 :=
  box30597_3_gram4_run0_eq

private def box30597_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram4_run0 0 0 1 2 (152582086952048) false).map Grid.toRows)
private def box30597_3_gram4_left : Option (Grid 12) := box30597_3_gram4_leftRows.map Grid.ofRows
private theorem box30597_3_gram4_left_eq : splitChild? row30597Orientation.signs box30597_3_gram4_run0 0 0 1 2 (152582086952048) false = box30597_3_gram4_left := by decide +kernel

private def box30597_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram4_run0 0 0 1 2 (152582086952048) true).map Grid.toRows)
private def box30597_3_gram4_right : Option (Grid 12) := box30597_3_gram4_rightRows.map Grid.ofRows
private theorem box30597_3_gram4_right_eq : splitChild? row30597Orientation.signs box30597_3_gram4_run0 0 0 1 2 (152582086952048) true = box30597_3_gram4_right := by decide +kernel

private def box30597_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram4_left.bind (run row30597Orientation.signs 32 0xb492921092ba91b4b194a941904191b79276b76597b496b4b1949174b7a2b5a2b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a1757152615270525021))).map Grid.toRows)
private def box30597_3_gram5_run0 : Option (Grid 12) := box30597_3_gram5_run0Rows.map Grid.ofRows
private theorem box30597_3_gram5_run0_eq : (box30597_3_gram4_left.bind (run row30597Orientation.signs 32 0xb492921092ba91b4b194a941904191b79276b76597b496b4b1949174b7a2b5a2b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a1757152615270525021)) = box30597_3_gram5_run0 := by decide +kernel

private def box30597_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram5_run0.bind (run row30597Orientation.signs 9 0xb492921092ba91b4b194a941904191b79276))).map Grid.toRows)
private def box30597_3_gram5_run32 : Option (Grid 12) := box30597_3_gram5_run32Rows.map Grid.ofRows
private theorem box30597_3_gram5_run32_eq : (box30597_3_gram5_run0.bind (run row30597Orientation.signs 9 0xb492921092ba91b4b194a941904191b79276)) = box30597_3_gram5_run32 := by decide +kernel

private theorem box30597_3_gram5_run : box30597_3_gram4_left.bind (run row30597Orientation.signs 41 0xb492921092ba91b4b194a941904191b79276b76597b496b4b1949174b7a2b5a2b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a1757152615270525021) = box30597_3_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xb492921092ba91b4b194a941904191b79276b76597b496b4b1949174b7a2b5a2b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a1757152615270525021 box30597_3_gram5_run0_eq (box30597_3_gram5_run32_eq)

def box30597_3_gram5 : Tree 12 := .close 41 0xb492921092ba91b4b194a941904191b79276b76597b496b4b1949174b7a2b5a2b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a1757152615270525021
private theorem box30597_3_gram5_checked : box30597_3_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram5_run (by decide +kernel)

private def box30597_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram4_right.bind (run row30597Orientation.signs 14 0x32108175a265a4513120321085a7a6755471a7513120321061757152))).map Grid.toRows)
private def box30597_3_gram6_run0 : Option (Grid 12) := box30597_3_gram6_run0Rows.map Grid.ofRows
private theorem box30597_3_gram6_run0_eq : (box30597_3_gram4_right.bind (run row30597Orientation.signs 14 0x32108175a265a4513120321085a7a6755471a7513120321061757152)) = box30597_3_gram6_run0 := by decide +kernel

private theorem box30597_3_gram6_run : box30597_3_gram4_right.bind (run row30597Orientation.signs 14 0x32108175a265a4513120321085a7a6755471a7513120321061757152) = box30597_3_gram6_run0 :=
  box30597_3_gram6_run0_eq

private def box30597_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram6_run0 0 0 1 10 (66466100660821) false).map Grid.toRows)
private def box30597_3_gram6_left : Option (Grid 12) := box30597_3_gram6_leftRows.map Grid.ofRows
private theorem box30597_3_gram6_left_eq : splitChild? row30597Orientation.signs box30597_3_gram6_run0 0 0 1 10 (66466100660821) false = box30597_3_gram6_left := by decide +kernel

private def box30597_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram6_run0 0 0 1 10 (66466100660821) true).map Grid.toRows)
private def box30597_3_gram6_right : Option (Grid 12) := box30597_3_gram6_rightRows.map Grid.ofRows
private theorem box30597_3_gram6_right_eq : splitChild? row30597Orientation.signs box30597_3_gram6_run0 0 0 1 10 (66466100660821) true = box30597_3_gram6_right := by decide +kernel

private def box30597_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram6_left.bind (run row30597Orientation.signs 7 0x8160806181a5a26585a7a675a751))).map Grid.toRows)
private def box30597_3_gram7_run0 : Option (Grid 12) := box30597_3_gram7_run0Rows.map Grid.ofRows
private theorem box30597_3_gram7_run0_eq : (box30597_3_gram6_left.bind (run row30597Orientation.signs 7 0x8160806181a5a26585a7a675a751)) = box30597_3_gram7_run0 := by decide +kernel

private theorem box30597_3_gram7_run : box30597_3_gram6_left.bind (run row30597Orientation.signs 7 0x8160806181a5a26585a7a675a751) = box30597_3_gram7_run0 :=
  box30597_3_gram7_run0_eq

private def box30597_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram7_run0 0 0 1 2 (166409621391828) false).map Grid.toRows)
private def box30597_3_gram7_left : Option (Grid 12) := box30597_3_gram7_leftRows.map Grid.ofRows
private theorem box30597_3_gram7_left_eq : splitChild? row30597Orientation.signs box30597_3_gram7_run0 0 0 1 2 (166409621391828) false = box30597_3_gram7_left := by decide +kernel

private def box30597_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram7_run0 0 0 1 2 (166409621391828) true).map Grid.toRows)
private def box30597_3_gram7_right : Option (Grid 12) := box30597_3_gram7_rightRows.map Grid.ofRows
private theorem box30597_3_gram7_right_eq : splitChild? row30597Orientation.signs box30597_3_gram7_run0 0 0 1 2 (166409621391828) true = box30597_3_gram7_right := by decide +kernel

private def box30597_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram7_left.bind (run row30597Orientation.signs 10 0xa7307320321031a8a0837052a321a02150213120))).map Grid.toRows)
private def box30597_3_gram8_run0 : Option (Grid 12) := box30597_3_gram8_run0Rows.map Grid.ofRows
private theorem box30597_3_gram8_run0_eq : (box30597_3_gram7_left.bind (run row30597Orientation.signs 10 0xa7307320321031a8a0837052a321a02150213120)) = box30597_3_gram8_run0 := by decide +kernel

private theorem box30597_3_gram8_run : box30597_3_gram7_left.bind (run row30597Orientation.signs 10 0xa7307320321031a8a0837052a321a02150213120) = box30597_3_gram8_run0 :=
  box30597_3_gram8_run0_eq

def box30597_3_gram8 : Tree 12 := .close 10 0xa7307320321031a8a0837052a321a02150213120
private theorem box30597_3_gram8_checked : box30597_3_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram8_run (by decide +kernel)

private def box30597_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram7_right.bind (run row30597Orientation.signs 18 0xa03232a1327173a032a0a3703170a7307320321031a88175a08371527052a321a0215021))).map Grid.toRows)
private def box30597_3_gram9_run0 : Option (Grid 12) := box30597_3_gram9_run0Rows.map Grid.ofRows
private theorem box30597_3_gram9_run0_eq : (box30597_3_gram7_right.bind (run row30597Orientation.signs 18 0xa03232a1327173a032a0a3703170a7307320321031a88175a08371527052a321a0215021)) = box30597_3_gram9_run0 := by decide +kernel

private theorem box30597_3_gram9_run : box30597_3_gram7_right.bind (run row30597Orientation.signs 18 0xa03232a1327173a032a0a3703170a7307320321031a88175a08371527052a321a0215021) = box30597_3_gram9_run0 :=
  box30597_3_gram9_run0_eq

def box30597_3_gram9 : Tree 12 := .close 18 0xa03232a1327173a032a0a3703170a7307320321031a88175a08371527052a321a0215021
private theorem box30597_3_gram9_checked : box30597_3_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram9_run (by decide +kernel)

def box30597_3_gram7 : Tree 12 := .split 7 0x8160806181a5a26585a7a675a751 1 2 (166409621391828) box30597_3_gram8 box30597_3_gram9
private theorem box30597_3_gram7_checked : box30597_3_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram7_run box30597_3_gram7_left_eq box30597_3_gram7_right_eq box30597_3_gram8_checked box30597_3_gram9_checked

private def box30597_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram6_right.bind (run row30597Orientation.signs 1 0xa061))).map Grid.toRows)
private def box30597_3_gram10_run0 : Option (Grid 12) := box30597_3_gram10_run0Rows.map Grid.ofRows
private theorem box30597_3_gram10_run0_eq : (box30597_3_gram6_right.bind (run row30597Orientation.signs 1 0xa061)) = box30597_3_gram10_run0 := by decide +kernel

private theorem box30597_3_gram10_run : box30597_3_gram6_right.bind (run row30597Orientation.signs 1 0xa061) = box30597_3_gram10_run0 :=
  box30597_3_gram10_run0_eq

private def box30597_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram10_run0 0 0 1 2 (166409621391828) false).map Grid.toRows)
private def box30597_3_gram10_left : Option (Grid 12) := box30597_3_gram10_leftRows.map Grid.ofRows
private theorem box30597_3_gram10_left_eq : splitChild? row30597Orientation.signs box30597_3_gram10_run0 0 0 1 2 (166409621391828) false = box30597_3_gram10_left := by decide +kernel

private def box30597_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram10_run0 0 0 1 2 (166409621391828) true).map Grid.toRows)
private def box30597_3_gram10_right : Option (Grid 12) := box30597_3_gram10_rightRows.map Grid.ofRows
private theorem box30597_3_gram10_right_eq : splitChild? row30597Orientation.signs box30597_3_gram10_run0 0 0 1 2 (166409621391828) true = box30597_3_gram10_right := by decide +kernel

private def box30597_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram10_left.bind (run row30597Orientation.signs 32 0x708373a1a731a120312032ba73a8a083b371b761a370317073a8a083b1a28061a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a37053705320a0657152615270526052a321a0215021))).map Grid.toRows)
private def box30597_3_gram11_run0 : Option (Grid 12) := box30597_3_gram11_run0Rows.map Grid.ofRows
private theorem box30597_3_gram11_run0_eq : (box30597_3_gram10_left.bind (run row30597Orientation.signs 32 0x708373a1a731a120312032ba73a8a083b371b761a370317073a8a083b1a28061a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a37053705320a0657152615270526052a321a0215021)) = box30597_3_gram11_run0 := by decide +kernel

private def box30597_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram11_run0.bind (run row30597Orientation.signs 11 0x708373a1a731a120312032ba73a8a083b371b761a370))).map Grid.toRows)
private def box30597_3_gram11_run32 : Option (Grid 12) := box30597_3_gram11_run32Rows.map Grid.ofRows
private theorem box30597_3_gram11_run32_eq : (box30597_3_gram11_run0.bind (run row30597Orientation.signs 11 0x708373a1a731a120312032ba73a8a083b371b761a370)) = box30597_3_gram11_run32 := by decide +kernel

private theorem box30597_3_gram11_run : box30597_3_gram10_left.bind (run row30597Orientation.signs 43 0x708373a1a731a120312032ba73a8a083b371b761a370317073a8a083b1a28061a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a37053705320a0657152615270526052a321a0215021) = box30597_3_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0x708373a1a731a120312032ba73a8a083b371b761a370317073a8a083b1a28061a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a37053705320a0657152615270526052a321a0215021 box30597_3_gram11_run0_eq (box30597_3_gram11_run32_eq)

def box30597_3_gram11 : Tree 12 := .close 43 0x708373a1a731a120312032ba73a8a083b371b761a370317073a8a083b1a28061a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a37053705320a0657152615270526052a321a0215021
private theorem box30597_3_gram11_checked : box30597_3_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram11_run (by decide +kernel)

private def box30597_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram10_right.bind (run row30597Orientation.signs 28 0xa230a320321032ba31a7a265a065a083b371a370317073a8a675a083b7618061a751a3708175b1a2715261527052734242a1a321a0215021))).map Grid.toRows)
private def box30597_3_gram12_run0 : Option (Grid 12) := box30597_3_gram12_run0Rows.map Grid.ofRows
private theorem box30597_3_gram12_run0_eq : (box30597_3_gram10_right.bind (run row30597Orientation.signs 28 0xa230a320321032ba31a7a265a065a083b371a370317073a8a675a083b7618061a751a3708175b1a2715261527052734242a1a321a0215021)) = box30597_3_gram12_run0 := by decide +kernel

private theorem box30597_3_gram12_run : box30597_3_gram10_right.bind (run row30597Orientation.signs 28 0xa230a320321032ba31a7a265a065a083b371a370317073a8a675a083b7618061a751a3708175b1a2715261527052734242a1a321a0215021) = box30597_3_gram12_run0 :=
  box30597_3_gram12_run0_eq

def box30597_3_gram12 : Tree 12 := .close 28 0xa230a320321032ba31a7a265a065a083b371a370317073a8a675a083b7618061a751a3708175b1a2715261527052734242a1a321a0215021
private theorem box30597_3_gram12_checked : box30597_3_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram12_run (by decide +kernel)

def box30597_3_gram10 : Tree 12 := .split 1 0xa061 1 2 (166409621391828) box30597_3_gram11 box30597_3_gram12
private theorem box30597_3_gram10_checked : box30597_3_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram10_run box30597_3_gram10_left_eq box30597_3_gram10_right_eq box30597_3_gram11_checked box30597_3_gram12_checked

def box30597_3_gram6 : Tree 12 := .split 14 0x32108175a265a4513120321085a7a6755471a7513120321061757152 1 10 (66466100660821) box30597_3_gram7 box30597_3_gram10
private theorem box30597_3_gram6_checked : box30597_3_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram6_run box30597_3_gram6_left_eq box30597_3_gram6_right_eq box30597_3_gram7_checked box30597_3_gram10_checked

def box30597_3_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (152582086952048) box30597_3_gram5 box30597_3_gram6
private theorem box30597_3_gram4_checked : box30597_3_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram4_run box30597_3_gram4_left_eq box30597_3_gram4_right_eq box30597_3_gram5_checked box30597_3_gram6_checked

private theorem box30597_3_gram13_run : box30597_3_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram3_right

private def box30597_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram3_right 0 0 1 2 (150987602272044) false).map Grid.toRows)
private def box30597_3_gram13_left : Option (Grid 12) := box30597_3_gram13_leftRows.map Grid.ofRows
private theorem box30597_3_gram13_left_eq : splitChild? row30597Orientation.signs box30597_3_gram3_right 0 0 1 2 (150987602272044) false = box30597_3_gram13_left := by decide +kernel

private def box30597_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram3_right 0 0 1 2 (150987602272044) true).map Grid.toRows)
private def box30597_3_gram13_right : Option (Grid 12) := box30597_3_gram13_rightRows.map Grid.ofRows
private theorem box30597_3_gram13_right_eq : splitChild? row30597Orientation.signs box30597_3_gram3_right 0 0 1 2 (150987602272044) true = box30597_3_gram13_right := by decide +kernel

private def box30597_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram13_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021))).map Grid.toRows)
private def box30597_3_gram14_run0 : Option (Grid 12) := box30597_3_gram14_run0Rows.map Grid.ofRows
private theorem box30597_3_gram14_run0_eq : (box30597_3_gram13_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021)) = box30597_3_gram14_run0 := by decide +kernel

private theorem box30597_3_gram14_run : box30597_3_gram13_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021) = box30597_3_gram14_run0 :=
  box30597_3_gram14_run0_eq

private def box30597_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram14_run0 0 0 1 10 (106123108119513) false).map Grid.toRows)
private def box30597_3_gram14_left : Option (Grid 12) := box30597_3_gram14_leftRows.map Grid.ofRows
private theorem box30597_3_gram14_left_eq : splitChild? row30597Orientation.signs box30597_3_gram14_run0 0 0 1 10 (106123108119513) false = box30597_3_gram14_left := by decide +kernel

private def box30597_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram14_run0 0 0 1 10 (106123108119513) true).map Grid.toRows)
private def box30597_3_gram14_right : Option (Grid 12) := box30597_3_gram14_rightRows.map Grid.ofRows
private theorem box30597_3_gram14_right_eq : splitChild? row30597Orientation.signs box30597_3_gram14_run0 0 0 1 10 (106123108119513) true = box30597_3_gram14_right := by decide +kernel

private def box30597_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_3_gram15_run0 : Option (Grid 12) := box30597_3_gram15_run0Rows.map Grid.ofRows
private theorem box30597_3_gram15_run0_eq : (box30597_3_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_3_gram15_run0 := by decide +kernel

private theorem box30597_3_gram15_run : box30597_3_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_3_gram15_run0 :=
  box30597_3_gram15_run0_eq

private def box30597_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram15_run0 0 0 1 2 (136362825492262) false).map Grid.toRows)
private def box30597_3_gram15_left : Option (Grid 12) := box30597_3_gram15_leftRows.map Grid.ofRows
private theorem box30597_3_gram15_left_eq : splitChild? row30597Orientation.signs box30597_3_gram15_run0 0 0 1 2 (136362825492262) false = box30597_3_gram15_left := by decide +kernel

private def box30597_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram15_run0 0 0 1 2 (136362825492262) true).map Grid.toRows)
private def box30597_3_gram15_right : Option (Grid 12) := box30597_3_gram15_rightRows.map Grid.ofRows
private theorem box30597_3_gram15_right_eq : splitChild? row30597Orientation.signs box30597_3_gram15_run0 0 0 1 2 (136362825492262) true = box30597_3_gram15_right := by decide +kernel

private def box30597_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram15_left.bind (run row30597Orientation.signs 32 0xb094b4a2b0a240a240a19041a21091b7a0b69176a6754275407597b496b4b094a4b2b4a2b1a2a471647154714071b761b061a7514076a265a4b2b1a2b0a27152615270526052a051a6215021))).map Grid.toRows)
private def box30597_3_gram16_run0 : Option (Grid 12) := box30597_3_gram16_run0Rows.map Grid.ofRows
private theorem box30597_3_gram16_run0_eq : (box30597_3_gram15_left.bind (run row30597Orientation.signs 32 0xb094b4a2b0a240a240a19041a21091b7a0b69176a6754275407597b496b4b094a4b2b4a2b1a2a471647154714071b761b061a7514076a265a4b2b1a2b0a27152615270526052a051a6215021)) = box30597_3_gram16_run0 := by decide +kernel

private def box30597_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram16_run0.bind (run row30597Orientation.signs 6 0xb094b4a2b0a240a240a19041))).map Grid.toRows)
private def box30597_3_gram16_run32 : Option (Grid 12) := box30597_3_gram16_run32Rows.map Grid.ofRows
private theorem box30597_3_gram16_run32_eq : (box30597_3_gram16_run0.bind (run row30597Orientation.signs 6 0xb094b4a2b0a240a240a19041)) = box30597_3_gram16_run32 := by decide +kernel

private theorem box30597_3_gram16_run : box30597_3_gram15_left.bind (run row30597Orientation.signs 38 0xb094b4a2b0a240a240a19041a21091b7a0b69176a6754275407597b496b4b094a4b2b4a2b1a2a471647154714071b761b061a7514076a265a4b2b1a2b0a27152615270526052a051a6215021) = box30597_3_gram16_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xb094b4a2b0a240a240a19041a21091b7a0b69176a6754275407597b496b4b094a4b2b4a2b1a2a471647154714071b761b061a7514076a265a4b2b1a2b0a27152615270526052a051a6215021 box30597_3_gram16_run0_eq (box30597_3_gram16_run32_eq)

def box30597_3_gram16 : Tree 12 := .close 38 0xb094b4a2b0a240a240a19041a21091b7a0b69176a6754275407597b496b4b094a4b2b4a2b1a2a471647154714071b761b061a7514076a265a4b2b1a2b0a27152615270526052a051a6215021
private theorem box30597_3_gram16_checked : box30597_3_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram16_run (by decide +kernel)

private def box30597_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram15_right.bind (run row30597Orientation.signs 23 0x40b9b094904191b797b4b4a2427591749764a471647154714071b761b061a7514076b1a271526152705260525021))).map Grid.toRows)
private def box30597_3_gram17_run0 : Option (Grid 12) := box30597_3_gram17_run0Rows.map Grid.ofRows
private theorem box30597_3_gram17_run0_eq : (box30597_3_gram15_right.bind (run row30597Orientation.signs 23 0x40b9b094904191b797b4b4a2427591749764a471647154714071b761b061a7514076b1a271526152705260525021)) = box30597_3_gram17_run0 := by decide +kernel

private theorem box30597_3_gram17_run : box30597_3_gram15_right.bind (run row30597Orientation.signs 23 0x40b9b094904191b797b4b4a2427591749764a471647154714071b761b061a7514076b1a271526152705260525021) = box30597_3_gram17_run0 :=
  box30597_3_gram17_run0_eq

def box30597_3_gram17 : Tree 12 := .close 23 0x40b9b094904191b797b4b4a2427591749764a471647154714071b761b061a7514076b1a271526152705260525021
private theorem box30597_3_gram17_checked : box30597_3_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram17_run (by decide +kernel)

def box30597_3_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (136362825492262) box30597_3_gram16 box30597_3_gram17
private theorem box30597_3_gram15_checked : box30597_3_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram15_run box30597_3_gram15_left_eq box30597_3_gram15_right_eq box30597_3_gram16_checked box30597_3_gram17_checked

private theorem box30597_3_gram18_run : box30597_3_gram14_right.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram14_right :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram14_right

private def box30597_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram14_right 0 0 1 2 (136362825492262) false).map Grid.toRows)
private def box30597_3_gram18_left : Option (Grid 12) := box30597_3_gram18_leftRows.map Grid.ofRows
private theorem box30597_3_gram18_left_eq : splitChild? row30597Orientation.signs box30597_3_gram14_right 0 0 1 2 (136362825492262) false = box30597_3_gram18_left := by decide +kernel

private def box30597_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram14_right 0 0 1 2 (136362825492262) true).map Grid.toRows)
private def box30597_3_gram18_right : Option (Grid 12) := box30597_3_gram18_rightRows.map Grid.ofRows
private theorem box30597_3_gram18_right_eq : splitChild? row30597Orientation.signs box30597_3_gram14_right 0 0 1 2 (136362825492262) true = box30597_3_gram18_right := by decide +kernel

private def box30597_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_3_gram19_run0 : Option (Grid 12) := box30597_3_gram19_run0Rows.map Grid.ofRows
private theorem box30597_3_gram19_run0_eq : (box30597_3_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a27152615270526052a251a051a6215021)) = box30597_3_gram19_run0 := by decide +kernel

private theorem box30597_3_gram19_run : box30597_3_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a27152615270526052a251a051a6215021) = box30597_3_gram19_run0 :=
  box30597_3_gram19_run0_eq

def box30597_3_gram19 : Tree 12 := .close 27 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a27152615270526052a251a051a6215021
private theorem box30597_3_gram19_checked : box30597_3_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram19_run (by decide +kernel)

private def box30597_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram18_right.bind (run row30597Orientation.signs 31 0xa0b6b093b3719041317073a891b7a370917497647354a061a32131204076a67564755471b761a751a65153703270b1a27152615270526052502153203210))).map Grid.toRows)
private def box30597_3_gram20_run0 : Option (Grid 12) := box30597_3_gram20_run0Rows.map Grid.ofRows
private theorem box30597_3_gram20_run0_eq : (box30597_3_gram18_right.bind (run row30597Orientation.signs 31 0xa0b6b093b3719041317073a891b7a370917497647354a061a32131204076a67564755471b761a751a65153703270b1a27152615270526052502153203210)) = box30597_3_gram20_run0 := by decide +kernel

private theorem box30597_3_gram20_run : box30597_3_gram18_right.bind (run row30597Orientation.signs 31 0xa0b6b093b3719041317073a891b7a370917497647354a061a32131204076a67564755471b761a751a65153703270b1a27152615270526052502153203210) = box30597_3_gram20_run0 :=
  box30597_3_gram20_run0_eq

def box30597_3_gram20 : Tree 12 := .close 31 0xa0b6b093b3719041317073a891b7a370917497647354a061a32131204076a67564755471b761a751a65153703270b1a27152615270526052502153203210
private theorem box30597_3_gram20_checked : box30597_3_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram20_run (by decide +kernel)

def box30597_3_gram18 : Tree 12 := .split 0 0x0 1 2 (136362825492262) box30597_3_gram19 box30597_3_gram20
private theorem box30597_3_gram18_checked : box30597_3_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram18_run box30597_3_gram18_left_eq box30597_3_gram18_right_eq box30597_3_gram19_checked box30597_3_gram20_checked

def box30597_3_gram14 : Tree 12 := .split 7 0x647564525471b062715260525021 1 10 (106123108119513) box30597_3_gram15 box30597_3_gram18
private theorem box30597_3_gram14_checked : box30597_3_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram14_run box30597_3_gram14_left_eq box30597_3_gram14_right_eq box30597_3_gram15_checked box30597_3_gram18_checked

private def box30597_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram13_right.bind (run row30597Orientation.signs 5 0x31203210b06231203210))).map Grid.toRows)
private def box30597_3_gram21_run0 : Option (Grid 12) := box30597_3_gram21_run0Rows.map Grid.ofRows
private theorem box30597_3_gram21_run0_eq : (box30597_3_gram13_right.bind (run row30597Orientation.signs 5 0x31203210b06231203210)) = box30597_3_gram21_run0 := by decide +kernel

private theorem box30597_3_gram21_run : box30597_3_gram13_right.bind (run row30597Orientation.signs 5 0x31203210b06231203210) = box30597_3_gram21_run0 :=
  box30597_3_gram21_run0_eq

private def box30597_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram21_run0 0 0 1 10 (106123108119513) false).map Grid.toRows)
private def box30597_3_gram21_left : Option (Grid 12) := box30597_3_gram21_leftRows.map Grid.ofRows
private theorem box30597_3_gram21_left_eq : splitChild? row30597Orientation.signs box30597_3_gram21_run0 0 0 1 10 (106123108119513) false = box30597_3_gram21_left := by decide +kernel

private def box30597_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram21_run0 0 0 1 10 (106123108119513) true).map Grid.toRows)
private def box30597_3_gram21_right : Option (Grid 12) := box30597_3_gram21_rightRows.map Grid.ofRows
private theorem box30597_3_gram21_right_eq : splitChild? row30597Orientation.signs box30597_3_gram21_run0 0 0 1 10 (106123108119513) true = box30597_3_gram21_right := by decide +kernel

private theorem box30597_3_gram22_run : box30597_3_gram21_left.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram21_left :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram21_left

private def box30597_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram21_left 0 0 1 2 (165612379051826) false).map Grid.toRows)
private def box30597_3_gram22_left : Option (Grid 12) := box30597_3_gram22_leftRows.map Grid.ofRows
private theorem box30597_3_gram22_left_eq : splitChild? row30597Orientation.signs box30597_3_gram21_left 0 0 1 2 (165612379051826) false = box30597_3_gram22_left := by decide +kernel

private def box30597_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram21_left 0 0 1 2 (165612379051826) true).map Grid.toRows)
private def box30597_3_gram22_right : Option (Grid 12) := box30597_3_gram22_rightRows.map Grid.ofRows
private theorem box30597_3_gram22_right_eq : splitChild? row30597Orientation.signs box30597_3_gram21_left 0 0 1 2 (165612379051826) true = box30597_3_gram22_right := by decide +kernel

private def box30597_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram22_left.bind (run row30597Orientation.signs 22 0xa2313120321032ba31a7b371b761a37073a8a061a37073a8a751a651b1a2715261527052a251a051a3215021))).map Grid.toRows)
private def box30597_3_gram23_run0 : Option (Grid 12) := box30597_3_gram23_run0Rows.map Grid.ofRows
private theorem box30597_3_gram23_run0_eq : (box30597_3_gram22_left.bind (run row30597Orientation.signs 22 0xa2313120321032ba31a7b371b761a37073a8a061a37073a8a751a651b1a2715261527052a251a051a3215021)) = box30597_3_gram23_run0 := by decide +kernel

private theorem box30597_3_gram23_run : box30597_3_gram22_left.bind (run row30597Orientation.signs 22 0xa2313120321032ba31a7b371b761a37073a8a061a37073a8a751a651b1a2715261527052a251a051a3215021) = box30597_3_gram23_run0 :=
  box30597_3_gram23_run0_eq

def box30597_3_gram23 : Tree 12 := .close 22 0xa2313120321032ba31a7b371b761a37073a8a061a37073a8a751a651b1a2715261527052a251a051a3215021
private theorem box30597_3_gram23_checked : box30597_3_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram23_run (by decide +kernel)

private def box30597_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram22_right.bind (run row30597Orientation.signs 32 0xb3a2a37273b1a7817381b37131708160321073a831a881a781758075a26573b1b371a3703170816073a885a7a67570526052b761a0615061a751a651a02181756175b1a27152a251a3215021))).map Grid.toRows)
private def box30597_3_gram24_run0 : Option (Grid 12) := box30597_3_gram24_run0Rows.map Grid.ofRows
private theorem box30597_3_gram24_run0_eq : (box30597_3_gram22_right.bind (run row30597Orientation.signs 32 0xb3a2a37273b1a7817381b37131708160321073a831a881a781758075a26573b1b371a3703170816073a885a7a67570526052b761a0615061a751a651a02181756175b1a27152a251a3215021)) = box30597_3_gram24_run0 := by decide +kernel

private def box30597_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram24_run0.bind (run row30597Orientation.signs 6 0xb3a2a37273b1a7817381b371))).map Grid.toRows)
private def box30597_3_gram24_run32 : Option (Grid 12) := box30597_3_gram24_run32Rows.map Grid.ofRows
private theorem box30597_3_gram24_run32_eq : (box30597_3_gram24_run0.bind (run row30597Orientation.signs 6 0xb3a2a37273b1a7817381b371)) = box30597_3_gram24_run32 := by decide +kernel

private theorem box30597_3_gram24_run : box30597_3_gram22_right.bind (run row30597Orientation.signs 38 0xb3a2a37273b1a7817381b37131708160321073a831a881a781758075a26573b1b371a3703170816073a885a7a67570526052b761a0615061a751a651a02181756175b1a27152a251a3215021) = box30597_3_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xb3a2a37273b1a7817381b37131708160321073a831a881a781758075a26573b1b371a3703170816073a885a7a67570526052b761a0615061a751a651a02181756175b1a27152a251a3215021 box30597_3_gram24_run0_eq (box30597_3_gram24_run32_eq)

def box30597_3_gram24 : Tree 12 := .close 38 0xb3a2a37273b1a7817381b37131708160321073a831a881a781758075a26573b1b371a3703170816073a885a7a67570526052b761a0615061a751a651a02181756175b1a27152a251a3215021
private theorem box30597_3_gram24_checked : box30597_3_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram24_run (by decide +kernel)

def box30597_3_gram22 : Tree 12 := .split 0 0x0 1 2 (165612379051826) box30597_3_gram23 box30597_3_gram24
private theorem box30597_3_gram22_checked : box30597_3_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram22_run box30597_3_gram22_left_eq box30597_3_gram22_right_eq box30597_3_gram23_checked box30597_3_gram24_checked

private theorem box30597_3_gram25_run : box30597_3_gram21_right.bind (run row30597Orientation.signs 0 0x0) = box30597_3_gram21_right :=
  run_from_zero row30597Orientation.signs 0 box30597_3_gram21_right

private def box30597_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram21_right 0 0 1 2 (165612379051826) false).map Grid.toRows)
private def box30597_3_gram25_left : Option (Grid 12) := box30597_3_gram25_leftRows.map Grid.ofRows
private theorem box30597_3_gram25_left_eq : splitChild? row30597Orientation.signs box30597_3_gram21_right 0 0 1 2 (165612379051826) false = box30597_3_gram25_left := by decide +kernel

private def box30597_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_3_gram21_right 0 0 1 2 (165612379051826) true).map Grid.toRows)
private def box30597_3_gram25_right : Option (Grid 12) := box30597_3_gram25_rightRows.map Grid.ofRows
private theorem box30597_3_gram25_right_eq : splitChild? row30597Orientation.signs box30597_3_gram21_right 0 0 1 2 (165612379051826) true = box30597_3_gram25_right := by decide +kernel

private def box30597_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram25_left.bind (run row30597Orientation.signs 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021))).map Grid.toRows)
private def box30597_3_gram26_run0 : Option (Grid 12) := box30597_3_gram26_run0Rows.map Grid.ofRows
private theorem box30597_3_gram26_run0_eq : (box30597_3_gram25_left.bind (run row30597Orientation.signs 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021)) = box30597_3_gram26_run0 := by decide +kernel

private theorem box30597_3_gram26_run : box30597_3_gram25_left.bind (run row30597Orientation.signs 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021) = box30597_3_gram26_run0 :=
  box30597_3_gram26_run0_eq

def box30597_3_gram26 : Tree 12 := .close 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021
private theorem box30597_3_gram26_checked : box30597_3_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_3_gram26_run (by decide +kernel)

private def box30597_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_3_gram25_right.bind (run row30597Orientation.signs 24 0x807373b173818061317073a881a7a781a371738081608175807585a77052b7615061a7516175b1a271526052a2515021))).map Grid.toRows)
private def box30597_3_gram27_run0 : Option (Grid 12) := box30597_3_gram27_run0Rows.map Grid.ofRows
private theorem box30597_3_gram27_run0_eq : (box30597_3_gram25_right.bind (run row30597Orientation.signs 24 0x807373b173818061317073a881a7a781a371738081608175807585a77052b7615061a7516175b1a271526052a2515021)) = box30597_3_gram27_run0 := by decide +kernel

private theorem box30597_3_gram27_run : box30597_3_gram25_right.bind (run row30597Orientation.signs 24 0x807373b173818061317073a881a7a781a371738081608175807585a77052b7615061a7516175b1a271526052a2515021) = box30597_3_gram27_run0 :=
  box30597_3_gram27_run0_eq

def box30597_3_gram27 : Tree 12 := .close 24 0x807373b173818061317073a881a7a781a371738081608175807585a77052b7615061a7516175b1a271526052a2515021
private theorem box30597_3_gram27_checked : box30597_3_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_3_gram27_run (by decide +kernel)

def box30597_3_gram25 : Tree 12 := .split 0 0x0 1 2 (165612379051826) box30597_3_gram26 box30597_3_gram27
private theorem box30597_3_gram25_checked : box30597_3_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram25_run box30597_3_gram25_left_eq box30597_3_gram25_right_eq box30597_3_gram26_checked box30597_3_gram27_checked

def box30597_3_gram21 : Tree 12 := .split 5 0x31203210b06231203210 1 10 (106123108119513) box30597_3_gram22 box30597_3_gram25
private theorem box30597_3_gram21_checked : box30597_3_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram21_run box30597_3_gram21_left_eq box30597_3_gram21_right_eq box30597_3_gram22_checked box30597_3_gram25_checked

def box30597_3_gram13 : Tree 12 := .split 0 0x0 1 2 (150987602272044) box30597_3_gram14 box30597_3_gram21
private theorem box30597_3_gram13_checked : box30597_3_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram13_run box30597_3_gram13_left_eq box30597_3_gram13_right_eq box30597_3_gram14_checked box30597_3_gram21_checked

def box30597_3_gram3 : Tree 12 := .split 1 0x3210 1 10 (86294604390167) box30597_3_gram4 box30597_3_gram13
private theorem box30597_3_gram3_checked : box30597_3_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_3_gram3_run box30597_3_gram3_left_eq box30597_3_gram3_right_eq box30597_3_gram4_checked box30597_3_gram13_checked

def box30597_3_gram1 : Tree 12 := .split 3 0xb1a521a5a051 1 2 (121738048712480) box30597_3_gram2 box30597_3_gram3
theorem box30597_3_gram1_checked : box30597_3_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_3_gram1_run box30597_3_gram1_left_eq box30597_3_gram1_right_eq box30597_3_gram2_checked box30597_3_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
