module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box04.Bounds

/-! # Gram checks for row 30597 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_4_gram1_run0 : Option (Grid 12) := box30597_4_gram1_run0Rows.map Grid.ofRows
private theorem box30597_4_gram1_run0_eq : (box30597_4_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_4_gram1_run0 := by decide +kernel

private theorem box30597_4_gram1_run : box30597_4_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_4_gram1_run0 :=
  box30597_4_gram1_run0_eq

private def box30597_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram1_run0 0 0 1 2 (121179026741128) false).map Grid.toRows)
private def box30597_4_gram1_left : Option (Grid 12) := box30597_4_gram1_leftRows.map Grid.ofRows
private theorem box30597_4_gram1_left_eq : splitChild? row30597Orientation.signs box30597_4_gram1_run0 0 0 1 2 (121179026741128) false = box30597_4_gram1_left := by decide +kernel

private def box30597_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram1_run0 0 0 1 2 (121179026741128) true).map Grid.toRows)
private def box30597_4_gram1_right : Option (Grid 12) := box30597_4_gram1_rightRows.map Grid.ofRows
private theorem box30597_4_gram1_right_eq : splitChild? row30597Orientation.signs box30597_4_gram1_run0 0 0 1 2 (121179026741128) true = box30597_4_gram1_right := by decide +kernel

private def box30597_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a2715270525471a421a47564754275a1752175a2657154a4b271525471b761b561a621a17561752175a765a2657154b1a2b062645271525471a6215021a475a17521757152))).map Grid.toRows)
private def box30597_4_gram2_run0 : Option (Grid 12) := box30597_4_gram2_run0Rows.map Grid.ofRows
private theorem box30597_4_gram2_run0_eq : (box30597_4_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a2715270525471a421a47564754275a1752175a2657154a4b271525471b761b561a621a17561752175a765a2657154b1a2b062645271525471a6215021a475a17521757152)) = box30597_4_gram2_run0 := by decide +kernel

private def box30597_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram2_run0.bind (run row30597Orientation.signs 32 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a271527052))).map Grid.toRows)
private def box30597_4_gram2_run32 : Option (Grid 12) := box30597_4_gram2_run32Rows.map Grid.ofRows
private theorem box30597_4_gram2_run32_eq : (box30597_4_gram2_run0.bind (run row30597Orientation.signs 32 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a271527052)) = box30597_4_gram2_run32 := by decide +kernel

private def box30597_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram2_run32.bind (run row30597Orientation.signs 22 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094))).map Grid.toRows)
private def box30597_4_gram2_run64 : Option (Grid 12) := box30597_4_gram2_run64Rows.map Grid.ofRows
private theorem box30597_4_gram2_run64_eq : (box30597_4_gram2_run32.bind (run row30597Orientation.signs 22 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094)) = box30597_4_gram2_run64 := by decide +kernel

private theorem box30597_4_gram2_run : box30597_4_gram1_left.bind (run row30597Orientation.signs 86 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a2715270525471a421a47564754275a1752175a2657154a4b271525471b761b561a621a17561752175a765a2657154b1a2b062645271525471a6215021a475a17521757152) = box30597_4_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 54 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a2715270525471a421a47564754275a1752175a2657154a4b271525471b761b561a621a17561752175a765a2657154b1a2b062645271525471a6215021a475a17521757152 box30597_4_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 22 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a271527052 box30597_4_gram2_run32_eq (box30597_4_gram2_run64_eq))

def box30597_4_gram2 : Tree 12 := .close 86 0x40b990b797b4b094b4a27052b761b06140519041a42150214021b76091b7b07642752175b765a26597b4b094917497647154a4b2b4a2b1a27152615270526052b1425471b7614051a621a42150214021b5764076647542752175b76596b47154a4b2b5a2b4a2b1a2715270525471a421a47564754275a1752175a2657154a4b271525471b761b561a621a17561752175a765a2657154b1a2b062645271525471a6215021a475a17521757152
private theorem box30597_4_gram2_checked : box30597_4_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram2_run (by decide +kernel)

private def box30597_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_4_gram3_run0 : Option (Grid 12) := box30597_4_gram3_run0Rows.map Grid.ofRows
private theorem box30597_4_gram3_run0_eq : (box30597_4_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_4_gram3_run0 := by decide +kernel

private theorem box30597_4_gram3_run : box30597_4_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_4_gram3_run0 :=
  box30597_4_gram3_run0_eq

private def box30597_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram3_run0 0 0 1 10 (88589728804138) false).map Grid.toRows)
private def box30597_4_gram3_left : Option (Grid 12) := box30597_4_gram3_leftRows.map Grid.ofRows
private theorem box30597_4_gram3_left_eq : splitChild? row30597Orientation.signs box30597_4_gram3_run0 0 0 1 10 (88589728804138) false = box30597_4_gram3_left := by decide +kernel

private def box30597_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram3_run0 0 0 1 10 (88589728804138) true).map Grid.toRows)
private def box30597_4_gram3_right : Option (Grid 12) := box30597_4_gram3_rightRows.map Grid.ofRows
private theorem box30597_4_gram3_right_eq : splitChild? row30597Orientation.signs box30597_4_gram3_run0 0 0 1 10 (88589728804138) true = box30597_4_gram3_right := by decide +kernel

private def box30597_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_4_gram4_run0 : Option (Grid 12) := box30597_4_gram4_run0Rows.map Grid.ofRows
private theorem box30597_4_gram4_run0_eq : (box30597_4_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_4_gram4_run0 := by decide +kernel

private theorem box30597_4_gram4_run : box30597_4_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_4_gram4_run0 :=
  box30597_4_gram4_run0_eq

private def box30597_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram4_run0 0 0 1 2 (152240619956347) false).map Grid.toRows)
private def box30597_4_gram4_left : Option (Grid 12) := box30597_4_gram4_leftRows.map Grid.ofRows
private theorem box30597_4_gram4_left_eq : splitChild? row30597Orientation.signs box30597_4_gram4_run0 0 0 1 2 (152240619956347) false = box30597_4_gram4_left := by decide +kernel

private def box30597_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram4_run0 0 0 1 2 (152240619956347) true).map Grid.toRows)
private def box30597_4_gram4_right : Option (Grid 12) := box30597_4_gram4_rightRows.map Grid.ofRows
private theorem box30597_4_gram4_right_eq : splitChild? row30597Orientation.signs box30597_4_gram4_run0 0 0 1 2 (152240619956347) true = box30597_4_gram4_right := by decide +kernel

private def box30597_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram4_left.bind (run row30597Orientation.signs 32 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174a4b2b7a2b5a2b4a2b1a2b765a26597b4b5a2b4a2a471b761b5a6a675a475647542754075a265b7a2b1a264525471a751a651a175a265715261527052a6215021))).map Grid.toRows)
private def box30597_4_gram5_run0 : Option (Grid 12) := box30597_4_gram5_run0Rows.map Grid.ofRows
private theorem box30597_4_gram5_run0_eq : (box30597_4_gram4_left.bind (run row30597Orientation.signs 32 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174a4b2b7a2b5a2b4a2b1a2b765a26597b4b5a2b4a2a471b761b5a6a675a475647542754075a265b7a2b1a264525471a751a651a175a265715261527052a6215021)) = box30597_4_gram5_run0 := by decide +kernel

private def box30597_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram5_run0.bind (run row30597Orientation.signs 19 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174))).map Grid.toRows)
private def box30597_4_gram5_run32 : Option (Grid 12) := box30597_4_gram5_run32Rows.map Grid.ofRows
private theorem box30597_4_gram5_run32_eq : (box30597_4_gram5_run0.bind (run row30597Orientation.signs 19 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174)) = box30597_4_gram5_run32 := by decide +kernel

private theorem box30597_4_gram5_run : box30597_4_gram4_left.bind (run row30597Orientation.signs 51 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174a4b2b7a2b5a2b4a2b1a2b765a26597b4b5a2b4a2a471b761b5a6a675a475647542754075a265b7a2b1a264525471a751a651a175a265715261527052a6215021) = box30597_4_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174a4b2b7a2b5a2b4a2b1a2b765a26597b4b5a2b4a2a471b761b5a6a675a475647542754075a265b7a2b1a264525471a751a651a175a265715261527052a6215021 box30597_4_gram5_run0_eq (box30597_4_gram5_run32_eq)

def box30597_4_gram5 : Tree 12 := .close 51 0xa2b9b2a6a265a6b1a9219120921092ba91b7b194a941904191b79276b76597b496b4b1949174a4b2b7a2b5a2b4a2b1a2b765a26597b4b5a2b4a2a471b761b5a6a675a475647542754075a265b7a2b1a264525471a751a651a175a265715261527052a6215021
private theorem box30597_4_gram5_checked : box30597_4_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram5_run (by decide +kernel)

private def box30597_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram4_right.bind (run row30597Orientation.signs 12 0x31203210a265a451312085a7a6755471a751617571525021))).map Grid.toRows)
private def box30597_4_gram6_run0 : Option (Grid 12) := box30597_4_gram6_run0Rows.map Grid.ofRows
private theorem box30597_4_gram6_run0_eq : (box30597_4_gram4_right.bind (run row30597Orientation.signs 12 0x31203210a265a451312085a7a6755471a751617571525021)) = box30597_4_gram6_run0 := by decide +kernel

private theorem box30597_4_gram6_run : box30597_4_gram4_right.bind (run row30597Orientation.signs 12 0x31203210a265a451312085a7a6755471a751617571525021) = box30597_4_gram6_run0 :=
  box30597_4_gram6_run0_eq

private def box30597_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram6_run0 0 0 1 10 (69082173159298) false).map Grid.toRows)
private def box30597_4_gram6_left : Option (Grid 12) := box30597_4_gram6_leftRows.map Grid.ofRows
private theorem box30597_4_gram6_left_eq : splitChild? row30597Orientation.signs box30597_4_gram6_run0 0 0 1 10 (69082173159298) false = box30597_4_gram6_left := by decide +kernel

private def box30597_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram6_run0 0 0 1 10 (69082173159298) true).map Grid.toRows)
private def box30597_4_gram6_right : Option (Grid 12) := box30597_4_gram6_rightRows.map Grid.ofRows
private theorem box30597_4_gram6_right_eq : splitChild? row30597Orientation.signs box30597_4_gram6_run0 0 0 1 10 (69082173159298) true = box30597_4_gram6_right := by decide +kernel

private def box30597_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram6_left.bind (run row30597Orientation.signs 10 0x8061816081a58175a2656052506185a7a675a751))).map Grid.toRows)
private def box30597_4_gram7_run0 : Option (Grid 12) := box30597_4_gram7_run0Rows.map Grid.ofRows
private theorem box30597_4_gram7_run0_eq : (box30597_4_gram6_left.bind (run row30597Orientation.signs 10 0x8061816081a58175a2656052506185a7a675a751)) = box30597_4_gram7_run0 := by decide +kernel

private theorem box30597_4_gram7_run : box30597_4_gram6_left.bind (run row30597Orientation.signs 10 0x8061816081a58175a2656052506185a7a675a751) = box30597_4_gram7_run0 :=
  box30597_4_gram7_run0_eq

private def box30597_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram7_run0 0 0 1 2 (165682838430323) false).map Grid.toRows)
private def box30597_4_gram7_left : Option (Grid 12) := box30597_4_gram7_leftRows.map Grid.ofRows
private theorem box30597_4_gram7_left_eq : splitChild? row30597Orientation.signs box30597_4_gram7_run0 0 0 1 2 (165682838430323) false = box30597_4_gram7_left := by decide +kernel

private def box30597_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram7_run0 0 0 1 2 (165682838430323) true).map Grid.toRows)
private def box30597_4_gram7_right : Option (Grid 12) := box30597_4_gram7_rightRows.map Grid.ofRows
private theorem box30597_4_gram7_right_eq : splitChild? row30597Orientation.signs box30597_4_gram7_run0 0 0 1 2 (165682838430323) true = box30597_4_gram7_right := by decide +kernel

private def box30597_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram7_left.bind (run row30597Orientation.signs 18 0xa23132a0a3703170a7307320321031a8a1758175a08371527052a321a021502131203210))).map Grid.toRows)
private def box30597_4_gram8_run0 : Option (Grid 12) := box30597_4_gram8_run0Rows.map Grid.ofRows
private theorem box30597_4_gram8_run0_eq : (box30597_4_gram7_left.bind (run row30597Orientation.signs 18 0xa23132a0a3703170a7307320321031a8a1758175a08371527052a321a021502131203210)) = box30597_4_gram8_run0 := by decide +kernel

private theorem box30597_4_gram8_run : box30597_4_gram7_left.bind (run row30597Orientation.signs 18 0xa23132a0a3703170a7307320321031a8a1758175a08371527052a321a021502131203210) = box30597_4_gram8_run0 :=
  box30597_4_gram8_run0_eq

def box30597_4_gram8 : Tree 12 := .close 18 0xa23132a0a3703170a7307320321031a8a1758175a08371527052a321a021502131203210
private theorem box30597_4_gram8_checked : box30597_4_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram8_run (by decide +kernel)

private def box30597_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram7_right.bind (run row30597Orientation.signs 18 0xa3b2b3a2b3424371a32132a0a37031707320321031a88175a08371527052a321a0215021))).map Grid.toRows)
private def box30597_4_gram9_run0 : Option (Grid 12) := box30597_4_gram9_run0Rows.map Grid.ofRows
private theorem box30597_4_gram9_run0_eq : (box30597_4_gram7_right.bind (run row30597Orientation.signs 18 0xa3b2b3a2b3424371a32132a0a37031707320321031a88175a08371527052a321a0215021)) = box30597_4_gram9_run0 := by decide +kernel

private theorem box30597_4_gram9_run : box30597_4_gram7_right.bind (run row30597Orientation.signs 18 0xa3b2b3a2b3424371a32132a0a37031707320321031a88175a08371527052a321a0215021) = box30597_4_gram9_run0 :=
  box30597_4_gram9_run0_eq

def box30597_4_gram9 : Tree 12 := .close 18 0xa3b2b3a2b3424371a32132a0a37031707320321031a88175a08371527052a321a0215021
private theorem box30597_4_gram9_checked : box30597_4_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram9_run (by decide +kernel)

def box30597_4_gram7 : Tree 12 := .split 10 0x8061816081a58175a2656052506185a7a675a751 1 2 (165682838430323) box30597_4_gram8 box30597_4_gram9
private theorem box30597_4_gram7_checked : box30597_4_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram7_run box30597_4_gram7_left_eq box30597_4_gram7_right_eq box30597_4_gram8_checked box30597_4_gram9_checked

private def box30597_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram6_right.bind (run row30597Orientation.signs 1 0xa061))).map Grid.toRows)
private def box30597_4_gram10_run0 : Option (Grid 12) := box30597_4_gram10_run0Rows.map Grid.ofRows
private theorem box30597_4_gram10_run0_eq : (box30597_4_gram6_right.bind (run row30597Orientation.signs 1 0xa061)) = box30597_4_gram10_run0 := by decide +kernel

private theorem box30597_4_gram10_run : box30597_4_gram6_right.bind (run row30597Orientation.signs 1 0xa061) = box30597_4_gram10_run0 :=
  box30597_4_gram10_run0_eq

private def box30597_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram10_run0 0 0 1 2 (165682838430323) false).map Grid.toRows)
private def box30597_4_gram10_left : Option (Grid 12) := box30597_4_gram10_leftRows.map Grid.ofRows
private theorem box30597_4_gram10_left_eq : splitChild? row30597Orientation.signs box30597_4_gram10_run0 0 0 1 2 (165682838430323) false = box30597_4_gram10_left := by decide +kernel

private def box30597_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram10_run0 0 0 1 2 (165682838430323) true).map Grid.toRows)
private def box30597_4_gram10_right : Option (Grid 12) := box30597_4_gram10_rightRows.map Grid.ofRows
private theorem box30597_4_gram10_right_eq : splitChild? row30597Orientation.signs box30597_4_gram10_run0 0 0 1 2 (165682838430323) true = box30597_4_gram10_right := by decide +kernel

private def box30597_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a1312063ba32bab3716371b761a370317073a8b1a2a370a2657354a061a0215370a675a26573545471a751a651537063208075715261527052605250215320))).map Grid.toRows)
private def box30597_4_gram11_run0 : Option (Grid 12) := box30597_4_gram11_run0Rows.map Grid.ofRows
private theorem box30597_4_gram11_run0_eq : (box30597_4_gram10_left.bind (run row30597Orientation.signs 32 0xa083806363a1312063ba32bab3716371b761a370317073a8b1a2a370a2657354a061a0215370a675a26573545471a751a651537063208075715261527052605250215320)) = box30597_4_gram11_run0 := by decide +kernel

private def box30597_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram11_run0.bind (run row30597Orientation.signs 2 0xa0838063))).map Grid.toRows)
private def box30597_4_gram11_run32 : Option (Grid 12) := box30597_4_gram11_run32Rows.map Grid.ofRows
private theorem box30597_4_gram11_run32_eq : (box30597_4_gram11_run0.bind (run row30597Orientation.signs 2 0xa0838063)) = box30597_4_gram11_run32 := by decide +kernel

private theorem box30597_4_gram11_run : box30597_4_gram10_left.bind (run row30597Orientation.signs 34 0xa083806363a1312063ba32bab3716371b761a370317073a8b1a2a370a2657354a061a0215370a675a26573545471a751a651537063208075715261527052605250215320) = box30597_4_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa083806363a1312063ba32bab3716371b761a370317073a8b1a2a370a2657354a061a0215370a675a26573545471a751a651537063208075715261527052605250215320 box30597_4_gram11_run0_eq (box30597_4_gram11_run32_eq)

def box30597_4_gram11 : Tree 12 := .close 34 0xa083806363a1312063ba32bab3716371b761a370317073a8b1a2a370a2657354a061a0215370a675a26573545471a751a651537063208075715261527052605250215320
private theorem box30597_4_gram11_checked : box30597_4_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram11_run (by decide +kernel)

private def box30597_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram10_right.bind (run row30597Orientation.signs 27 0xa730732032ba73a8a265b371a370317073a8a675a0837052b76180615061a751a37081756175b1a271527052734242a1a321a0215021))).map Grid.toRows)
private def box30597_4_gram12_run0 : Option (Grid 12) := box30597_4_gram12_run0Rows.map Grid.ofRows
private theorem box30597_4_gram12_run0_eq : (box30597_4_gram10_right.bind (run row30597Orientation.signs 27 0xa730732032ba73a8a265b371a370317073a8a675a0837052b76180615061a751a37081756175b1a271527052734242a1a321a0215021)) = box30597_4_gram12_run0 := by decide +kernel

private theorem box30597_4_gram12_run : box30597_4_gram10_right.bind (run row30597Orientation.signs 27 0xa730732032ba73a8a265b371a370317073a8a675a0837052b76180615061a751a37081756175b1a271527052734242a1a321a0215021) = box30597_4_gram12_run0 :=
  box30597_4_gram12_run0_eq

def box30597_4_gram12 : Tree 12 := .close 27 0xa730732032ba73a8a265b371a370317073a8a675a0837052b76180615061a751a37081756175b1a271527052734242a1a321a0215021
private theorem box30597_4_gram12_checked : box30597_4_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram12_run (by decide +kernel)

def box30597_4_gram10 : Tree 12 := .split 1 0xa061 1 2 (165682838430323) box30597_4_gram11 box30597_4_gram12
private theorem box30597_4_gram10_checked : box30597_4_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram10_run box30597_4_gram10_left_eq box30597_4_gram10_right_eq box30597_4_gram11_checked box30597_4_gram12_checked

def box30597_4_gram6 : Tree 12 := .split 12 0x31203210a265a451312085a7a6755471a751617571525021 1 10 (69082173159298) box30597_4_gram7 box30597_4_gram10
private theorem box30597_4_gram6_checked : box30597_4_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram6_run box30597_4_gram6_left_eq box30597_4_gram6_right_eq box30597_4_gram7_checked box30597_4_gram10_checked

def box30597_4_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (152240619956347) box30597_4_gram5 box30597_4_gram6
private theorem box30597_4_gram4_checked : box30597_4_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram4_run box30597_4_gram4_left_eq box30597_4_gram4_right_eq box30597_4_gram5_checked box30597_4_gram6_checked

private theorem box30597_4_gram13_run : box30597_4_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram3_right

private def box30597_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram3_right 0 0 1 2 (150152041822713) false).map Grid.toRows)
private def box30597_4_gram13_left : Option (Grid 12) := box30597_4_gram13_leftRows.map Grid.ofRows
private theorem box30597_4_gram13_left_eq : splitChild? row30597Orientation.signs box30597_4_gram3_right 0 0 1 2 (150152041822713) false = box30597_4_gram13_left := by decide +kernel

private def box30597_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram3_right 0 0 1 2 (150152041822713) true).map Grid.toRows)
private def box30597_4_gram13_right : Option (Grid 12) := box30597_4_gram13_rightRows.map Grid.ofRows
private theorem box30597_4_gram13_right_eq : splitChild? row30597Orientation.signs box30597_4_gram3_right 0 0 1 2 (150152041822713) true = box30597_4_gram13_right := by decide +kernel

private def box30597_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram13_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021))).map Grid.toRows)
private def box30597_4_gram14_run0 : Option (Grid 12) := box30597_4_gram14_run0Rows.map Grid.ofRows
private theorem box30597_4_gram14_run0_eq : (box30597_4_gram13_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021)) = box30597_4_gram14_run0 := by decide +kernel

private theorem box30597_4_gram14_run : box30597_4_gram13_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021) = box30597_4_gram14_run0 :=
  box30597_4_gram14_run0_eq

private def box30597_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram14_run0 0 0 1 10 (108097284448978) false).map Grid.toRows)
private def box30597_4_gram14_left : Option (Grid 12) := box30597_4_gram14_leftRows.map Grid.ofRows
private theorem box30597_4_gram14_left_eq : splitChild? row30597Orientation.signs box30597_4_gram14_run0 0 0 1 10 (108097284448978) false = box30597_4_gram14_left := by decide +kernel

private def box30597_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram14_run0 0 0 1 10 (108097284448978) true).map Grid.toRows)
private def box30597_4_gram14_right : Option (Grid 12) := box30597_4_gram14_rightRows.map Grid.ofRows
private theorem box30597_4_gram14_right_eq : splitChild? row30597Orientation.signs box30597_4_gram14_run0 0 0 1 10 (108097284448978) true = box30597_4_gram14_right := by decide +kernel

private def box30597_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621))).map Grid.toRows)
private def box30597_4_gram15_run0 : Option (Grid 12) := box30597_4_gram15_run0Rows.map Grid.ofRows
private theorem box30597_4_gram15_run0_eq : (box30597_4_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621)) = box30597_4_gram15_run0 := by decide +kernel

private theorem box30597_4_gram15_run : box30597_4_gram14_left.bind (run row30597Orientation.signs 5 0xa265a675a751a451a621) = box30597_4_gram15_run0 :=
  box30597_4_gram15_run0_eq

private def box30597_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram15_run0 0 0 1 2 (135665534281920) false).map Grid.toRows)
private def box30597_4_gram15_left : Option (Grid 12) := box30597_4_gram15_leftRows.map Grid.ofRows
private theorem box30597_4_gram15_left_eq : splitChild? row30597Orientation.signs box30597_4_gram15_run0 0 0 1 2 (135665534281920) false = box30597_4_gram15_left := by decide +kernel

private def box30597_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram15_run0 0 0 1 2 (135665534281920) true).map Grid.toRows)
private def box30597_4_gram15_right : Option (Grid 12) := box30597_4_gram15_rightRows.map Grid.ofRows
private theorem box30597_4_gram15_right_eq : splitChild? row30597Orientation.signs box30597_4_gram15_run0 0 0 1 2 (135665534281920) true = box30597_4_gram15_right := by decide +kernel

private def box30597_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram15_left.bind (run row30597Orientation.signs 26 0xa0b6b094b061a061904191b7407597b491749764b4a2b1a2a47164715471b761a751a265a4b2b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_4_gram16_run0 : Option (Grid 12) := box30597_4_gram16_run0Rows.map Grid.ofRows
private theorem box30597_4_gram16_run0_eq : (box30597_4_gram15_left.bind (run row30597Orientation.signs 26 0xa0b6b094b061a061904191b7407597b491749764b4a2b1a2a47164715471b761a751a265a4b2b1a27152615270526052a6215021)) = box30597_4_gram16_run0 := by decide +kernel

private theorem box30597_4_gram16_run : box30597_4_gram15_left.bind (run row30597Orientation.signs 26 0xa0b6b094b061a061904191b7407597b491749764b4a2b1a2a47164715471b761a751a265a4b2b1a27152615270526052a6215021) = box30597_4_gram16_run0 :=
  box30597_4_gram16_run0_eq

def box30597_4_gram16 : Tree 12 := .close 26 0xa0b6b094b061a061904191b7407597b491749764b4a2b1a2a47164715471b761a751a265a4b2b1a27152615270526052a6215021
private theorem box30597_4_gram16_checked : box30597_4_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram16_run (by decide +kernel)

private def box30597_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram15_right.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a4715471b761b061a75132704076b1a2715261527052605250213210))).map Grid.toRows)
private def box30597_4_gram17_run0 : Option (Grid 12) := box30597_4_gram17_run0Rows.map Grid.ofRows
private theorem box30597_4_gram17_run0_eq : (box30597_4_gram15_right.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a4715471b761b061a75132704076b1a2715261527052605250213210)) = box30597_4_gram17_run0 := by decide +kernel

private theorem box30597_4_gram17_run : box30597_4_gram15_right.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a4715471b761b061a75132704076b1a2715261527052605250213210) = box30597_4_gram17_run0 :=
  box30597_4_gram17_run0_eq

def box30597_4_gram17 : Tree 12 := .close 27 0xa0b6b093b342904143b991b79174a061b3213120427597b4b4a2a4715471b761b061a75132704076b1a2715261527052605250213210
private theorem box30597_4_gram17_checked : box30597_4_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram17_run (by decide +kernel)

def box30597_4_gram15 : Tree 12 := .split 5 0xa265a675a751a451a621 1 2 (135665534281920) box30597_4_gram16 box30597_4_gram17
private theorem box30597_4_gram15_checked : box30597_4_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram15_run box30597_4_gram15_left_eq box30597_4_gram15_right_eq box30597_4_gram16_checked box30597_4_gram17_checked

private def box30597_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram14_right.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
private def box30597_4_gram18_run0 : Option (Grid 12) := box30597_4_gram18_run0Rows.map Grid.ofRows
private theorem box30597_4_gram18_run0_eq : (box30597_4_gram14_right.bind (run row30597Orientation.signs 1 0xa451)) = box30597_4_gram18_run0 := by decide +kernel

private theorem box30597_4_gram18_run : box30597_4_gram14_right.bind (run row30597Orientation.signs 1 0xa451) = box30597_4_gram18_run0 :=
  box30597_4_gram18_run0_eq

private def box30597_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram18_run0 0 0 1 2 (135665534281920) false).map Grid.toRows)
private def box30597_4_gram18_left : Option (Grid 12) := box30597_4_gram18_leftRows.map Grid.ofRows
private theorem box30597_4_gram18_left_eq : splitChild? row30597Orientation.signs box30597_4_gram18_run0 0 0 1 2 (135665534281920) false = box30597_4_gram18_left := by decide +kernel

private def box30597_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram18_run0 0 0 1 2 (135665534281920) true).map Grid.toRows)
private def box30597_4_gram18_right : Option (Grid 12) := box30597_4_gram18_rightRows.map Grid.ofRows
private theorem box30597_4_gram18_right_eq : splitChild? row30597Orientation.signs box30597_4_gram18_run0 0 0 1 2 (135665534281920) true = box30597_4_gram18_right := by decide +kernel

private def box30597_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b791749764b321312040766475b4a2a4715471b761a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_4_gram19_run0 : Option (Grid 12) := box30597_4_gram19_run0Rows.map Grid.ofRows
private theorem box30597_4_gram19_run0_eq : (box30597_4_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b791749764b321312040766475b4a2a4715471b761a7513270b1a27152615270526052a251a051a6215021)) = box30597_4_gram19_run0 := by decide +kernel

private theorem box30597_4_gram19_run : box30597_4_gram18_left.bind (run row30597Orientation.signs 27 0xa0b6b093b342904143b991b791749764b321312040766475b4a2a4715471b761a7513270b1a27152615270526052a251a051a6215021) = box30597_4_gram19_run0 :=
  box30597_4_gram19_run0_eq

def box30597_4_gram19 : Tree 12 := .close 27 0xa0b6b093b342904143b991b791749764b321312040766475b4a2a4715471b761a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_4_gram19_checked : box30597_4_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram19_run (by decide +kernel)

private def box30597_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b342904143b991b7a2659764b32131204076a67564754275b4a2a4715471b761b061a061a751a6513270b1a27152615270526052a25150213210))).map Grid.toRows)
private def box30597_4_gram20_run0 : Option (Grid 12) := box30597_4_gram20_run0Rows.map Grid.ofRows
private theorem box30597_4_gram20_run0_eq : (box30597_4_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b342904143b991b7a2659764b32131204076a67564754275b4a2a4715471b761b061a061a751a6513270b1a27152615270526052a25150213210)) = box30597_4_gram20_run0 := by decide +kernel

private theorem box30597_4_gram20_run : box30597_4_gram18_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093b342904143b991b7a2659764b32131204076a67564754275b4a2a4715471b761b061a061a751a6513270b1a27152615270526052a25150213210) = box30597_4_gram20_run0 :=
  box30597_4_gram20_run0_eq

def box30597_4_gram20 : Tree 12 := .close 32 0xa210a0b6b093b342904143b991b7a2659764b32131204076a67564754275b4a2a4715471b761b061a061a751a6513270b1a27152615270526052a25150213210
private theorem box30597_4_gram20_checked : box30597_4_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram20_run (by decide +kernel)

def box30597_4_gram18 : Tree 12 := .split 1 0xa451 1 2 (135665534281920) box30597_4_gram19 box30597_4_gram20
private theorem box30597_4_gram18_checked : box30597_4_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram18_run box30597_4_gram18_left_eq box30597_4_gram18_right_eq box30597_4_gram19_checked box30597_4_gram20_checked

def box30597_4_gram14 : Tree 12 := .split 7 0x647564525471b062715260525021 1 10 (108097284448978) box30597_4_gram15 box30597_4_gram18
private theorem box30597_4_gram14_checked : box30597_4_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram14_run box30597_4_gram14_left_eq box30597_4_gram14_right_eq box30597_4_gram15_checked box30597_4_gram18_checked

private def box30597_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram13_right.bind (run row30597Orientation.signs 5 0x31203210b06271523120))).map Grid.toRows)
private def box30597_4_gram21_run0 : Option (Grid 12) := box30597_4_gram21_run0Rows.map Grid.ofRows
private theorem box30597_4_gram21_run0_eq : (box30597_4_gram13_right.bind (run row30597Orientation.signs 5 0x31203210b06271523120)) = box30597_4_gram21_run0 := by decide +kernel

private theorem box30597_4_gram21_run : box30597_4_gram13_right.bind (run row30597Orientation.signs 5 0x31203210b06271523120) = box30597_4_gram21_run0 :=
  box30597_4_gram21_run0_eq

private def box30597_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram21_run0 0 0 1 10 (108097284448978) false).map Grid.toRows)
private def box30597_4_gram21_left : Option (Grid 12) := box30597_4_gram21_leftRows.map Grid.ofRows
private theorem box30597_4_gram21_left_eq : splitChild? row30597Orientation.signs box30597_4_gram21_run0 0 0 1 10 (108097284448978) false = box30597_4_gram21_left := by decide +kernel

private def box30597_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram21_run0 0 0 1 10 (108097284448978) true).map Grid.toRows)
private def box30597_4_gram21_right : Option (Grid 12) := box30597_4_gram21_rightRows.map Grid.ofRows
private theorem box30597_4_gram21_right_eq : splitChild? row30597Orientation.signs box30597_4_gram21_run0 0 0 1 10 (108097284448978) true = box30597_4_gram21_right := by decide +kernel

private def box30597_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram21_left.bind (run row30597Orientation.signs 1 0xa751))).map Grid.toRows)
private def box30597_4_gram22_run0 : Option (Grid 12) := box30597_4_gram22_run0Rows.map Grid.ofRows
private theorem box30597_4_gram22_run0_eq : (box30597_4_gram21_left.bind (run row30597Orientation.signs 1 0xa751)) = box30597_4_gram22_run0 := by decide +kernel

private theorem box30597_4_gram22_run : box30597_4_gram21_left.bind (run row30597Orientation.signs 1 0xa751) = box30597_4_gram22_run0 :=
  box30597_4_gram22_run0_eq

private def box30597_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram22_run0 0 0 1 2 (164638549363506) false).map Grid.toRows)
private def box30597_4_gram22_left : Option (Grid 12) := box30597_4_gram22_leftRows.map Grid.ofRows
private theorem box30597_4_gram22_left_eq : splitChild? row30597Orientation.signs box30597_4_gram22_run0 0 0 1 2 (164638549363506) false = box30597_4_gram22_left := by decide +kernel

private def box30597_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram22_run0 0 0 1 2 (164638549363506) true).map Grid.toRows)
private def box30597_4_gram22_right : Option (Grid 12) := box30597_4_gram22_rightRows.map Grid.ofRows
private theorem box30597_4_gram22_right_eq : splitChild? row30597Orientation.signs box30597_4_gram22_run0 0 0 1 2 (164638549363506) true = box30597_4_gram22_right := by decide +kernel

private def box30597_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram22_left.bind (run row30597Orientation.signs 27 0xa731a730312032ba73a8b371b761a37073a8a265b1a2a061a370a67573545471a751a6515370531073a8715261527052a051a3215021))).map Grid.toRows)
private def box30597_4_gram23_run0 : Option (Grid 12) := box30597_4_gram23_run0Rows.map Grid.ofRows
private theorem box30597_4_gram23_run0_eq : (box30597_4_gram22_left.bind (run row30597Orientation.signs 27 0xa731a730312032ba73a8b371b761a37073a8a265b1a2a061a370a67573545471a751a6515370531073a8715261527052a051a3215021)) = box30597_4_gram23_run0 := by decide +kernel

private theorem box30597_4_gram23_run : box30597_4_gram22_left.bind (run row30597Orientation.signs 27 0xa731a730312032ba73a8b371b761a37073a8a265b1a2a061a370a67573545471a751a6515370531073a8715261527052a051a3215021) = box30597_4_gram23_run0 :=
  box30597_4_gram23_run0_eq

def box30597_4_gram23 : Tree 12 := .close 27 0xa731a730312032ba73a8b371b761a37073a8a265b1a2a061a370a67573545471a751a6515370531073a8715261527052a051a3215021
private theorem box30597_4_gram23_checked : box30597_4_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram23_run (by decide +kernel)

private def box30597_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram22_right.bind (run row30597Orientation.signs 32 0xb0838073b3a2b07273b17381b871b371a3718061b7313170321073a831a881a78175a370816073a885a77052b761a0615061a751a65181756175b1a271526052a251a051a3215021))).map Grid.toRows)
private def box30597_4_gram24_run0 : Option (Grid 12) := box30597_4_gram24_run0Rows.map Grid.ofRows
private theorem box30597_4_gram24_run0_eq : (box30597_4_gram22_right.bind (run row30597Orientation.signs 32 0xb0838073b3a2b07273b17381b871b371a3718061b7313170321073a831a881a78175a370816073a885a77052b761a0615061a751a65181756175b1a271526052a251a051a3215021)) = box30597_4_gram24_run0 := by decide +kernel

private def box30597_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram24_run0.bind (run row30597Orientation.signs 4 0xb0838073b3a2b072))).map Grid.toRows)
private def box30597_4_gram24_run32 : Option (Grid 12) := box30597_4_gram24_run32Rows.map Grid.ofRows
private theorem box30597_4_gram24_run32_eq : (box30597_4_gram24_run0.bind (run row30597Orientation.signs 4 0xb0838073b3a2b072)) = box30597_4_gram24_run32 := by decide +kernel

private theorem box30597_4_gram24_run : box30597_4_gram22_right.bind (run row30597Orientation.signs 36 0xb0838073b3a2b07273b17381b871b371a3718061b7313170321073a831a881a78175a370816073a885a77052b761a0615061a751a65181756175b1a271526052a251a051a3215021) = box30597_4_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb0838073b3a2b07273b17381b871b371a3718061b7313170321073a831a881a78175a370816073a885a77052b761a0615061a751a65181756175b1a271526052a251a051a3215021 box30597_4_gram24_run0_eq (box30597_4_gram24_run32_eq)

def box30597_4_gram24 : Tree 12 := .close 36 0xb0838073b3a2b07273b17381b871b371a3718061b7313170321073a831a881a78175a370816073a885a77052b761a0615061a751a65181756175b1a271526052a251a051a3215021
private theorem box30597_4_gram24_checked : box30597_4_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram24_run (by decide +kernel)

def box30597_4_gram22 : Tree 12 := .split 1 0xa751 1 2 (164638549363506) box30597_4_gram23 box30597_4_gram24
private theorem box30597_4_gram22_checked : box30597_4_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram22_run box30597_4_gram22_left_eq box30597_4_gram22_right_eq box30597_4_gram23_checked box30597_4_gram24_checked

private theorem box30597_4_gram25_run : box30597_4_gram21_right.bind (run row30597Orientation.signs 0 0x0) = box30597_4_gram21_right :=
  run_from_zero row30597Orientation.signs 0 box30597_4_gram21_right

private def box30597_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram21_right 0 0 1 2 (164638549363506) false).map Grid.toRows)
private def box30597_4_gram25_left : Option (Grid 12) := box30597_4_gram25_leftRows.map Grid.ofRows
private theorem box30597_4_gram25_left_eq : splitChild? row30597Orientation.signs box30597_4_gram21_right 0 0 1 2 (164638549363506) false = box30597_4_gram25_left := by decide +kernel

private def box30597_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_4_gram21_right 0 0 1 2 (164638549363506) true).map Grid.toRows)
private def box30597_4_gram25_right : Option (Grid 12) := box30597_4_gram25_rightRows.map Grid.ofRows
private theorem box30597_4_gram25_right_eq : splitChild? row30597Orientation.signs box30597_4_gram21_right 0 0 1 2 (164638549363506) true = box30597_4_gram25_right := by decide +kernel

private def box30597_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram25_left.bind (run row30597Orientation.signs 31 0x50b6b576b083807373b1b871b3718061b731b3213270317073a881a78175a37073a885a7b761a061a751a651a321b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_4_gram26_run0 : Option (Grid 12) := box30597_4_gram26_run0Rows.map Grid.ofRows
private theorem box30597_4_gram26_run0_eq : (box30597_4_gram25_left.bind (run row30597Orientation.signs 31 0x50b6b576b083807373b1b871b3718061b731b3213270317073a881a78175a37073a885a7b761a061a751a651a321b1a27152615270526052a251a0515021)) = box30597_4_gram26_run0 := by decide +kernel

private theorem box30597_4_gram26_run : box30597_4_gram25_left.bind (run row30597Orientation.signs 31 0x50b6b576b083807373b1b871b3718061b731b3213270317073a881a78175a37073a885a7b761a061a751a651a321b1a27152615270526052a251a0515021) = box30597_4_gram26_run0 :=
  box30597_4_gram26_run0_eq

def box30597_4_gram26 : Tree 12 := .close 31 0x50b6b576b083807373b1b871b3718061b731b3213270317073a881a78175a37073a885a7b761a061a751a651a321b1a27152615270526052a251a0515021
private theorem box30597_4_gram26_checked : box30597_4_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box30597_4_gram26_run (by decide +kernel)

private def box30597_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram25_right.bind (run row30597Orientation.signs 32 0xb083b0738073b37273b173813170816073a881a7a781b8718671a3718175807573545370816085a7735470525471b761b0615061a7515370531081756175b1a2715270526052a2515021))).map Grid.toRows)
private def box30597_4_gram27_run0 : Option (Grid 12) := box30597_4_gram27_run0Rows.map Grid.ofRows
private theorem box30597_4_gram27_run0_eq : (box30597_4_gram25_right.bind (run row30597Orientation.signs 32 0xb083b0738073b37273b173813170816073a881a7a781b8718671a3718175807573545370816085a7735470525471b761b0615061a7515370531081756175b1a2715270526052a2515021)) = box30597_4_gram27_run0 := by decide +kernel

private def box30597_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_4_gram27_run0.bind (run row30597Orientation.signs 5 0xb083b0738073b37273b1))).map Grid.toRows)
private def box30597_4_gram27_run32 : Option (Grid 12) := box30597_4_gram27_run32Rows.map Grid.ofRows
private theorem box30597_4_gram27_run32_eq : (box30597_4_gram27_run0.bind (run row30597Orientation.signs 5 0xb083b0738073b37273b1)) = box30597_4_gram27_run32 := by decide +kernel

private theorem box30597_4_gram27_run : box30597_4_gram25_right.bind (run row30597Orientation.signs 37 0xb083b0738073b37273b173813170816073a881a7a781b8718671a3718175807573545370816085a7735470525471b761b0615061a7515370531081756175b1a2715270526052a2515021) = box30597_4_gram27_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0xb083b0738073b37273b173813170816073a881a7a781b8718671a3718175807573545370816085a7735470525471b761b0615061a7515370531081756175b1a2715270526052a2515021 box30597_4_gram27_run0_eq (box30597_4_gram27_run32_eq)

def box30597_4_gram27 : Tree 12 := .close 37 0xb083b0738073b37273b173813170816073a881a7a781b8718671a3718175807573545370816085a7735470525471b761b0615061a7515370531081756175b1a2715270526052a2515021
private theorem box30597_4_gram27_checked : box30597_4_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box30597_4_gram27_run (by decide +kernel)

def box30597_4_gram25 : Tree 12 := .split 0 0x0 1 2 (164638549363506) box30597_4_gram26 box30597_4_gram27
private theorem box30597_4_gram25_checked : box30597_4_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram25_run box30597_4_gram25_left_eq box30597_4_gram25_right_eq box30597_4_gram26_checked box30597_4_gram27_checked

def box30597_4_gram21 : Tree 12 := .split 5 0x31203210b06271523120 1 10 (108097284448978) box30597_4_gram22 box30597_4_gram25
private theorem box30597_4_gram21_checked : box30597_4_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram21_run box30597_4_gram21_left_eq box30597_4_gram21_right_eq box30597_4_gram22_checked box30597_4_gram25_checked

def box30597_4_gram13 : Tree 12 := .split 0 0x0 1 2 (150152041822713) box30597_4_gram14 box30597_4_gram21
private theorem box30597_4_gram13_checked : box30597_4_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram13_run box30597_4_gram13_left_eq box30597_4_gram13_right_eq box30597_4_gram14_checked box30597_4_gram21_checked

def box30597_4_gram3 : Tree 12 := .split 1 0x3210 1 10 (88589728804138) box30597_4_gram4 box30597_4_gram13
private theorem box30597_4_gram3_checked : box30597_4_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_4_gram3_run box30597_4_gram3_left_eq box30597_4_gram3_right_eq box30597_4_gram4_checked box30597_4_gram13_checked

def box30597_4_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (121179026741128) box30597_4_gram2 box30597_4_gram3
theorem box30597_4_gram1_checked : box30597_4_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_4_gram1_run box30597_4_gram1_left_eq box30597_4_gram1_right_eq box30597_4_gram2_checked box30597_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
