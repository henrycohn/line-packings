module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box02.Bounds

/-! # Gram checks for row 30597 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051))).map Grid.toRows)
private def box30597_2_gram1_run0 : Option (Grid 12) := box30597_2_gram1_run0Rows.map Grid.ofRows
private theorem box30597_2_gram1_run0_eq : (box30597_2_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051)) = box30597_2_gram1_run0 := by decide +kernel

private theorem box30597_2_gram1_run : box30597_2_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051) = box30597_2_gram1_run0 :=
  box30597_2_gram1_run0_eq

private def box30597_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram1_run0 0 0 1 2 (122284370415523) false).map Grid.toRows)
private def box30597_2_gram1_left : Option (Grid 12) := box30597_2_gram1_leftRows.map Grid.ofRows
private theorem box30597_2_gram1_left_eq : splitChild? row30597Orientation.signs box30597_2_gram1_run0 0 0 1 2 (122284370415523) false = box30597_2_gram1_left := by decide +kernel

private def box30597_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram1_run0 0 0 1 2 (122284370415523) true).map Grid.toRows)
private def box30597_2_gram1_right : Option (Grid 12) := box30597_2_gram1_rightRows.map Grid.ofRows
private theorem box30597_2_gram1_right_eq : splitChild? row30597Orientation.signs box30597_2_gram1_run0 0 0 1 2 (122284370415523) true = box30597_2_gram1_right := by decide +kernel

private def box30597_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154a4b2b4a2b1a271525471b761a475427521754075a2657154715270525471b561a6215021a175617521757154b7a2b1a2b062715254712175a765a2657152a621))).map Grid.toRows)
private def box30597_2_gram2_run0 : Option (Grid 12) := box30597_2_gram2_run0Rows.map Grid.ofRows
private theorem box30597_2_gram2_run0_eq : (box30597_2_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154a4b2b4a2b1a271525471b761a475427521754075a2657154715270525471b561a6215021a175617521757154b7a2b1a2b062715254712175a765a2657152a621)) = box30597_2_gram2_run0 := by decide +kernel

private def box30597_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram2_run0.bind (run row30597Orientation.signs 31 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154))).map Grid.toRows)
private def box30597_2_gram2_run32 : Option (Grid 12) := box30597_2_gram2_run32Rows.map Grid.ofRows
private theorem box30597_2_gram2_run32_eq : (box30597_2_gram2_run0.bind (run row30597Orientation.signs 31 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154)) = box30597_2_gram2_run32 := by decide +kernel

private theorem box30597_2_gram2_run : box30597_2_gram1_left.bind (run row30597Orientation.signs 63 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154a4b2b4a2b1a271525471b761a475427521754075a2657154715270525471b561a6215021a175617521757154b7a2b1a2b062715254712175a765a2657152a621) = box30597_2_gram2_run32 :=
  run_from_eq row30597Orientation.signs 32 31 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154a4b2b4a2b1a271525471b761a475427521754075a2657154715270525471b561a6215021a175617521757154b7a2b1a2b062715254712175a765a2657152a621 box30597_2_gram2_run0_eq (box30597_2_gram2_run32_eq)

def box30597_2_gram2 : Tree 12 := .close 63 0x40b990b797b4b094b061405150214021b170b760b07642752175b765b0947154b5a2b4a26152705260525471b7614051a42150214021b576427521757154a4b2b4a2b1a271525471b761a475427521754075a2657154715270525471b561a6215021a175617521757154b7a2b1a2b062715254712175a765a2657152a621
private theorem box30597_2_gram2_checked : box30597_2_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram2_run (by decide +kernel)

private def box30597_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_2_gram3_run0 : Option (Grid 12) := box30597_2_gram3_run0Rows.map Grid.ofRows
private theorem box30597_2_gram3_run0_eq : (box30597_2_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_2_gram3_run0 := by decide +kernel

private theorem box30597_2_gram3_run : box30597_2_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_2_gram3_run0 :=
  box30597_2_gram3_run0_eq

private def box30597_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram3_run0 0 0 1 10 (84049382867961) false).map Grid.toRows)
private def box30597_2_gram3_left : Option (Grid 12) := box30597_2_gram3_leftRows.map Grid.ofRows
private theorem box30597_2_gram3_left_eq : splitChild? row30597Orientation.signs box30597_2_gram3_run0 0 0 1 10 (84049382867961) false = box30597_2_gram3_left := by decide +kernel

private def box30597_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram3_run0 0 0 1 10 (84049382867961) true).map Grid.toRows)
private def box30597_2_gram3_right : Option (Grid 12) := box30597_2_gram3_rightRows.map Grid.ofRows
private theorem box30597_2_gram3_right_eq : splitChild? row30597Orientation.signs box30597_2_gram3_run0 0 0 1 10 (84049382867961) true = box30597_2_gram3_right := by decide +kernel

private def box30597_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram3_left.bind (run row30597Orientation.signs 2 0x71a5a651))).map Grid.toRows)
private def box30597_2_gram4_run0 : Option (Grid 12) := box30597_2_gram4_run0Rows.map Grid.ofRows
private theorem box30597_2_gram4_run0_eq : (box30597_2_gram3_left.bind (run row30597Orientation.signs 2 0x71a5a651)) = box30597_2_gram4_run0 := by decide +kernel

private theorem box30597_2_gram4_run : box30597_2_gram3_left.bind (run row30597Orientation.signs 2 0x71a5a651) = box30597_2_gram4_run0 :=
  box30597_2_gram4_run0_eq

private def box30597_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram4_run0 0 0 1 2 (152900981502753) false).map Grid.toRows)
private def box30597_2_gram4_left : Option (Grid 12) := box30597_2_gram4_leftRows.map Grid.ofRows
private theorem box30597_2_gram4_left_eq : splitChild? row30597Orientation.signs box30597_2_gram4_run0 0 0 1 2 (152900981502753) false = box30597_2_gram4_left := by decide +kernel

private def box30597_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram4_run0 0 0 1 2 (152900981502753) true).map Grid.toRows)
private def box30597_2_gram4_right : Option (Grid 12) := box30597_2_gram4_rightRows.map Grid.ofRows
private theorem box30597_2_gram4_right_eq : splitChild? row30597Orientation.signs box30597_2_gram4_run0 0 0 1 2 (152900981502753) true = box30597_2_gram4_right := by decide +kernel

private def box30597_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram4_left.bind (run row30597Orientation.signs 32 0x921092ba927691b4b194a941904191b797b496b4b1949174b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a17571526152705260525021))).map Grid.toRows)
private def box30597_2_gram5_run0 : Option (Grid 12) := box30597_2_gram5_run0Rows.map Grid.ofRows
private theorem box30597_2_gram5_run0_eq : (box30597_2_gram4_left.bind (run row30597Orientation.signs 32 0x921092ba927691b4b194a941904191b797b496b4b1949174b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a17571526152705260525021)) = box30597_2_gram5_run0 := by decide +kernel

private def box30597_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram5_run0.bind (run row30597Orientation.signs 6 0x921092ba927691b4b194a941))).map Grid.toRows)
private def box30597_2_gram5_run32 : Option (Grid 12) := box30597_2_gram5_run32Rows.map Grid.ofRows
private theorem box30597_2_gram5_run32_eq : (box30597_2_gram5_run0.bind (run row30597Orientation.signs 6 0x921092ba927691b4b194a941)) = box30597_2_gram5_run32 := by decide +kernel

private theorem box30597_2_gram5_run : box30597_2_gram4_left.bind (run row30597Orientation.signs 38 0x921092ba927691b4b194a941904191b797b496b4b1949174b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a17571526152705260525021) = box30597_2_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0x921092ba927691b4b194a941904191b797b496b4b1949174b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a17571526152705260525021 box30597_2_gram5_run0_eq (box30597_2_gram5_run32_eq)

def box30597_2_gram5 : Tree 12 := .close 38 0x921092ba927691b4b194a941904191b797b496b4b1949174b4a2b1a2b765a26597b4a4b2b7a2b5a2b4a2a471b5a64076a675a4756475a26564525471a751a651a17571526152705260525021
private theorem box30597_2_gram5_checked : box30597_2_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram5_run (by decide +kernel)

private def box30597_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram4_right.bind (run row30597Orientation.signs 16 0x32108160312032108175a2653120321085a7a67560525061a751617571525021))).map Grid.toRows)
private def box30597_2_gram6_run0 : Option (Grid 12) := box30597_2_gram6_run0Rows.map Grid.ofRows
private theorem box30597_2_gram6_run0_eq : (box30597_2_gram4_right.bind (run row30597Orientation.signs 16 0x32108160312032108175a2653120321085a7a67560525061a751617571525021)) = box30597_2_gram6_run0 := by decide +kernel

private theorem box30597_2_gram6_run : box30597_2_gram4_right.bind (run row30597Orientation.signs 16 0x32108160312032108175a2653120321085a7a67560525061a751617571525021) = box30597_2_gram6_run0 :=
  box30597_2_gram6_run0_eq

private def box30597_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram6_run0 0 0 1 10 (63908248202736) false).map Grid.toRows)
private def box30597_2_gram6_left : Option (Grid 12) := box30597_2_gram6_leftRows.map Grid.ofRows
private theorem box30597_2_gram6_left_eq : splitChild? row30597Orientation.signs box30597_2_gram6_run0 0 0 1 10 (63908248202736) false = box30597_2_gram6_left := by decide +kernel

private def box30597_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram6_run0 0 0 1 10 (63908248202736) true).map Grid.toRows)
private def box30597_2_gram6_right : Option (Grid 12) := box30597_2_gram6_rightRows.map Grid.ofRows
private theorem box30597_2_gram6_right_eq : splitChild? row30597Orientation.signs box30597_2_gram6_run0 0 0 1 10 (63908248202736) true = box30597_2_gram6_right := by decide +kernel

private def box30597_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram6_left.bind (run row30597Orientation.signs 14 0x21a0a0838061a3213120321031a881a5a32185a7a265a061a751a651))).map Grid.toRows)
private def box30597_2_gram7_run0 : Option (Grid 12) := box30597_2_gram7_run0Rows.map Grid.ofRows
private theorem box30597_2_gram7_run0_eq : (box30597_2_gram6_left.bind (run row30597Orientation.signs 14 0x21a0a0838061a3213120321031a881a5a32185a7a265a061a751a651)) = box30597_2_gram7_run0 := by decide +kernel

private theorem box30597_2_gram7_run : box30597_2_gram6_left.bind (run row30597Orientation.signs 14 0x21a0a0838061a3213120321031a881a5a32185a7a265a061a751a651) = box30597_2_gram7_run0 :=
  box30597_2_gram7_run0_eq

def box30597_2_gram7 : Tree 12 := .close 14 0x21a0a0838061a3213120321031a881a5a32185a7a265a061a751a651
private theorem box30597_2_gram7_checked : box30597_2_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram7_run (by decide +kernel)

private theorem box30597_2_gram8_run : box30597_2_gram6_right.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram6_right :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram6_right

private def box30597_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram6_right 0 0 1 2 (167119876441545) false).map Grid.toRows)
private def box30597_2_gram8_left : Option (Grid 12) := box30597_2_gram8_leftRows.map Grid.ofRows
private theorem box30597_2_gram8_left_eq : splitChild? row30597Orientation.signs box30597_2_gram6_right 0 0 1 2 (167119876441545) false = box30597_2_gram8_left := by decide +kernel

private def box30597_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram6_right 0 0 1 2 (167119876441545) true).map Grid.toRows)
private def box30597_2_gram8_right : Option (Grid 12) := box30597_2_gram8_rightRows.map Grid.ofRows
private theorem box30597_2_gram8_right_eq : splitChild? row30597Orientation.signs box30597_2_gram6_right 0 0 1 2 (167119876441545) true = box30597_2_gram8_right := by decide +kernel

private def box30597_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram8_left.bind (run row30597Orientation.signs 32 0xa73073a8a083a752705250a1a021a370a120a21073a8a0838061a021a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a3705370a0657152615270526052a321a02150215320))).map Grid.toRows)
private def box30597_2_gram9_run0 : Option (Grid 12) := box30597_2_gram9_run0Rows.map Grid.ofRows
private theorem box30597_2_gram9_run0_eq : (box30597_2_gram8_left.bind (run row30597Orientation.signs 32 0xa73073a8a083a752705250a1a021a370a120a21073a8a0838061a021a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a3705370a0657152615270526052a321a02150215320)) = box30597_2_gram9_run0 := by decide +kernel

private def box30597_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram9_run0.bind (run row30597Orientation.signs 9 0xa73073a8a083a752705250a1a021a370a120))).map Grid.toRows)
private def box30597_2_gram9_run32 : Option (Grid 12) := box30597_2_gram9_run32Rows.map Grid.ofRows
private theorem box30597_2_gram9_run32_eq : (box30597_2_gram9_run0.bind (run row30597Orientation.signs 9 0xa73073a8a083a752705250a1a021a370a120)) = box30597_2_gram9_run32 := by decide +kernel

private theorem box30597_2_gram9_run : box30597_2_gram8_left.bind (run row30597Orientation.signs 41 0xa73073a8a083a752705250a1a021a370a120a21073a8a0838061a021a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a3705370a0657152615270526052a321a02150215320) = box30597_2_gram9_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa73073a8a083a752705250a1a021a370a120a21073a8a0838061a021a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a3705370a0657152615270526052a321a02150215320 box30597_2_gram9_run0_eq (box30597_2_gram9_run32_eq)

def box30597_2_gram9 : Tree 12 := .close 41 0xa73073a8a083a752705250a1a021a370a120a21073a8a0838061a021a37073a88175a265a083a021a37085a7a675a2657354a08354718061a751a651a3705370a0657152615270526052a321a02150215320
private theorem box30597_2_gram9_checked : box30597_2_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram9_run (by decide +kernel)

private def box30597_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram8_right.bind (run row30597Orientation.signs 23 0x73a173a0a3703170a73073a8a065a083a37073a8a6757052a061806170615061a7516175607271527052a3215021))).map Grid.toRows)
private def box30597_2_gram10_run0 : Option (Grid 12) := box30597_2_gram10_run0Rows.map Grid.ofRows
private theorem box30597_2_gram10_run0_eq : (box30597_2_gram8_right.bind (run row30597Orientation.signs 23 0x73a173a0a3703170a73073a8a065a083a37073a8a6757052a061806170615061a7516175607271527052a3215021)) = box30597_2_gram10_run0 := by decide +kernel

private theorem box30597_2_gram10_run : box30597_2_gram8_right.bind (run row30597Orientation.signs 23 0x73a173a0a3703170a73073a8a065a083a37073a8a6757052a061806170615061a7516175607271527052a3215021) = box30597_2_gram10_run0 :=
  box30597_2_gram10_run0_eq

def box30597_2_gram10 : Tree 12 := .close 23 0x73a173a0a3703170a73073a8a065a083a37073a8a6757052a061806170615061a7516175607271527052a3215021
private theorem box30597_2_gram10_checked : box30597_2_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram10_run (by decide +kernel)

def box30597_2_gram8 : Tree 12 := .split 0 0x0 1 2 (167119876441545) box30597_2_gram9 box30597_2_gram10
private theorem box30597_2_gram8_checked : box30597_2_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram8_run box30597_2_gram8_left_eq box30597_2_gram8_right_eq box30597_2_gram9_checked box30597_2_gram10_checked

def box30597_2_gram6 : Tree 12 := .split 16 0x32108160312032108175a2653120321085a7a67560525061a751617571525021 1 10 (63908248202736) box30597_2_gram7 box30597_2_gram8
private theorem box30597_2_gram6_checked : box30597_2_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram6_run box30597_2_gram6_left_eq box30597_2_gram6_right_eq box30597_2_gram7_checked box30597_2_gram8_checked

def box30597_2_gram4 : Tree 12 := .split 2 0x71a5a651 1 2 (152900981502753) box30597_2_gram5 box30597_2_gram6
private theorem box30597_2_gram4_checked : box30597_2_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram4_run box30597_2_gram4_left_eq box30597_2_gram4_right_eq box30597_2_gram5_checked box30597_2_gram6_checked

private theorem box30597_2_gram11_run : box30597_2_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram3_right

private def box30597_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram3_right 0 0 1 2 (151811570897930) false).map Grid.toRows)
private def box30597_2_gram11_left : Option (Grid 12) := box30597_2_gram11_leftRows.map Grid.ofRows
private theorem box30597_2_gram11_left_eq : splitChild? row30597Orientation.signs box30597_2_gram3_right 0 0 1 2 (151811570897930) false = box30597_2_gram11_left := by decide +kernel

private def box30597_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram3_right 0 0 1 2 (151811570897930) true).map Grid.toRows)
private def box30597_2_gram11_right : Option (Grid 12) := box30597_2_gram11_rightRows.map Grid.ofRows
private theorem box30597_2_gram11_right_eq : splitChild? row30597Orientation.signs box30597_2_gram3_right 0 0 1 2 (151811570897930) true = box30597_2_gram11_right := by decide +kernel

private def box30597_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram11_left.bind (run row30597Orientation.signs 8 0x647564525471b0627152705260525021))).map Grid.toRows)
private def box30597_2_gram12_run0 : Option (Grid 12) := box30597_2_gram12_run0Rows.map Grid.ofRows
private theorem box30597_2_gram12_run0_eq : (box30597_2_gram11_left.bind (run row30597Orientation.signs 8 0x647564525471b0627152705260525021)) = box30597_2_gram12_run0 := by decide +kernel

private theorem box30597_2_gram12_run : box30597_2_gram11_left.bind (run row30597Orientation.signs 8 0x647564525471b0627152705260525021) = box30597_2_gram12_run0 :=
  box30597_2_gram12_run0_eq

private def box30597_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram12_run0 0 0 1 10 (104190517533186) false).map Grid.toRows)
private def box30597_2_gram12_left : Option (Grid 12) := box30597_2_gram12_leftRows.map Grid.ofRows
private theorem box30597_2_gram12_left_eq : splitChild? row30597Orientation.signs box30597_2_gram12_run0 0 0 1 10 (104190517533186) false = box30597_2_gram12_left := by decide +kernel

private def box30597_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram12_run0 0 0 1 10 (104190517533186) true).map Grid.toRows)
private def box30597_2_gram12_right : Option (Grid 12) := box30597_2_gram12_rightRows.map Grid.ofRows
private theorem box30597_2_gram12_right_eq : splitChild? row30597Orientation.signs box30597_2_gram12_run0 0 0 1 10 (104190517533186) true = box30597_2_gram12_right := by decide +kernel

private def box30597_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram12_left.bind (run row30597Orientation.signs 6 0xb076a265b761b1a2a451a621))).map Grid.toRows)
private def box30597_2_gram13_run0 : Option (Grid 12) := box30597_2_gram13_run0Rows.map Grid.ofRows
private theorem box30597_2_gram13_run0_eq : (box30597_2_gram12_left.bind (run row30597Orientation.signs 6 0xb076a265b761b1a2a451a621)) = box30597_2_gram13_run0 := by decide +kernel

private theorem box30597_2_gram13_run : box30597_2_gram12_left.bind (run row30597Orientation.signs 6 0xb076a265b761b1a2a451a621) = box30597_2_gram13_run0 :=
  box30597_2_gram13_run0_eq

private def box30597_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram13_run0 0 0 1 2 (137047970656726) false).map Grid.toRows)
private def box30597_2_gram13_left : Option (Grid 12) := box30597_2_gram13_leftRows.map Grid.ofRows
private theorem box30597_2_gram13_left_eq : splitChild? row30597Orientation.signs box30597_2_gram13_run0 0 0 1 2 (137047970656726) false = box30597_2_gram13_left := by decide +kernel

private def box30597_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram13_run0 0 0 1 2 (137047970656726) true).map Grid.toRows)
private def box30597_2_gram13_right : Option (Grid 12) := box30597_2_gram13_rightRows.map Grid.ofRows
private theorem box30597_2_gram13_right_eq : splitChild? row30597Orientation.signs box30597_2_gram13_run0 0 0 1 2 (137047970656726) true = box30597_2_gram13_right := by decide +kernel

private def box30597_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram13_left.bind (run row30597Orientation.signs 20 0xa210a0b6a675b094b4a2a4714071b061a061a7514076a265a4b2b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_2_gram14_run0 : Option (Grid 12) := box30597_2_gram14_run0Rows.map Grid.ofRows
private theorem box30597_2_gram14_run0_eq : (box30597_2_gram13_left.bind (run row30597Orientation.signs 20 0xa210a0b6a675b094b4a2a4714071b061a061a7514076a265a4b2b1a27152615270526052a6215021)) = box30597_2_gram14_run0 := by decide +kernel

private theorem box30597_2_gram14_run : box30597_2_gram13_left.bind (run row30597Orientation.signs 20 0xa210a0b6a675b094b4a2a4714071b061a061a7514076a265a4b2b1a27152615270526052a6215021) = box30597_2_gram14_run0 :=
  box30597_2_gram14_run0_eq

def box30597_2_gram14 : Tree 12 := .close 20 0xa210a0b6a675b094b4a2a4714071b061a061a7514076a265a4b2b1a27152615270526052a6215021
private theorem box30597_2_gram14_checked : box30597_2_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram14_run (by decide +kernel)

private def box30597_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram13_right.bind (run row30597Orientation.signs 27 0xa0b6b094b4a2904191b7a26591744076a6756475427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021))).map Grid.toRows)
private def box30597_2_gram15_run0 : Option (Grid 12) := box30597_2_gram15_run0Rows.map Grid.ofRows
private theorem box30597_2_gram15_run0_eq : (box30597_2_gram13_right.bind (run row30597Orientation.signs 27 0xa0b6b094b4a2904191b7a26591744076a6756475427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021)) = box30597_2_gram15_run0 := by decide +kernel

private theorem box30597_2_gram15_run : box30597_2_gram13_right.bind (run row30597Orientation.signs 27 0xa0b6b094b4a2904191b7a26591744076a6756475427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021) = box30597_2_gram15_run0 :=
  box30597_2_gram15_run0_eq

def box30597_2_gram15 : Tree 12 := .close 27 0xa0b6b094b4a2904191b7a26591744076a6756475427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021
private theorem box30597_2_gram15_checked : box30597_2_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram15_run (by decide +kernel)

def box30597_2_gram13 : Tree 12 := .split 6 0xb076a265b761b1a2a451a621 1 2 (137047970656726) box30597_2_gram14 box30597_2_gram15
private theorem box30597_2_gram13_checked : box30597_2_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram13_run box30597_2_gram13_left_eq box30597_2_gram13_right_eq box30597_2_gram14_checked box30597_2_gram15_checked

private theorem box30597_2_gram16_run : box30597_2_gram12_right.bind (run row30597Orientation.signs 0 0x0) = box30597_2_gram12_right :=
  run_from_zero row30597Orientation.signs 0 box30597_2_gram12_right

private def box30597_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram12_right 0 0 1 2 (137047970656726) false).map Grid.toRows)
private def box30597_2_gram16_left : Option (Grid 12) := box30597_2_gram16_leftRows.map Grid.ofRows
private theorem box30597_2_gram16_left_eq : splitChild? row30597Orientation.signs box30597_2_gram12_right 0 0 1 2 (137047970656726) false = box30597_2_gram16_left := by decide +kernel

private def box30597_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram12_right 0 0 1 2 (137047970656726) true).map Grid.toRows)
private def box30597_2_gram16_right : Option (Grid 12) := box30597_2_gram16_rightRows.map Grid.ofRows
private theorem box30597_2_gram16_right_eq : splitChild? row30597Orientation.signs box30597_2_gram12_right 0 0 1 2 (137047970656726) true = box30597_2_gram16_right := by decide +kernel

private def box30597_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram16_left.bind (run row30597Orientation.signs 26 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a2715261527052a251a051a6215021))).map Grid.toRows)
private def box30597_2_gram17_run0 : Option (Grid 12) := box30597_2_gram17_run0Rows.map Grid.ofRows
private theorem box30597_2_gram17_run0_eq : (box30597_2_gram16_left.bind (run row30597Orientation.signs 26 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a2715261527052a251a051a6215021)) = box30597_2_gram17_run0 := by decide +kernel

private theorem box30597_2_gram17_run : box30597_2_gram16_left.bind (run row30597Orientation.signs 26 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a2715261527052a251a051a6215021) = box30597_2_gram17_run0 :=
  box30597_2_gram17_run0_eq

def box30597_2_gram17 : Tree 12 := .close 26 0xa0b6b093b342904143b991b79174b321312097b4b4a2a471b761a75132704076a475a765b1a2715261527052a251a051a6215021
private theorem box30597_2_gram17_checked : box30597_2_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram17_run (by decide +kernel)

private def box30597_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram16_right.bind (run row30597Orientation.signs 32 0xb093b371b0619041317073a891b7b761a3707354537097647354a06153704076a67564757354a6725471a7515370b1a27152615270526052a251a3215021532031203210))).map Grid.toRows)
private def box30597_2_gram18_run0 : Option (Grid 12) := box30597_2_gram18_run0Rows.map Grid.ofRows
private theorem box30597_2_gram18_run0_eq : (box30597_2_gram16_right.bind (run row30597Orientation.signs 32 0xb093b371b0619041317073a891b7b761a3707354537097647354a06153704076a67564757354a6725471a7515370b1a27152615270526052a251a3215021532031203210)) = box30597_2_gram18_run0 := by decide +kernel

private def box30597_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram18_run0.bind (run row30597Orientation.signs 2 0xb093b371))).map Grid.toRows)
private def box30597_2_gram18_run32 : Option (Grid 12) := box30597_2_gram18_run32Rows.map Grid.ofRows
private theorem box30597_2_gram18_run32_eq : (box30597_2_gram18_run0.bind (run row30597Orientation.signs 2 0xb093b371)) = box30597_2_gram18_run32 := by decide +kernel

private theorem box30597_2_gram18_run : box30597_2_gram16_right.bind (run row30597Orientation.signs 34 0xb093b371b0619041317073a891b7b761a3707354537097647354a06153704076a67564757354a6725471a7515370b1a27152615270526052a251a3215021532031203210) = box30597_2_gram18_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xb093b371b0619041317073a891b7b761a3707354537097647354a06153704076a67564757354a6725471a7515370b1a27152615270526052a251a3215021532031203210 box30597_2_gram18_run0_eq (box30597_2_gram18_run32_eq)

def box30597_2_gram18 : Tree 12 := .close 34 0xb093b371b0619041317073a891b7b761a3707354537097647354a06153704076a67564757354a6725471a7515370b1a27152615270526052a251a3215021532031203210
private theorem box30597_2_gram18_checked : box30597_2_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram18_run (by decide +kernel)

def box30597_2_gram16 : Tree 12 := .split 0 0x0 1 2 (137047970656726) box30597_2_gram17 box30597_2_gram18
private theorem box30597_2_gram16_checked : box30597_2_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram16_run box30597_2_gram16_left_eq box30597_2_gram16_right_eq box30597_2_gram17_checked box30597_2_gram18_checked

def box30597_2_gram12 : Tree 12 := .split 8 0x647564525471b0627152705260525021 1 10 (104190517533186) box30597_2_gram13 box30597_2_gram16
private theorem box30597_2_gram12_checked : box30597_2_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram12_run box30597_2_gram12_left_eq box30597_2_gram12_right_eq box30597_2_gram13_checked box30597_2_gram16_checked

private def box30597_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram11_right.bind (run row30597Orientation.signs 6 0x31203210b062715231203210))).map Grid.toRows)
private def box30597_2_gram19_run0 : Option (Grid 12) := box30597_2_gram19_run0Rows.map Grid.ofRows
private theorem box30597_2_gram19_run0_eq : (box30597_2_gram11_right.bind (run row30597Orientation.signs 6 0x31203210b062715231203210)) = box30597_2_gram19_run0 := by decide +kernel

private theorem box30597_2_gram19_run : box30597_2_gram11_right.bind (run row30597Orientation.signs 6 0x31203210b062715231203210) = box30597_2_gram19_run0 :=
  box30597_2_gram19_run0_eq

private def box30597_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram19_run0 0 0 1 10 (104190517533186) false).map Grid.toRows)
private def box30597_2_gram19_left : Option (Grid 12) := box30597_2_gram19_leftRows.map Grid.ofRows
private theorem box30597_2_gram19_left_eq : splitChild? row30597Orientation.signs box30597_2_gram19_run0 0 0 1 10 (104190517533186) false = box30597_2_gram19_left := by decide +kernel

private def box30597_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram19_run0 0 0 1 10 (104190517533186) true).map Grid.toRows)
private def box30597_2_gram19_right : Option (Grid 12) := box30597_2_gram19_rightRows.map Grid.ofRows
private theorem box30597_2_gram19_right_eq : splitChild? row30597Orientation.signs box30597_2_gram19_run0 0 0 1 10 (104190517533186) true = box30597_2_gram19_right := by decide +kernel

private def box30597_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram19_left.bind (run row30597Orientation.signs 1 0xa751))).map Grid.toRows)
private def box30597_2_gram20_run0 : Option (Grid 12) := box30597_2_gram20_run0Rows.map Grid.ofRows
private theorem box30597_2_gram20_run0_eq : (box30597_2_gram19_left.bind (run row30597Orientation.signs 1 0xa751)) = box30597_2_gram20_run0 := by decide +kernel

private theorem box30597_2_gram20_run : box30597_2_gram19_left.bind (run row30597Orientation.signs 1 0xa751) = box30597_2_gram20_run0 :=
  box30597_2_gram20_run0_eq

private def box30597_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram20_run0 0 0 1 2 (166575171139133) false).map Grid.toRows)
private def box30597_2_gram20_left : Option (Grid 12) := box30597_2_gram20_leftRows.map Grid.ofRows
private theorem box30597_2_gram20_left_eq : splitChild? row30597Orientation.signs box30597_2_gram20_run0 0 0 1 2 (166575171139133) false = box30597_2_gram20_left := by decide +kernel

private def box30597_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram20_run0 0 0 1 2 (166575171139133) true).map Grid.toRows)
private def box30597_2_gram20_right : Option (Grid 12) := box30597_2_gram20_rightRows.map Grid.ofRows
private theorem box30597_2_gram20_right_eq : splitChild? row30597Orientation.signs box30597_2_gram20_run0 0 0 1 2 (166575171139133) true = box30597_2_gram20_right := by decide +kernel

private def box30597_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram20_left.bind (run row30597Orientation.signs 21 0xa2313120321032ba31a7a265b371a370317073a8a675a751a651a37073a8b1a271527052a051a3215021))).map Grid.toRows)
private def box30597_2_gram21_run0 : Option (Grid 12) := box30597_2_gram21_run0Rows.map Grid.ofRows
private theorem box30597_2_gram21_run0_eq : (box30597_2_gram20_left.bind (run row30597Orientation.signs 21 0xa2313120321032ba31a7a265b371a370317073a8a675a751a651a37073a8b1a271527052a051a3215021)) = box30597_2_gram21_run0 := by decide +kernel

private theorem box30597_2_gram21_run : box30597_2_gram20_left.bind (run row30597Orientation.signs 21 0xa2313120321032ba31a7a265b371a370317073a8a675a751a651a37073a8b1a271527052a051a3215021) = box30597_2_gram21_run0 :=
  box30597_2_gram21_run0_eq

def box30597_2_gram21 : Tree 12 := .close 21 0xa2313120321032ba31a7a265b371a370317073a8a675a751a651a37073a8b1a271527052a051a3215021
private theorem box30597_2_gram21_checked : box30597_2_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram21_run (by decide +kernel)

private def box30597_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram20_right.bind (run row30597Orientation.signs 26 0xb3a2b372a372a7817381321031a881a78175a265a3703170816073a885a7a67570526052a061a751a651817561757152a3215021))).map Grid.toRows)
private def box30597_2_gram22_run0 : Option (Grid 12) := box30597_2_gram22_run0Rows.map Grid.ofRows
private theorem box30597_2_gram22_run0_eq : (box30597_2_gram20_right.bind (run row30597Orientation.signs 26 0xb3a2b372a372a7817381321031a881a78175a265a3703170816073a885a7a67570526052a061a751a651817561757152a3215021)) = box30597_2_gram22_run0 := by decide +kernel

private theorem box30597_2_gram22_run : box30597_2_gram20_right.bind (run row30597Orientation.signs 26 0xb3a2b372a372a7817381321031a881a78175a265a3703170816073a885a7a67570526052a061a751a651817561757152a3215021) = box30597_2_gram22_run0 :=
  box30597_2_gram22_run0_eq

def box30597_2_gram22 : Tree 12 := .close 26 0xb3a2b372a372a7817381321031a881a78175a265a3703170816073a885a7a67570526052a061a751a651817561757152a3215021
private theorem box30597_2_gram22_checked : box30597_2_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram22_run (by decide +kernel)

def box30597_2_gram20 : Tree 12 := .split 1 0xa751 1 2 (166575171139133) box30597_2_gram21 box30597_2_gram22
private theorem box30597_2_gram20_checked : box30597_2_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram20_run box30597_2_gram20_left_eq box30597_2_gram20_right_eq box30597_2_gram21_checked box30597_2_gram22_checked

private def box30597_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751))).map Grid.toRows)
private def box30597_2_gram23_run0 : Option (Grid 12) := box30597_2_gram23_run0Rows.map Grid.ofRows
private theorem box30597_2_gram23_run0_eq : (box30597_2_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751)) = box30597_2_gram23_run0 := by decide +kernel

private theorem box30597_2_gram23_run : box30597_2_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751) = box30597_2_gram23_run0 :=
  box30597_2_gram23_run0_eq

private def box30597_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram23_run0 0 0 1 2 (166575171139133) false).map Grid.toRows)
private def box30597_2_gram23_left : Option (Grid 12) := box30597_2_gram23_leftRows.map Grid.ofRows
private theorem box30597_2_gram23_left_eq : splitChild? row30597Orientation.signs box30597_2_gram23_run0 0 0 1 2 (166575171139133) false = box30597_2_gram23_left := by decide +kernel

private def box30597_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_2_gram23_run0 0 0 1 2 (166575171139133) true).map Grid.toRows)
private def box30597_2_gram23_right : Option (Grid 12) := box30597_2_gram23_rightRows.map Grid.ofRows
private theorem box30597_2_gram23_right_eq : splitChild? row30597Orientation.signs box30597_2_gram23_run0 0 0 1 2 (166575171139133) true = box30597_2_gram23_right := by decide +kernel

private def box30597_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram23_left.bind (run row30597Orientation.signs 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021))).map Grid.toRows)
private def box30597_2_gram24_run0 : Option (Grid 12) := box30597_2_gram24_run0Rows.map Grid.ofRows
private theorem box30597_2_gram24_run0_eq : (box30597_2_gram23_left.bind (run row30597Orientation.signs 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021)) = box30597_2_gram24_run0 := by decide +kernel

private theorem box30597_2_gram24_run : box30597_2_gram23_left.bind (run row30597Orientation.signs 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021) = box30597_2_gram24_run0 :=
  box30597_2_gram24_run0_eq

def box30597_2_gram24 : Tree 12 := .close 25 0xb0838073b07273b1b871b3718061b731317073a881a78175a37073a885a7b761a751b1a2715261527052a251a051a3215021
private theorem box30597_2_gram24_checked : box30597_2_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30597_2_gram24_run (by decide +kernel)

private def box30597_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_2_gram23_right.bind (run row30597Orientation.signs 27 0x73b173813170816073a881a7b1a6a386a675a781a681638186718160632081a770526052b7615061a75181756175b1a27152a2515021))).map Grid.toRows)
private def box30597_2_gram25_run0 : Option (Grid 12) := box30597_2_gram25_run0Rows.map Grid.ofRows
private theorem box30597_2_gram25_run0_eq : (box30597_2_gram23_right.bind (run row30597Orientation.signs 27 0x73b173813170816073a881a7b1a6a386a675a781a681638186718160632081a770526052b7615061a75181756175b1a27152a2515021)) = box30597_2_gram25_run0 := by decide +kernel

private theorem box30597_2_gram25_run : box30597_2_gram23_right.bind (run row30597Orientation.signs 27 0x73b173813170816073a881a7b1a6a386a675a781a681638186718160632081a770526052b7615061a75181756175b1a27152a2515021) = box30597_2_gram25_run0 :=
  box30597_2_gram25_run0_eq

def box30597_2_gram25 : Tree 12 := .close 27 0x73b173813170816073a881a7b1a6a386a675a781a681638186718160632081a770526052b7615061a75181756175b1a27152a2515021
private theorem box30597_2_gram25_checked : box30597_2_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box30597_2_gram25_run (by decide +kernel)

def box30597_2_gram23 : Tree 12 := .split 2 0x85a7a751 1 2 (166575171139133) box30597_2_gram24 box30597_2_gram25
private theorem box30597_2_gram23_checked : box30597_2_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram23_run box30597_2_gram23_left_eq box30597_2_gram23_right_eq box30597_2_gram24_checked box30597_2_gram25_checked

def box30597_2_gram19 : Tree 12 := .split 6 0x31203210b062715231203210 1 10 (104190517533186) box30597_2_gram20 box30597_2_gram23
private theorem box30597_2_gram19_checked : box30597_2_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram19_run box30597_2_gram19_left_eq box30597_2_gram19_right_eq box30597_2_gram20_checked box30597_2_gram23_checked

def box30597_2_gram11 : Tree 12 := .split 0 0x0 1 2 (151811570897930) box30597_2_gram12 box30597_2_gram19
private theorem box30597_2_gram11_checked : box30597_2_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram11_run box30597_2_gram11_left_eq box30597_2_gram11_right_eq box30597_2_gram12_checked box30597_2_gram19_checked

def box30597_2_gram3 : Tree 12 := .split 1 0x3210 1 10 (84049382867961) box30597_2_gram4 box30597_2_gram11
private theorem box30597_2_gram3_checked : box30597_2_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_2_gram3_run box30597_2_gram3_left_eq box30597_2_gram3_right_eq box30597_2_gram4_checked box30597_2_gram11_checked

def box30597_2_gram1 : Tree 12 := .split 3 0xb1a521a5a051 1 2 (122284370415523) box30597_2_gram2 box30597_2_gram3
theorem box30597_2_gram1_checked : box30597_2_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_2_gram1_run box30597_2_gram1_left_eq box30597_2_gram1_right_eq box30597_2_gram2_checked box30597_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
