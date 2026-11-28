module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30325_6_start : Option (Grid 12) := box30325_6_startRows.map Grid.ofRows
private theorem box30325_6_start_eq : (some (angleStart row30325Pattern row30325Cuts (206004498580110, 206373934487043))) = box30325_6_start := by decide +kernel

private def box30325_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_start.bind (run row30325Orientation.signs 4 0x95b1b37691b46582))).map Grid.toRows)
private def box30325_6_gram0_run0 : Option (Grid 12) := box30325_6_gram0_run0Rows.map Grid.ofRows
private theorem box30325_6_gram0_run0_eq : (box30325_6_start.bind (run row30325Orientation.signs 4 0x95b1b37691b46582)) = box30325_6_gram0_run0 := by decide +kernel

private theorem box30325_6_gram0_run : box30325_6_start.bind (run row30325Orientation.signs 4 0x95b1b37691b46582) = box30325_6_gram0_run0 :=
  box30325_6_gram0_run0_eq

private def box30325_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram0_run0 0 0 6 10 (-112182478822456) false).map Grid.toRows)
private def box30325_6_gram0_left : Option (Grid 12) := box30325_6_gram0_leftRows.map Grid.ofRows
private theorem box30325_6_gram0_left_eq : splitChild? row30325Orientation.signs box30325_6_gram0_run0 0 0 6 10 (-112182478822456) false = box30325_6_gram0_left := by decide +kernel

private def box30325_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram0_run0 0 0 6 10 (-112182478822456) true).map Grid.toRows)
private def box30325_6_gram0_right : Option (Grid 12) := box30325_6_gram0_rightRows.map Grid.ofRows
private theorem box30325_6_gram0_right_eq : splitChild? row30325Orientation.signs box30325_6_gram0_run0 0 0 6 10 (-112182478822456) true = box30325_6_gram0_right := by decide +kernel

private def box30325_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram0_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_6_gram1_run0 : Option (Grid 12) := box30325_6_gram1_run0Rows.map Grid.ofRows
private theorem box30325_6_gram1_run0_eq : (box30325_6_gram0_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_6_gram1_run0 := by decide +kernel

private theorem box30325_6_gram1_run : box30325_6_gram0_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_6_gram1_run0 :=
  box30325_6_gram1_run0_eq

def box30325_6_gram1 : Tree 12 := .close 1 0xa296
private theorem box30325_6_gram1_checked : box30325_6_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_6_gram1_run (by decide +kernel)

private theorem box30325_6_gram2_run : box30325_6_gram0_right.bind (run row30325Orientation.signs 0 0x0) = box30325_6_gram0_right :=
  run_from_zero row30325Orientation.signs 0 box30325_6_gram0_right

private def box30325_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram0_right 0 0 10 11 (115447380884958) false).map Grid.toRows)
private def box30325_6_gram2_left : Option (Grid 12) := box30325_6_gram2_leftRows.map Grid.ofRows
private theorem box30325_6_gram2_left_eq : splitChild? row30325Orientation.signs box30325_6_gram0_right 0 0 10 11 (115447380884958) false = box30325_6_gram2_left := by decide +kernel

private def box30325_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram0_right 0 0 10 11 (115447380884958) true).map Grid.toRows)
private def box30325_6_gram2_right : Option (Grid 12) := box30325_6_gram2_rightRows.map Grid.ofRows
private theorem box30325_6_gram2_right_eq : splitChild? row30325Orientation.signs box30325_6_gram0_right 0 0 10 11 (115447380884958) true = box30325_6_gram2_right := by decide +kernel

private def box30325_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram2_left.bind (run row30325Orientation.signs 6 0x71a5a49175baa1b9a1b5b2a5))).map Grid.toRows)
private def box30325_6_gram3_run0 : Option (Grid 12) := box30325_6_gram3_run0Rows.map Grid.ofRows
private theorem box30325_6_gram3_run0_eq : (box30325_6_gram2_left.bind (run row30325Orientation.signs 6 0x71a5a49175baa1b9a1b5b2a5)) = box30325_6_gram3_run0 := by decide +kernel

private theorem box30325_6_gram3_run : box30325_6_gram2_left.bind (run row30325Orientation.signs 6 0x71a5a49175baa1b9a1b5b2a5) = box30325_6_gram3_run0 :=
  box30325_6_gram3_run0_eq

private def box30325_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram3_run0 0 0 6 10 (-66123293454217) false).map Grid.toRows)
private def box30325_6_gram3_left : Option (Grid 12) := box30325_6_gram3_leftRows.map Grid.ofRows
private theorem box30325_6_gram3_left_eq : splitChild? row30325Orientation.signs box30325_6_gram3_run0 0 0 6 10 (-66123293454217) false = box30325_6_gram3_left := by decide +kernel

private def box30325_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram3_run0 0 0 6 10 (-66123293454217) true).map Grid.toRows)
private def box30325_6_gram3_right : Option (Grid 12) := box30325_6_gram3_rightRows.map Grid.ofRows
private theorem box30325_6_gram3_right_eq : splitChild? row30325Orientation.signs box30325_6_gram3_run0 0 0 6 10 (-66123293454217) true = box30325_6_gram3_right := by decide +kernel

private def box30325_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram3_left.bind (run row30325Orientation.signs 26 0xa287728572a3a27387a2a382a3728732729121303210a896317672b5619498646152b291312071b921b964a997a692a665a2a862))).map Grid.toRows)
private def box30325_6_gram4_run0 : Option (Grid 12) := box30325_6_gram4_run0Rows.map Grid.ofRows
private theorem box30325_6_gram4_run0_eq : (box30325_6_gram3_left.bind (run row30325Orientation.signs 26 0xa287728572a3a27387a2a382a3728732729121303210a896317672b5619498646152b291312071b921b964a997a692a665a2a862)) = box30325_6_gram4_run0 := by decide +kernel

private theorem box30325_6_gram4_run : box30325_6_gram3_left.bind (run row30325Orientation.signs 26 0xa287728572a3a27387a2a382a3728732729121303210a896317672b5619498646152b291312071b921b964a997a692a665a2a862) = box30325_6_gram4_run0 :=
  box30325_6_gram4_run0_eq

def box30325_6_gram4 : Tree 12 := .close 26 0xa287728572a3a27387a2a382a3728732729121303210a896317672b5619498646152b291312071b921b964a997a692a665a2a862
private theorem box30325_6_gram4_checked : box30325_6_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_6_gram4_run (by decide +kernel)

private def box30325_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram3_right.bind (run row30325Orientation.signs 4 0x61a992a632a6a376))).map Grid.toRows)
private def box30325_6_gram5_run0 : Option (Grid 12) := box30325_6_gram5_run0Rows.map Grid.ofRows
private theorem box30325_6_gram5_run0_eq : (box30325_6_gram3_right.bind (run row30325Orientation.signs 4 0x61a992a632a6a376)) = box30325_6_gram5_run0 := by decide +kernel

private theorem box30325_6_gram5_run : box30325_6_gram3_right.bind (run row30325Orientation.signs 4 0x61a992a632a6a376) = box30325_6_gram5_run0 :=
  box30325_6_gram5_run0_eq

private def box30325_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram5_run0 0 0 10 11 (74810957451710) false).map Grid.toRows)
private def box30325_6_gram5_left : Option (Grid 12) := box30325_6_gram5_leftRows.map Grid.ofRows
private theorem box30325_6_gram5_left_eq : splitChild? row30325Orientation.signs box30325_6_gram5_run0 0 0 10 11 (74810957451710) false = box30325_6_gram5_left := by decide +kernel

private def box30325_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram5_run0 0 0 10 11 (74810957451710) true).map Grid.toRows)
private def box30325_6_gram5_right : Option (Grid 12) := box30325_6_gram5_rightRows.map Grid.ofRows
private theorem box30325_6_gram5_right_eq : splitChild? row30325Orientation.signs box30325_6_gram5_run0 0 0 10 11 (74810957451710) true = box30325_6_gram5_right := by decide +kernel

private def box30325_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram5_left.bind (run row30325Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box30325_6_gram6_run0 : Option (Grid 12) := box30325_6_gram6_run0Rows.map Grid.ofRows
private theorem box30325_6_gram6_run0_eq : (box30325_6_gram5_left.bind (run row30325Orientation.signs 1 0xb4a9)) = box30325_6_gram6_run0 := by decide +kernel

private theorem box30325_6_gram6_run : box30325_6_gram5_left.bind (run row30325Orientation.signs 1 0xb4a9) = box30325_6_gram6_run0 :=
  box30325_6_gram6_run0_eq

def box30325_6_gram6 : Tree 12 := .close 1 0xb4a9
private theorem box30325_6_gram6_checked : box30325_6_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30325_6_gram6_run (by decide +kernel)

private def box30325_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram5_right.bind (run row30325Orientation.signs 15 0x316261322130321061a9a1b731b771a571636152312075ba21b9b3a6b2a6))).map Grid.toRows)
private def box30325_6_gram7_run0 : Option (Grid 12) := box30325_6_gram7_run0Rows.map Grid.ofRows
private theorem box30325_6_gram7_run0_eq : (box30325_6_gram5_right.bind (run row30325Orientation.signs 15 0x316261322130321061a9a1b731b771a571636152312075ba21b9b3a6b2a6)) = box30325_6_gram7_run0 := by decide +kernel

private theorem box30325_6_gram7_run : box30325_6_gram5_right.bind (run row30325Orientation.signs 15 0x316261322130321061a9a1b731b771a571636152312075ba21b9b3a6b2a6) = box30325_6_gram7_run0 :=
  box30325_6_gram7_run0_eq

def box30325_6_gram7 : Tree 12 := .close 15 0x316261322130321061a9a1b731b771a571636152312075ba21b9b3a6b2a6
private theorem box30325_6_gram7_checked : box30325_6_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30325_6_gram7_run (by decide +kernel)

def box30325_6_gram5 : Tree 12 := .split 4 0x61a992a632a6a376 10 11 (74810957451710) box30325_6_gram6 box30325_6_gram7
private theorem box30325_6_gram5_checked : box30325_6_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_6_gram5_run box30325_6_gram5_left_eq box30325_6_gram5_right_eq box30325_6_gram6_checked box30325_6_gram7_checked

def box30325_6_gram3 : Tree 12 := .split 6 0x71a5a49175baa1b9a1b5b2a5 6 10 (-66123293454217) box30325_6_gram4 box30325_6_gram5
private theorem box30325_6_gram3_checked : box30325_6_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30325_6_gram3_run box30325_6_gram3_left_eq box30325_6_gram3_right_eq box30325_6_gram4_checked box30325_6_gram5_checked

private def box30325_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_6_gram8_run0 : Option (Grid 12) := box30325_6_gram8_run0Rows.map Grid.ofRows
private theorem box30325_6_gram8_run0_eq : (box30325_6_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_6_gram8_run0 := by decide +kernel

private theorem box30325_6_gram8_run : box30325_6_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_6_gram8_run0 :=
  box30325_6_gram8_run0_eq

private def box30325_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram8_run0 0 0 6 10 (-66123293454217) false).map Grid.toRows)
private def box30325_6_gram8_left : Option (Grid 12) := box30325_6_gram8_leftRows.map Grid.ofRows
private theorem box30325_6_gram8_left_eq : splitChild? row30325Orientation.signs box30325_6_gram8_run0 0 0 6 10 (-66123293454217) false = box30325_6_gram8_left := by decide +kernel

private def box30325_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram8_run0 0 0 6 10 (-66123293454217) true).map Grid.toRows)
private def box30325_6_gram8_right : Option (Grid 12) := box30325_6_gram8_rightRows.map Grid.ofRows
private theorem box30325_6_gram8_right_eq : splitChild? row30325Orientation.signs box30325_6_gram8_run0 0 0 6 10 (-66123293454217) true = box30325_6_gram8_right := by decide +kernel

private def box30325_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram8_left.bind (run row30325Orientation.signs 32 0x9321213093203120321031b932a8a3b7a89698a293a29062a8326032b391905150213120321031b921b992a6a8969376a2b5312021b9a3b797a6b2a692a6ba86a862))).map Grid.toRows)
private def box30325_6_gram9_run0 : Option (Grid 12) := box30325_6_gram9_run0Rows.map Grid.ofRows
private theorem box30325_6_gram9_run0_eq : (box30325_6_gram8_left.bind (run row30325Orientation.signs 32 0x9321213093203120321031b932a8a3b7a89698a293a29062a8326032b391905150213120321031b921b992a6a8969376a2b5312021b9a3b797a6b2a692a6ba86a862)) = box30325_6_gram9_run0 := by decide +kernel

private def box30325_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram9_run0.bind (run row30325Orientation.signs 1 0x9321))).map Grid.toRows)
private def box30325_6_gram9_run32 : Option (Grid 12) := box30325_6_gram9_run32Rows.map Grid.ofRows
private theorem box30325_6_gram9_run32_eq : (box30325_6_gram9_run0.bind (run row30325Orientation.signs 1 0x9321)) = box30325_6_gram9_run32 := by decide +kernel

private theorem box30325_6_gram9_run : box30325_6_gram8_left.bind (run row30325Orientation.signs 33 0x9321213093203120321031b932a8a3b7a89698a293a29062a8326032b391905150213120321031b921b992a6a8969376a2b5312021b9a3b797a6b2a692a6ba86a862) = box30325_6_gram9_run32 :=
  run_from_eq row30325Orientation.signs 32 1 0x9321213093203120321031b932a8a3b7a89698a293a29062a8326032b391905150213120321031b921b992a6a8969376a2b5312021b9a3b797a6b2a692a6ba86a862 box30325_6_gram9_run0_eq (box30325_6_gram9_run32_eq)

def box30325_6_gram9 : Tree 12 := .close 33 0x9321213093203120321031b932a8a3b7a89698a293a29062a8326032b391905150213120321031b921b992a6a8969376a2b5312021b9a3b797a6b2a692a6ba86a862
private theorem box30325_6_gram9_checked : box30325_6_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30325_6_gram9_run (by decide +kernel)

private def box30325_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram8_right.bind (run row30325Orientation.signs 10 0xb3919376312021b997a693a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_6_gram10_run0 : Option (Grid 12) := box30325_6_gram10_run0Rows.map Grid.ofRows
private theorem box30325_6_gram10_run0_eq : (box30325_6_gram8_right.bind (run row30325Orientation.signs 10 0xb3919376312021b997a693a6b2a692a632a6a376)) = box30325_6_gram10_run0 := by decide +kernel

private theorem box30325_6_gram10_run : box30325_6_gram8_right.bind (run row30325Orientation.signs 10 0xb3919376312021b997a693a6b2a692a632a6a376) = box30325_6_gram10_run0 :=
  box30325_6_gram10_run0_eq

private def box30325_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram10_run0 0 0 10 11 (160910657686000) false).map Grid.toRows)
private def box30325_6_gram10_left : Option (Grid 12) := box30325_6_gram10_leftRows.map Grid.ofRows
private theorem box30325_6_gram10_left_eq : splitChild? row30325Orientation.signs box30325_6_gram10_run0 0 0 10 11 (160910657686000) false = box30325_6_gram10_left := by decide +kernel

private def box30325_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram10_run0 0 0 10 11 (160910657686000) true).map Grid.toRows)
private def box30325_6_gram10_right : Option (Grid 12) := box30325_6_gram10_rightRows.map Grid.ofRows
private theorem box30325_6_gram10_right_eq : splitChild? row30325Orientation.signs box30325_6_gram10_run0 0 0 10 11 (160910657686000) true = box30325_6_gram10_right := by decide +kernel

private theorem box30325_6_gram11_run : box30325_6_gram10_left.bind (run row30325Orientation.signs 0 0x0) = box30325_6_gram10_left :=
  run_from_zero row30325Orientation.signs 0 box30325_6_gram10_left

private def box30325_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram10_left 0 0 6 10 (-43093700770098) false).map Grid.toRows)
private def box30325_6_gram11_left : Option (Grid 12) := box30325_6_gram11_leftRows.map Grid.ofRows
private theorem box30325_6_gram11_left_eq : splitChild? row30325Orientation.signs box30325_6_gram10_left 0 0 6 10 (-43093700770098) false = box30325_6_gram11_left := by decide +kernel

private def box30325_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_6_gram10_left 0 0 6 10 (-43093700770098) true).map Grid.toRows)
private def box30325_6_gram11_right : Option (Grid 12) := box30325_6_gram11_rightRows.map Grid.ofRows
private theorem box30325_6_gram11_right_eq : splitChild? row30325Orientation.signs box30325_6_gram10_left 0 0 6 10 (-43093700770098) true = box30325_6_gram11_right := by decide +kernel

private def box30325_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram11_left.bind (run row30325Orientation.signs 14 0xb931932121303120321031b921b993a797a693a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_6_gram12_run0 : Option (Grid 12) := box30325_6_gram12_run0Rows.map Grid.ofRows
private theorem box30325_6_gram12_run0_eq : (box30325_6_gram11_left.bind (run row30325Orientation.signs 14 0xb931932121303120321031b921b993a797a693a6b2a692a632a6a376)) = box30325_6_gram12_run0 := by decide +kernel

private theorem box30325_6_gram12_run : box30325_6_gram11_left.bind (run row30325Orientation.signs 14 0xb931932121303120321031b921b993a797a693a6b2a692a632a6a376) = box30325_6_gram12_run0 :=
  box30325_6_gram12_run0_eq

def box30325_6_gram12 : Tree 12 := .close 14 0xb931932121303120321031b921b993a797a693a6b2a692a632a6a376
private theorem box30325_6_gram12_checked : box30325_6_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box30325_6_gram12_run (by decide +kernel)

private def box30325_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram11_right.bind (run row30325Orientation.signs 6 0xa39693b1312093a632a6a376))).map Grid.toRows)
private def box30325_6_gram13_run0 : Option (Grid 12) := box30325_6_gram13_run0Rows.map Grid.ofRows
private theorem box30325_6_gram13_run0_eq : (box30325_6_gram11_right.bind (run row30325Orientation.signs 6 0xa39693b1312093a632a6a376)) = box30325_6_gram13_run0 := by decide +kernel

private theorem box30325_6_gram13_run : box30325_6_gram11_right.bind (run row30325Orientation.signs 6 0xa39693b1312093a632a6a376) = box30325_6_gram13_run0 :=
  box30325_6_gram13_run0_eq

def box30325_6_gram13 : Tree 12 := .close 6 0xa39693b1312093a632a6a376
private theorem box30325_6_gram13_checked : box30325_6_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box30325_6_gram13_run (by decide +kernel)

def box30325_6_gram11 : Tree 12 := .split 0 0x0 6 10 (-43093700770098) box30325_6_gram12 box30325_6_gram13
private theorem box30325_6_gram11_checked : box30325_6_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box30325_6_gram11_run box30325_6_gram11_left_eq box30325_6_gram11_right_eq box30325_6_gram12_checked box30325_6_gram13_checked

private def box30325_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_6_gram10_right.bind (run row30325Orientation.signs 6 0xa39693b1312021b9b3a7b2a6))).map Grid.toRows)
private def box30325_6_gram14_run0 : Option (Grid 12) := box30325_6_gram14_run0Rows.map Grid.ofRows
private theorem box30325_6_gram14_run0_eq : (box30325_6_gram10_right.bind (run row30325Orientation.signs 6 0xa39693b1312021b9b3a7b2a6)) = box30325_6_gram14_run0 := by decide +kernel

private theorem box30325_6_gram14_run : box30325_6_gram10_right.bind (run row30325Orientation.signs 6 0xa39693b1312021b9b3a7b2a6) = box30325_6_gram14_run0 :=
  box30325_6_gram14_run0_eq

def box30325_6_gram14 : Tree 12 := .close 6 0xa39693b1312021b9b3a7b2a6
private theorem box30325_6_gram14_checked : box30325_6_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30325_6_gram14_run (by decide +kernel)

def box30325_6_gram10 : Tree 12 := .split 10 0xb3919376312021b997a693a6b2a692a632a6a376 10 11 (160910657686000) box30325_6_gram11 box30325_6_gram14
private theorem box30325_6_gram10_checked : box30325_6_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30325_6_gram10_run box30325_6_gram10_left_eq box30325_6_gram10_right_eq box30325_6_gram11_checked box30325_6_gram14_checked

def box30325_6_gram8 : Tree 12 := .split 1 0xb3a7 6 10 (-66123293454217) box30325_6_gram9 box30325_6_gram10
private theorem box30325_6_gram8_checked : box30325_6_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_6_gram8_run box30325_6_gram8_left_eq box30325_6_gram8_right_eq box30325_6_gram9_checked box30325_6_gram10_checked

def box30325_6_gram2 : Tree 12 := .split 0 0x0 10 11 (115447380884958) box30325_6_gram3 box30325_6_gram8
private theorem box30325_6_gram2_checked : box30325_6_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_6_gram2_run box30325_6_gram2_left_eq box30325_6_gram2_right_eq box30325_6_gram3_checked box30325_6_gram8_checked

def box30325_6_gram0 : Tree 12 := .split 4 0x95b1b37691b46582 6 10 (-112182478822456) box30325_6_gram1 box30325_6_gram2
private theorem box30325_6_gram0_checked : box30325_6_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_6_start = true :=
  Tree.checkToFrom_split_eq box30325_6_gram0_run box30325_6_gram0_left_eq box30325_6_gram0_right_eq box30325_6_gram1_checked box30325_6_gram2_checked

def box30325_6 : CoherenceTree 12 := .box box30325_6_gram0

theorem box30325_6_checked : box30325_6.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30325_6_gram0)
    box30325_6_start_eq box30325_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
