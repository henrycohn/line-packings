module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10542_15_start : Option (Grid 12) := box10542_15_startRows.map Grid.ofRows
private theorem box10542_15_start_eq : (some (angleStart row10542Pattern row10542Cuts (209329421742506, 209698857649439))) = box10542_15_start := by decide +kernel

private def box10542_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130))).map Grid.toRows)
private def box10542_15_gram0_run0 : Option (Grid 12) := box10542_15_gram0_run0Rows.map Grid.ofRows
private theorem box10542_15_gram0_run0_eq : (box10542_15_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130)) = box10542_15_gram0_run0 := by decide +kernel

private theorem box10542_15_gram0_run : box10542_15_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130) = box10542_15_gram0_run0 :=
  box10542_15_gram0_run0_eq

private def box10542_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram0_run0 0 0 1 10 (130610461977037) false).map Grid.toRows)
private def box10542_15_gram0_left : Option (Grid 12) := box10542_15_gram0_leftRows.map Grid.ofRows
private theorem box10542_15_gram0_left_eq : splitChild? row10542Orientation.signs box10542_15_gram0_run0 0 0 1 10 (130610461977037) false = box10542_15_gram0_left := by decide +kernel

private def box10542_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram0_run0 0 0 1 10 (130610461977037) true).map Grid.toRows)
private def box10542_15_gram0_right : Option (Grid 12) := box10542_15_gram0_rightRows.map Grid.ofRows
private theorem box10542_15_gram0_right_eq : splitChild? row10542Orientation.signs box10542_15_gram0_run0 0 0 1 10 (130610461977037) true = box10542_15_gram0_right := by decide +kernel

private def box10542_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031))).map Grid.toRows)
private def box10542_15_gram1_run0 : Option (Grid 12) := box10542_15_gram1_run0Rows.map Grid.ofRows
private theorem box10542_15_gram1_run0_eq : (box10542_15_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031)) = box10542_15_gram1_run0 := by decide +kernel

private theorem box10542_15_gram1_run : box10542_15_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031) = box10542_15_gram1_run0 :=
  box10542_15_gram1_run0_eq

private def box10542_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram1_run0 0 0 1 8 (154316695020228) false).map Grid.toRows)
private def box10542_15_gram1_left : Option (Grid 12) := box10542_15_gram1_leftRows.map Grid.ofRows
private theorem box10542_15_gram1_left_eq : splitChild? row10542Orientation.signs box10542_15_gram1_run0 0 0 1 8 (154316695020228) false = box10542_15_gram1_left := by decide +kernel

private def box10542_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram1_run0 0 0 1 8 (154316695020228) true).map Grid.toRows)
private def box10542_15_gram1_right : Option (Grid 12) := box10542_15_gram1_rightRows.map Grid.ofRows
private theorem box10542_15_gram1_right_eq : splitChild? row10542Orientation.signs box10542_15_gram1_run0 0 0 1 8 (154316695020228) true = box10542_15_gram1_right := by decide +kernel

private def box10542_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041))).map Grid.toRows)
private def box10542_15_gram2_run0 : Option (Grid 12) := box10542_15_gram2_run0Rows.map Grid.ofRows
private theorem box10542_15_gram2_run0_eq : (box10542_15_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041)) = box10542_15_gram2_run0 := by decide +kernel

private theorem box10542_15_gram2_run : box10542_15_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041) = box10542_15_gram2_run0 :=
  box10542_15_gram2_run0_eq

def box10542_15_gram2 : Tree 12 := .close 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041
private theorem box10542_15_gram2_checked : box10542_15_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram2_run (by decide +kernel)

private def box10542_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram1_right.bind (run row10542Orientation.signs 2 0xa1b4b184))).map Grid.toRows)
private def box10542_15_gram3_run0 : Option (Grid 12) := box10542_15_gram3_run0Rows.map Grid.ofRows
private theorem box10542_15_gram3_run0_eq : (box10542_15_gram1_right.bind (run row10542Orientation.signs 2 0xa1b4b184)) = box10542_15_gram3_run0 := by decide +kernel

private theorem box10542_15_gram3_run : box10542_15_gram1_right.bind (run row10542Orientation.signs 2 0xa1b4b184) = box10542_15_gram3_run0 :=
  box10542_15_gram3_run0_eq

private def box10542_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram3_run0 0 0 1 10 (91208733880099) false).map Grid.toRows)
private def box10542_15_gram3_left : Option (Grid 12) := box10542_15_gram3_leftRows.map Grid.ofRows
private theorem box10542_15_gram3_left_eq : splitChild? row10542Orientation.signs box10542_15_gram3_run0 0 0 1 10 (91208733880099) false = box10542_15_gram3_left := by decide +kernel

private def box10542_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram3_run0 0 0 1 10 (91208733880099) true).map Grid.toRows)
private def box10542_15_gram3_right : Option (Grid 12) := box10542_15_gram3_rightRows.map Grid.ofRows
private theorem box10542_15_gram3_right_eq : splitChild? row10542Orientation.signs box10542_15_gram3_run0 0 0 1 10 (91208733880099) true = box10542_15_gram3_right := by decide +kernel

private def box10542_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram3_left.bind (run row10542Orientation.signs 6 0xa89487a3a941918481b4b1a4))).map Grid.toRows)
private def box10542_15_gram4_run0 : Option (Grid 12) := box10542_15_gram4_run0Rows.map Grid.ofRows
private theorem box10542_15_gram4_run0_eq : (box10542_15_gram3_left.bind (run row10542Orientation.signs 6 0xa89487a3a941918481b4b1a4)) = box10542_15_gram4_run0 := by decide +kernel

private theorem box10542_15_gram4_run : box10542_15_gram3_left.bind (run row10542Orientation.signs 6 0xa89487a3a941918481b4b1a4) = box10542_15_gram4_run0 :=
  box10542_15_gram4_run0_eq

private def box10542_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram4_run0 0 0 1 8 (183223695955825) false).map Grid.toRows)
private def box10542_15_gram4_left : Option (Grid 12) := box10542_15_gram4_leftRows.map Grid.ofRows
private theorem box10542_15_gram4_left_eq : splitChild? row10542Orientation.signs box10542_15_gram4_run0 0 0 1 8 (183223695955825) false = box10542_15_gram4_left := by decide +kernel

private def box10542_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram4_run0 0 0 1 8 (183223695955825) true).map Grid.toRows)
private def box10542_15_gram4_right : Option (Grid 12) := box10542_15_gram4_rightRows.map Grid.ofRows
private theorem box10542_15_gram4_right_eq : splitChild? row10542Orientation.signs box10542_15_gram4_run0 0 0 1 8 (183223695955825) true = box10542_15_gram4_right := by decide +kernel

private def box10542_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram4_left.bind (run row10542Orientation.signs 11 0xa062a2b1b2a1ba41a680a687a0b4b184b08487a1a081))).map Grid.toRows)
private def box10542_15_gram5_run0 : Option (Grid 12) := box10542_15_gram5_run0Rows.map Grid.ofRows
private theorem box10542_15_gram5_run0_eq : (box10542_15_gram4_left.bind (run row10542Orientation.signs 11 0xa062a2b1b2a1ba41a680a687a0b4b184b08487a1a081)) = box10542_15_gram5_run0 := by decide +kernel

private theorem box10542_15_gram5_run : box10542_15_gram4_left.bind (run row10542Orientation.signs 11 0xa062a2b1b2a1ba41a680a687a0b4b184b08487a1a081) = box10542_15_gram5_run0 :=
  box10542_15_gram5_run0_eq

def box10542_15_gram5 : Tree 12 := .close 11 0xa062a2b1b2a1ba41a680a687a0b4b184b08487a1a081
private theorem box10542_15_gram5_checked : box10542_15_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram5_run (by decide +kernel)

private def box10542_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram4_right.bind (run row10542Orientation.signs 24 0x817387a171a8a1b4ba8487a37183a87387a1a39193b8a387b38487a3a873b391a3914391a941a387b184918487a14381))).map Grid.toRows)
private def box10542_15_gram6_run0 : Option (Grid 12) := box10542_15_gram6_run0Rows.map Grid.ofRows
private theorem box10542_15_gram6_run0_eq : (box10542_15_gram4_right.bind (run row10542Orientation.signs 24 0x817387a171a8a1b4ba8487a37183a87387a1a39193b8a387b38487a3a873b391a3914391a941a387b184918487a14381)) = box10542_15_gram6_run0 := by decide +kernel

private theorem box10542_15_gram6_run : box10542_15_gram4_right.bind (run row10542Orientation.signs 24 0x817387a171a8a1b4ba8487a37183a87387a1a39193b8a387b38487a3a873b391a3914391a941a387b184918487a14381) = box10542_15_gram6_run0 :=
  box10542_15_gram6_run0_eq

def box10542_15_gram6 : Tree 12 := .close 24 0x817387a171a8a1b4ba8487a37183a87387a1a39193b8a387b38487a3a873b391a3914391a941a387b184918487a14381
private theorem box10542_15_gram6_checked : box10542_15_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram6_run (by decide +kernel)

def box10542_15_gram4 : Tree 12 := .split 6 0xa89487a3a941918481b4b1a4 1 8 (183223695955825) box10542_15_gram5 box10542_15_gram6
private theorem box10542_15_gram4_checked : box10542_15_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram4_run box10542_15_gram4_left_eq box10542_15_gram4_right_eq box10542_15_gram5_checked box10542_15_gram6_checked

private def box10542_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram3_right.bind (run row10542Orientation.signs 3 0x4310a0414031))).map Grid.toRows)
private def box10542_15_gram7_run0 : Option (Grid 12) := box10542_15_gram7_run0Rows.map Grid.ofRows
private theorem box10542_15_gram7_run0_eq : (box10542_15_gram3_right.bind (run row10542Orientation.signs 3 0x4310a0414031)) = box10542_15_gram7_run0 := by decide +kernel

private theorem box10542_15_gram7_run : box10542_15_gram3_right.bind (run row10542Orientation.signs 3 0x4310a0414031) = box10542_15_gram7_run0 :=
  box10542_15_gram7_run0_eq

private def box10542_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram7_run0 0 0 1 8 (182007776334833) false).map Grid.toRows)
private def box10542_15_gram7_left : Option (Grid 12) := box10542_15_gram7_leftRows.map Grid.ofRows
private theorem box10542_15_gram7_left_eq : splitChild? row10542Orientation.signs box10542_15_gram7_run0 0 0 1 8 (182007776334833) false = box10542_15_gram7_left := by decide +kernel

private def box10542_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram7_run0 0 0 1 8 (182007776334833) true).map Grid.toRows)
private def box10542_15_gram7_right : Option (Grid 12) := box10542_15_gram7_rightRows.map Grid.ofRows
private theorem box10542_15_gram7_right_eq : splitChild? row10542Orientation.signs box10542_15_gram7_run0 0 0 1 8 (182007776334833) true = box10542_15_gram7_right := by decide +kernel

private def box10542_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram7_left.bind (run row10542Orientation.signs 18 0x908490629231403132404310421060a89384403142a043104391403191844381a0818031))).map Grid.toRows)
private def box10542_15_gram8_run0 : Option (Grid 12) := box10542_15_gram8_run0Rows.map Grid.ofRows
private theorem box10542_15_gram8_run0_eq : (box10542_15_gram7_left.bind (run row10542Orientation.signs 18 0x908490629231403132404310421060a89384403142a043104391403191844381a0818031)) = box10542_15_gram8_run0 := by decide +kernel

private theorem box10542_15_gram8_run : box10542_15_gram7_left.bind (run row10542Orientation.signs 18 0x908490629231403132404310421060a89384403142a043104391403191844381a0818031) = box10542_15_gram8_run0 :=
  box10542_15_gram8_run0_eq

def box10542_15_gram8 : Tree 12 := .close 18 0x908490629231403132404310421060a89384403142a043104391403191844381a0818031
private theorem box10542_15_gram8_checked : box10542_15_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram8_run (by decide +kernel)

private def box10542_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram7_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_15_gram9_run0 : Option (Grid 12) := box10542_15_gram9_run0Rows.map Grid.ofRows
private theorem box10542_15_gram9_run0_eq : (box10542_15_gram7_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_15_gram9_run0 := by decide +kernel

private theorem box10542_15_gram9_run : box10542_15_gram7_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_15_gram9_run0 :=
  box10542_15_gram9_run0_eq

private def box10542_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram9_run0 0 0 1 10 (110909597928568) false).map Grid.toRows)
private def box10542_15_gram9_left : Option (Grid 12) := box10542_15_gram9_leftRows.map Grid.ofRows
private theorem box10542_15_gram9_left_eq : splitChild? row10542Orientation.signs box10542_15_gram9_run0 0 0 1 10 (110909597928568) false = box10542_15_gram9_left := by decide +kernel

private def box10542_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram9_run0 0 0 1 10 (110909597928568) true).map Grid.toRows)
private def box10542_15_gram9_right : Option (Grid 12) := box10542_15_gram9_rightRows.map Grid.ofRows
private theorem box10542_15_gram9_right_eq : splitChild? row10542Orientation.signs box10542_15_gram9_run0 0 0 1 10 (110909597928568) true = box10542_15_gram9_right := by decide +kernel

private theorem box10542_15_gram10_run : box10542_15_gram9_left.bind (run row10542Orientation.signs 0 0x0) = box10542_15_gram9_left :=
  run_from_zero row10542Orientation.signs 0 box10542_15_gram9_left

private def box10542_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram9_left 0 0 1 8 (195853316992136) false).map Grid.toRows)
private def box10542_15_gram10_left : Option (Grid 12) := box10542_15_gram10_leftRows.map Grid.ofRows
private theorem box10542_15_gram10_left_eq : splitChild? row10542Orientation.signs box10542_15_gram9_left 0 0 1 8 (195853316992136) false = box10542_15_gram10_left := by decide +kernel

private def box10542_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram9_left 0 0 1 8 (195853316992136) true).map Grid.toRows)
private def box10542_15_gram10_right : Option (Grid 12) := box10542_15_gram10_rightRows.map Grid.ofRows
private theorem box10542_15_gram10_right_eq : splitChild? row10542Orientation.signs box10542_15_gram9_left 0 0 1 8 (195853316992136) true = box10542_15_gram10_right := by decide +kernel

private def box10542_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram10_left.bind (run row10542Orientation.signs 13 0xa2b1ba212130321021baa286ba41a6808230b184a081a8418031))).map Grid.toRows)
private def box10542_15_gram11_run0 : Option (Grid 12) := box10542_15_gram11_run0Rows.map Grid.ofRows
private theorem box10542_15_gram11_run0_eq : (box10542_15_gram10_left.bind (run row10542Orientation.signs 13 0xa2b1ba212130321021baa286ba41a6808230b184a081a8418031)) = box10542_15_gram11_run0 := by decide +kernel

private theorem box10542_15_gram11_run : box10542_15_gram10_left.bind (run row10542Orientation.signs 13 0xa2b1ba212130321021baa286ba41a6808230b184a081a8418031) = box10542_15_gram11_run0 :=
  box10542_15_gram11_run0_eq

def box10542_15_gram11 : Tree 12 := .close 13 0xa2b1ba212130321021baa286ba41a6808230b184a081a8418031
private theorem box10542_15_gram11_checked : box10542_15_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram11_run (by decide +kernel)

private def box10542_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram10_right.bind (run row10542Orientation.signs 23 0x431040b9b098b094906292319031403132402130421032104391403142a021a093b860a8b38491844381a0818031))).map Grid.toRows)
private def box10542_15_gram12_run0 : Option (Grid 12) := box10542_15_gram12_run0Rows.map Grid.ofRows
private theorem box10542_15_gram12_run0_eq : (box10542_15_gram10_right.bind (run row10542Orientation.signs 23 0x431040b9b098b094906292319031403132402130421032104391403142a021a093b860a8b38491844381a0818031)) = box10542_15_gram12_run0 := by decide +kernel

private theorem box10542_15_gram12_run : box10542_15_gram10_right.bind (run row10542Orientation.signs 23 0x431040b9b098b094906292319031403132402130421032104391403142a021a093b860a8b38491844381a0818031) = box10542_15_gram12_run0 :=
  box10542_15_gram12_run0_eq

def box10542_15_gram12 : Tree 12 := .close 23 0x431040b9b098b094906292319031403132402130421032104391403142a021a093b860a8b38491844381a0818031
private theorem box10542_15_gram12_checked : box10542_15_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram12_run (by decide +kernel)

def box10542_15_gram10 : Tree 12 := .split 0 0x0 1 8 (195853316992136) box10542_15_gram11 box10542_15_gram12
private theorem box10542_15_gram10_checked : box10542_15_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram10_run box10542_15_gram10_left_eq box10542_15_gram10_right_eq box10542_15_gram11_checked box10542_15_gram12_checked

private def box10542_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram9_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_15_gram13_run0 : Option (Grid 12) := box10542_15_gram13_run0Rows.map Grid.ofRows
private theorem box10542_15_gram13_run0_eq : (box10542_15_gram9_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_15_gram13_run0 := by decide +kernel

private theorem box10542_15_gram13_run : box10542_15_gram9_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_15_gram13_run0 :=
  box10542_15_gram13_run0_eq

private def box10542_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram13_run0 0 0 1 8 (195853316992136) false).map Grid.toRows)
private def box10542_15_gram13_left : Option (Grid 12) := box10542_15_gram13_leftRows.map Grid.ofRows
private theorem box10542_15_gram13_left_eq : splitChild? row10542Orientation.signs box10542_15_gram13_run0 0 0 1 8 (195853316992136) false = box10542_15_gram13_left := by decide +kernel

private def box10542_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram13_run0 0 0 1 8 (195853316992136) true).map Grid.toRows)
private def box10542_15_gram13_right : Option (Grid 12) := box10542_15_gram13_rightRows.map Grid.ofRows
private theorem box10542_15_gram13_right_eq : splitChild? row10542Orientation.signs box10542_15_gram13_run0 0 0 1 8 (195853316992136) true = box10542_15_gram13_right := by decide +kernel

private def box10542_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram13_left.bind (run row10542Orientation.signs 11 0x9062923190312130321060a821a091849381a0818031))).map Grid.toRows)
private def box10542_15_gram14_run0 : Option (Grid 12) := box10542_15_gram14_run0Rows.map Grid.ofRows
private theorem box10542_15_gram14_run0_eq : (box10542_15_gram13_left.bind (run row10542Orientation.signs 11 0x9062923190312130321060a821a091849381a0818031)) = box10542_15_gram14_run0 := by decide +kernel

private theorem box10542_15_gram14_run : box10542_15_gram13_left.bind (run row10542Orientation.signs 11 0x9062923190312130321060a821a091849381a0818031) = box10542_15_gram14_run0 :=
  box10542_15_gram14_run0_eq

def box10542_15_gram14 : Tree 12 := .close 11 0x9062923190312130321060a821a091849381a0818031
private theorem box10542_15_gram14_checked : box10542_15_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram14_run (by decide +kernel)

private def box10542_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram13_right.bind (run row10542Orientation.signs 25 0x9062923190312130321021baa2b5b2a1a2b5b2a193b860a8a2b5b2a1a286b391ba41a6808230b384b1849184a081a8418031))).map Grid.toRows)
private def box10542_15_gram15_run0 : Option (Grid 12) := box10542_15_gram15_run0Rows.map Grid.ofRows
private theorem box10542_15_gram15_run0_eq : (box10542_15_gram13_right.bind (run row10542Orientation.signs 25 0x9062923190312130321021baa2b5b2a1a2b5b2a193b860a8a2b5b2a1a286b391ba41a6808230b384b1849184a081a8418031)) = box10542_15_gram15_run0 := by decide +kernel

private theorem box10542_15_gram15_run : box10542_15_gram13_right.bind (run row10542Orientation.signs 25 0x9062923190312130321021baa2b5b2a1a2b5b2a193b860a8a2b5b2a1a286b391ba41a6808230b384b1849184a081a8418031) = box10542_15_gram15_run0 :=
  box10542_15_gram15_run0_eq

def box10542_15_gram15 : Tree 12 := .close 25 0x9062923190312130321021baa2b5b2a1a2b5b2a193b860a8a2b5b2a1a286b391ba41a6808230b384b1849184a081a8418031
private theorem box10542_15_gram15_checked : box10542_15_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram15_run (by decide +kernel)

def box10542_15_gram13 : Tree 12 := .split 1 0xa041 1 8 (195853316992136) box10542_15_gram14 box10542_15_gram15
private theorem box10542_15_gram13_checked : box10542_15_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram13_run box10542_15_gram13_left_eq box10542_15_gram13_right_eq box10542_15_gram14_checked box10542_15_gram15_checked

def box10542_15_gram9 : Tree 12 := .split 2 0x43919184 1 10 (110909597928568) box10542_15_gram10 box10542_15_gram13
private theorem box10542_15_gram9_checked : box10542_15_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram9_run box10542_15_gram9_left_eq box10542_15_gram9_right_eq box10542_15_gram10_checked box10542_15_gram13_checked

def box10542_15_gram7 : Tree 12 := .split 3 0x4310a0414031 1 8 (182007776334833) box10542_15_gram8 box10542_15_gram9
private theorem box10542_15_gram7_checked : box10542_15_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram7_run box10542_15_gram7_left_eq box10542_15_gram7_right_eq box10542_15_gram8_checked box10542_15_gram9_checked

def box10542_15_gram3 : Tree 12 := .split 2 0xa1b4b184 1 10 (91208733880099) box10542_15_gram4 box10542_15_gram7
private theorem box10542_15_gram3_checked : box10542_15_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram3_run box10542_15_gram3_left_eq box10542_15_gram3_right_eq box10542_15_gram4_checked box10542_15_gram7_checked

def box10542_15_gram1 : Tree 12 := .split 8 0x814343104031431040314310b1a44031 1 8 (154316695020228) box10542_15_gram2 box10542_15_gram3
private theorem box10542_15_gram1_checked : box10542_15_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram1_run box10542_15_gram1_left_eq box10542_15_gram1_right_eq box10542_15_gram2_checked box10542_15_gram3_checked

private def box10542_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram0_right.bind (run row10542Orientation.signs 9 0x4310403143104031431081a3a391a0414031))).map Grid.toRows)
private def box10542_15_gram16_run0 : Option (Grid 12) := box10542_15_gram16_run0Rows.map Grid.ofRows
private theorem box10542_15_gram16_run0_eq : (box10542_15_gram0_right.bind (run row10542Orientation.signs 9 0x4310403143104031431081a3a391a0414031)) = box10542_15_gram16_run0 := by decide +kernel

private theorem box10542_15_gram16_run : box10542_15_gram0_right.bind (run row10542Orientation.signs 9 0x4310403143104031431081a3a391a0414031) = box10542_15_gram16_run0 :=
  box10542_15_gram16_run0_eq

private def box10542_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram16_run0 0 0 1 8 (159644337028481) false).map Grid.toRows)
private def box10542_15_gram16_left : Option (Grid 12) := box10542_15_gram16_leftRows.map Grid.ofRows
private theorem box10542_15_gram16_left_eq : splitChild? row10542Orientation.signs box10542_15_gram16_run0 0 0 1 8 (159644337028481) false = box10542_15_gram16_left := by decide +kernel

private def box10542_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram16_run0 0 0 1 8 (159644337028481) true).map Grid.toRows)
private def box10542_15_gram16_right : Option (Grid 12) := box10542_15_gram16_rightRows.map Grid.ofRows
private theorem box10542_15_gram16_right_eq : splitChild? row10542Orientation.signs box10542_15_gram16_run0 0 0 1 8 (159644337028481) true = box10542_15_gram16_right := by decide +kernel

private def box10542_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram16_left.bind (run row10542Orientation.signs 8 0x40838041403143804310804140314381))).map Grid.toRows)
private def box10542_15_gram17_run0 : Option (Grid 12) := box10542_15_gram17_run0Rows.map Grid.ofRows
private theorem box10542_15_gram17_run0_eq : (box10542_15_gram16_left.bind (run row10542Orientation.signs 8 0x40838041403143804310804140314381)) = box10542_15_gram17_run0 := by decide +kernel

private theorem box10542_15_gram17_run : box10542_15_gram16_left.bind (run row10542Orientation.signs 8 0x40838041403143804310804140314381) = box10542_15_gram17_run0 :=
  box10542_15_gram17_run0_eq

def box10542_15_gram17 : Tree 12 := .close 8 0x40838041403143804310804140314381
private theorem box10542_15_gram17_checked : box10542_15_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram17_run (by decide +kernel)

private theorem box10542_15_gram18_run : box10542_15_gram16_right.bind (run row10542Orientation.signs 0 0x0) = box10542_15_gram16_right :=
  run_from_zero row10542Orientation.signs 0 box10542_15_gram16_right

private def box10542_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram16_right 0 0 1 10 (170154659813238) false).map Grid.toRows)
private def box10542_15_gram18_left : Option (Grid 12) := box10542_15_gram18_leftRows.map Grid.ofRows
private theorem box10542_15_gram18_left_eq : splitChild? row10542Orientation.signs box10542_15_gram16_right 0 0 1 10 (170154659813238) false = box10542_15_gram18_left := by decide +kernel

private def box10542_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram16_right 0 0 1 10 (170154659813238) true).map Grid.toRows)
private def box10542_15_gram18_right : Option (Grid 12) := box10542_15_gram18_rightRows.map Grid.ofRows
private theorem box10542_15_gram18_right_eq : splitChild? row10542Orientation.signs box10542_15_gram16_right 0 0 1 10 (170154659813238) true = box10542_15_gram18_right := by decide +kernel

private theorem box10542_15_gram19_run : box10542_15_gram18_left.bind (run row10542Orientation.signs 0 0x0) = box10542_15_gram18_left :=
  run_from_zero row10542Orientation.signs 0 box10542_15_gram18_left

private def box10542_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram18_left 0 0 1 8 (184671597338960) false).map Grid.toRows)
private def box10542_15_gram19_left : Option (Grid 12) := box10542_15_gram19_leftRows.map Grid.ofRows
private theorem box10542_15_gram19_left_eq : splitChild? row10542Orientation.signs box10542_15_gram18_left 0 0 1 8 (184671597338960) false = box10542_15_gram19_left := by decide +kernel

private def box10542_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram18_left 0 0 1 8 (184671597338960) true).map Grid.toRows)
private def box10542_15_gram19_right : Option (Grid 12) := box10542_15_gram19_rightRows.map Grid.ofRows
private theorem box10542_15_gram19_right_eq : splitChild? row10542Orientation.signs box10542_15_gram18_left 0 0 1 8 (184671597338960) true = box10542_15_gram19_right := by decide +kernel

private def box10542_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram19_left.bind (run row10542Orientation.signs 24 0x4098809490629231403132404310421060a893844031a680a840431040314310403142a3a3914391a9419184a0838031))).map Grid.toRows)
private def box10542_15_gram20_run0 : Option (Grid 12) := box10542_15_gram20_run0Rows.map Grid.ofRows
private theorem box10542_15_gram20_run0_eq : (box10542_15_gram19_left.bind (run row10542Orientation.signs 24 0x4098809490629231403132404310421060a893844031a680a840431040314310403142a3a3914391a9419184a0838031)) = box10542_15_gram20_run0 := by decide +kernel

private theorem box10542_15_gram20_run : box10542_15_gram19_left.bind (run row10542Orientation.signs 24 0x4098809490629231403132404310421060a893844031a680a840431040314310403142a3a3914391a9419184a0838031) = box10542_15_gram20_run0 :=
  box10542_15_gram20_run0_eq

def box10542_15_gram20 : Tree 12 := .close 24 0x4098809490629231403132404310421060a893844031a680a840431040314310403142a3a3914391a9419184a0838031
private theorem box10542_15_gram20_checked : box10542_15_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram20_run (by decide +kernel)

private def box10542_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram19_right.bind (run row10542Orientation.signs 1 0xb184))).map Grid.toRows)
private def box10542_15_gram21_run0 : Option (Grid 12) := box10542_15_gram21_run0Rows.map Grid.ofRows
private theorem box10542_15_gram21_run0_eq : (box10542_15_gram19_right.bind (run row10542Orientation.signs 1 0xb184)) = box10542_15_gram21_run0 := by decide +kernel

private theorem box10542_15_gram21_run : box10542_15_gram19_right.bind (run row10542Orientation.signs 1 0xb184) = box10542_15_gram21_run0 :=
  box10542_15_gram21_run0_eq

private def box10542_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram21_run0 0 0 1 10 (150382560895137) false).map Grid.toRows)
private def box10542_15_gram21_left : Option (Grid 12) := box10542_15_gram21_leftRows.map Grid.ofRows
private theorem box10542_15_gram21_left_eq : splitChild? row10542Orientation.signs box10542_15_gram21_run0 0 0 1 10 (150382560895137) false = box10542_15_gram21_left := by decide +kernel

private def box10542_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram21_run0 0 0 1 10 (150382560895137) true).map Grid.toRows)
private def box10542_15_gram21_right : Option (Grid 12) := box10542_15_gram21_rightRows.map Grid.ofRows
private theorem box10542_15_gram21_right_eq : splitChild? row10542Orientation.signs box10542_15_gram21_run0 0 0 1 10 (150382560895137) true = box10542_15_gram21_right := by decide +kernel

private theorem box10542_15_gram22_run : box10542_15_gram21_left.bind (run row10542Orientation.signs 0 0x0) = box10542_15_gram21_left :=
  run_from_zero row10542Orientation.signs 0 box10542_15_gram21_left

private def box10542_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram21_left 0 0 1 8 (197185227494199) false).map Grid.toRows)
private def box10542_15_gram22_left : Option (Grid 12) := box10542_15_gram22_leftRows.map Grid.ofRows
private theorem box10542_15_gram22_left_eq : splitChild? row10542Orientation.signs box10542_15_gram21_left 0 0 1 8 (197185227494199) false = box10542_15_gram22_left := by decide +kernel

private def box10542_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram21_left 0 0 1 8 (197185227494199) true).map Grid.toRows)
private def box10542_15_gram22_right : Option (Grid 12) := box10542_15_gram22_rightRows.map Grid.ofRows
private theorem box10542_15_gram22_right_eq : splitChild? row10542Orientation.signs box10542_15_gram21_left 0 0 1 8 (197185227494199) true = box10542_15_gram22_right := by decide +kernel

private def box10542_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram22_left.bind (run row10542Orientation.signs 21 0x906292312130321021baa2b5b2a160a8a2b5b2a19031a2869381ba41a6808230b1849184a081a8418031))).map Grid.toRows)
private def box10542_15_gram23_run0 : Option (Grid 12) := box10542_15_gram23_run0Rows.map Grid.ofRows
private theorem box10542_15_gram23_run0_eq : (box10542_15_gram22_left.bind (run row10542Orientation.signs 21 0x906292312130321021baa2b5b2a160a8a2b5b2a19031a2869381ba41a6808230b1849184a081a8418031)) = box10542_15_gram23_run0 := by decide +kernel

private theorem box10542_15_gram23_run : box10542_15_gram22_left.bind (run row10542Orientation.signs 21 0x906292312130321021baa2b5b2a160a8a2b5b2a19031a2869381ba41a6808230b1849184a081a8418031) = box10542_15_gram23_run0 :=
  box10542_15_gram23_run0_eq

def box10542_15_gram23 : Tree 12 := .close 21 0x906292312130321021baa2b5b2a160a8a2b5b2a19031a2869381ba41a6808230b1849184a081a8418031
private theorem box10542_15_gram23_checked : box10542_15_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram23_run (by decide +kernel)

private def box10542_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram22_right.bind (run row10542Orientation.signs 26 0x85baba8585baba85421085ba93b8ba85b384b0849031403185ba93b843b8b3914391ba41923193b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_15_gram24_run0 : Option (Grid 12) := box10542_15_gram24_run0Rows.map Grid.ofRows
private theorem box10542_15_gram24_run0_eq : (box10542_15_gram22_right.bind (run row10542Orientation.signs 26 0x85baba8585baba85421085ba93b8ba85b384b0849031403185ba93b843b8b3914391ba41923193b8b384b18491844381a8418031)) = box10542_15_gram24_run0 := by decide +kernel

private theorem box10542_15_gram24_run : box10542_15_gram22_right.bind (run row10542Orientation.signs 26 0x85baba8585baba85421085ba93b8ba85b384b0849031403185ba93b843b8b3914391ba41923193b8b384b18491844381a8418031) = box10542_15_gram24_run0 :=
  box10542_15_gram24_run0_eq

private def box10542_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram24_run0 0 0 1 10 (140496511436087) false).map Grid.toRows)
private def box10542_15_gram24_left : Option (Grid 12) := box10542_15_gram24_leftRows.map Grid.ofRows
private theorem box10542_15_gram24_left_eq : splitChild? row10542Orientation.signs box10542_15_gram24_run0 0 0 1 10 (140496511436087) false = box10542_15_gram24_left := by decide +kernel

private def box10542_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram24_run0 0 0 1 10 (140496511436087) true).map Grid.toRows)
private def box10542_15_gram24_right : Option (Grid 12) := box10542_15_gram24_rightRows.map Grid.ofRows
private theorem box10542_15_gram24_right_eq : splitChild? row10542Orientation.signs box10542_15_gram24_run0 0 0 1 10 (140496511436087) true = box10542_15_gram24_right := by decide +kernel

private def box10542_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram24_left.bind (run row10542Orientation.signs 22 0x10b9b098b0949062923132a0213060a8a2b5b2a13240a296ba8542a0a68085ba60a8a083a391ba41a941a841))).map Grid.toRows)
private def box10542_15_gram25_run0 : Option (Grid 12) := box10542_15_gram25_run0Rows.map Grid.ofRows
private theorem box10542_15_gram25_run0_eq : (box10542_15_gram24_left.bind (run row10542Orientation.signs 22 0x10b9b098b0949062923132a0213060a8a2b5b2a13240a296ba8542a0a68085ba60a8a083a391ba41a941a841)) = box10542_15_gram25_run0 := by decide +kernel

private theorem box10542_15_gram25_run : box10542_15_gram24_left.bind (run row10542Orientation.signs 22 0x10b9b098b0949062923132a0213060a8a2b5b2a13240a296ba8542a0a68085ba60a8a083a391ba41a941a841) = box10542_15_gram25_run0 :=
  box10542_15_gram25_run0_eq

def box10542_15_gram25 : Tree 12 := .close 22 0x10b9b098b0949062923132a0213060a8a2b5b2a13240a296ba8542a0a68085ba60a8a083a391ba41a941a841
private theorem box10542_15_gram25_checked : box10542_15_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram25_run (by decide +kernel)

private def box10542_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram24_right.bind (run row10542Orientation.signs 32 0x40988094906292312130321021a9a2b5b2a092a0a2b5b2a1a2b5b2a1a2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a68085ba60a8ba85a083a391ba41a941a841a041))).map Grid.toRows)
private def box10542_15_gram26_run0 : Option (Grid 12) := box10542_15_gram26_run0Rows.map Grid.ofRows
private theorem box10542_15_gram26_run0_eq : (box10542_15_gram24_right.bind (run row10542Orientation.signs 32 0x40988094906292312130321021a9a2b5b2a092a0a2b5b2a1a2b5b2a1a2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a68085ba60a8ba85a083a391ba41a941a841a041)) = box10542_15_gram26_run0 := by decide +kernel

private def box10542_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram26_run0.bind (run row10542Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box10542_15_gram26_run32 : Option (Grid 12) := box10542_15_gram26_run32Rows.map Grid.ofRows
private theorem box10542_15_gram26_run32_eq : (box10542_15_gram26_run0.bind (run row10542Orientation.signs 3 0x409880949062)) = box10542_15_gram26_run32 := by decide +kernel

private theorem box10542_15_gram26_run : box10542_15_gram24_right.bind (run row10542Orientation.signs 35 0x40988094906292312130321021a9a2b5b2a092a0a2b5b2a1a2b5b2a1a2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a68085ba60a8ba85a083a391ba41a941a841a041) = box10542_15_gram26_run32 :=
  run_from_eq row10542Orientation.signs 32 3 0x40988094906292312130321021a9a2b5b2a092a0a2b5b2a1a2b5b2a1a2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a68085ba60a8ba85a083a391ba41a941a841a041 box10542_15_gram26_run0_eq (box10542_15_gram26_run32_eq)

def box10542_15_gram26 : Tree 12 := .close 35 0x40988094906292312130321021a9a2b5b2a092a0a2b5b2a1a2b5b2a1a2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a68085ba60a8ba85a083a391ba41a941a841a041
private theorem box10542_15_gram26_checked : box10542_15_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram26_run (by decide +kernel)

def box10542_15_gram24 : Tree 12 := .split 26 0x85baba8585baba85421085ba93b8ba85b384b0849031403185ba93b843b8b3914391ba41923193b8b384b18491844381a8418031 1 10 (140496511436087) box10542_15_gram25 box10542_15_gram26
private theorem box10542_15_gram24_checked : box10542_15_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram24_run box10542_15_gram24_left_eq box10542_15_gram24_right_eq box10542_15_gram25_checked box10542_15_gram26_checked

def box10542_15_gram22 : Tree 12 := .split 0 0x0 1 8 (197185227494199) box10542_15_gram23 box10542_15_gram24
private theorem box10542_15_gram22_checked : box10542_15_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram22_run box10542_15_gram22_left_eq box10542_15_gram22_right_eq box10542_15_gram23_checked box10542_15_gram24_checked

private def box10542_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram21_right.bind (run row10542Orientation.signs 3 0xba85ba41a041))).map Grid.toRows)
private def box10542_15_gram27_run0 : Option (Grid 12) := box10542_15_gram27_run0Rows.map Grid.ofRows
private theorem box10542_15_gram27_run0_eq : (box10542_15_gram21_right.bind (run row10542Orientation.signs 3 0xba85ba41a041)) = box10542_15_gram27_run0 := by decide +kernel

private theorem box10542_15_gram27_run : box10542_15_gram21_right.bind (run row10542Orientation.signs 3 0xba85ba41a041) = box10542_15_gram27_run0 :=
  box10542_15_gram27_run0_eq

private def box10542_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram27_run0 0 0 1 8 (197185227494199) false).map Grid.toRows)
private def box10542_15_gram27_left : Option (Grid 12) := box10542_15_gram27_leftRows.map Grid.ofRows
private theorem box10542_15_gram27_left_eq : splitChild? row10542Orientation.signs box10542_15_gram27_run0 0 0 1 8 (197185227494199) false = box10542_15_gram27_left := by decide +kernel

private def box10542_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram27_run0 0 0 1 8 (197185227494199) true).map Grid.toRows)
private def box10542_15_gram27_right : Option (Grid 12) := box10542_15_gram27_rightRows.map Grid.ofRows
private theorem box10542_15_gram27_right_eq : splitChild? row10542Orientation.signs box10542_15_gram27_run0 0 0 1 8 (197185227494199) true = box10542_15_gram27_right := by decide +kernel

private def box10542_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram27_left.bind (run row10542Orientation.signs 32 0x53baba8585ba50a853a7ba85b08490314031a68085ba75ba93b853a8ba85b38471a3b7a1b791b391a39143919381ba41a94185bab1849184a0834381a8418031))).map Grid.toRows)
private def box10542_15_gram28_run0 : Option (Grid 12) := box10542_15_gram28_run0Rows.map Grid.ofRows
private theorem box10542_15_gram28_run0_eq : (box10542_15_gram27_left.bind (run row10542Orientation.signs 32 0x53baba8585ba50a853a7ba85b08490314031a68085ba75ba93b853a8ba85b38471a3b7a1b791b391a39143919381ba41a94185bab1849184a0834381a8418031)) = box10542_15_gram28_run0 := by decide +kernel

private theorem box10542_15_gram28_run : box10542_15_gram27_left.bind (run row10542Orientation.signs 32 0x53baba8585ba50a853a7ba85b08490314031a68085ba75ba93b853a8ba85b38471a3b7a1b791b391a39143919381ba41a94185bab1849184a0834381a8418031) = box10542_15_gram28_run0 :=
  box10542_15_gram28_run0_eq

private def box10542_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram28_run0 0 0 1 10 (160268610354187) false).map Grid.toRows)
private def box10542_15_gram28_left : Option (Grid 12) := box10542_15_gram28_leftRows.map Grid.ofRows
private theorem box10542_15_gram28_left_eq : splitChild? row10542Orientation.signs box10542_15_gram28_run0 0 0 1 10 (160268610354187) false = box10542_15_gram28_left := by decide +kernel

private def box10542_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram28_run0 0 0 1 10 (160268610354187) true).map Grid.toRows)
private def box10542_15_gram28_right : Option (Grid 12) := box10542_15_gram28_rightRows.map Grid.ofRows
private theorem box10542_15_gram28_right_eq : splitChild? row10542Orientation.signs box10542_15_gram28_run0 0 0 1 10 (160268610354187) true = box10542_15_gram28_right := by decide +kernel

private def box10542_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram28_left.bind (run row10542Orientation.signs 13 0x10b9b098b09480949062923132a060a8a2b5b2a1a271ba41a841))).map Grid.toRows)
private def box10542_15_gram29_run0 : Option (Grid 12) := box10542_15_gram29_run0Rows.map Grid.ofRows
private theorem box10542_15_gram29_run0_eq : (box10542_15_gram28_left.bind (run row10542Orientation.signs 13 0x10b9b098b09480949062923132a060a8a2b5b2a1a271ba41a841)) = box10542_15_gram29_run0 := by decide +kernel

private theorem box10542_15_gram29_run : box10542_15_gram28_left.bind (run row10542Orientation.signs 13 0x10b9b098b09480949062923132a060a8a2b5b2a1a271ba41a841) = box10542_15_gram29_run0 :=
  box10542_15_gram29_run0_eq

def box10542_15_gram29 : Tree 12 := .close 13 0x10b9b098b09480949062923132a060a8a2b5b2a1a271ba41a841
private theorem box10542_15_gram29_checked : box10542_15_gram29.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram29_run (by decide +kernel)

private def box10542_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram28_right.bind (run row10542Orientation.signs 10 0x9052923132a050ba95a3a391a271ba41a941a041))).map Grid.toRows)
private def box10542_15_gram30_run0 : Option (Grid 12) := box10542_15_gram30_run0Rows.map Grid.ofRows
private theorem box10542_15_gram30_run0_eq : (box10542_15_gram28_right.bind (run row10542Orientation.signs 10 0x9052923132a050ba95a3a391a271ba41a941a041)) = box10542_15_gram30_run0 := by decide +kernel

private theorem box10542_15_gram30_run : box10542_15_gram28_right.bind (run row10542Orientation.signs 10 0x9052923132a050ba95a3a391a271ba41a941a041) = box10542_15_gram30_run0 :=
  box10542_15_gram30_run0_eq

def box10542_15_gram30 : Tree 12 := .close 10 0x9052923132a050ba95a3a391a271ba41a941a041
private theorem box10542_15_gram30_checked : box10542_15_gram30.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram30_run (by decide +kernel)

def box10542_15_gram28 : Tree 12 := .split 32 0x53baba8585ba50a853a7ba85b08490314031a68085ba75ba93b853a8ba85b38471a3b7a1b791b391a39143919381ba41a94185bab1849184a0834381a8418031 1 10 (160268610354187) box10542_15_gram29 box10542_15_gram30
private theorem box10542_15_gram28_checked : box10542_15_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram28_run box10542_15_gram28_left_eq box10542_15_gram28_right_eq box10542_15_gram29_checked box10542_15_gram30_checked

private def box10542_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram27_right.bind (run row10542Orientation.signs 26 0x7093504353ba53a7ba85b084b0319031403185ba75ba54ba93b853b8ba85b384b7a1b791b391a3914391ba41a94185bab1849184))).map Grid.toRows)
private def box10542_15_gram31_run0 : Option (Grid 12) := box10542_15_gram31_run0Rows.map Grid.ofRows
private theorem box10542_15_gram31_run0_eq : (box10542_15_gram27_right.bind (run row10542Orientation.signs 26 0x7093504353ba53a7ba85b084b0319031403185ba75ba54ba93b853b8ba85b384b7a1b791b391a3914391ba41a94185bab1849184)) = box10542_15_gram31_run0 := by decide +kernel

private theorem box10542_15_gram31_run : box10542_15_gram27_right.bind (run row10542Orientation.signs 26 0x7093504353ba53a7ba85b084b0319031403185ba75ba54ba93b853b8ba85b384b7a1b791b391a3914391ba41a94185bab1849184) = box10542_15_gram31_run0 :=
  box10542_15_gram31_run0_eq

private def box10542_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram31_run0 0 0 1 10 (160268610354187) false).map Grid.toRows)
private def box10542_15_gram31_left : Option (Grid 12) := box10542_15_gram31_leftRows.map Grid.ofRows
private theorem box10542_15_gram31_left_eq : splitChild? row10542Orientation.signs box10542_15_gram31_run0 0 0 1 10 (160268610354187) false = box10542_15_gram31_left := by decide +kernel

private def box10542_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram31_run0 0 0 1 10 (160268610354187) true).map Grid.toRows)
private def box10542_15_gram31_right : Option (Grid 12) := box10542_15_gram31_rightRows.map Grid.ofRows
private theorem box10542_15_gram31_right_eq : splitChild? row10542Orientation.signs box10542_15_gram31_run0 0 0 1 10 (160268610354187) true = box10542_15_gram31_right := by decide +kernel

private def box10542_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram31_left.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a841))).map Grid.toRows)
private def box10542_15_gram32_run0 : Option (Grid 12) := box10542_15_gram32_run0Rows.map Grid.ofRows
private theorem box10542_15_gram32_run0_eq : (box10542_15_gram31_left.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a841)) = box10542_15_gram32_run0 := by decide +kernel

private theorem box10542_15_gram32_run : box10542_15_gram31_left.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a841) = box10542_15_gram32_run0 :=
  box10542_15_gram32_run0_eq

private def box10542_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram32_run0 0 0 1 8 (203442042571819) false).map Grid.toRows)
private def box10542_15_gram32_left : Option (Grid 12) := box10542_15_gram32_leftRows.map Grid.ofRows
private theorem box10542_15_gram32_left_eq : splitChild? row10542Orientation.signs box10542_15_gram32_run0 0 0 1 8 (203442042571819) false = box10542_15_gram32_left := by decide +kernel

private def box10542_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_15_gram32_run0 0 0 1 8 (203442042571819) true).map Grid.toRows)
private def box10542_15_gram32_right : Option (Grid 12) := box10542_15_gram32_rightRows.map Grid.ofRows
private theorem box10542_15_gram32_right_eq : splitChild? row10542Orientation.signs box10542_15_gram32_run0 0 0 1 8 (203442042571819) true = box10542_15_gram32_right := by decide +kernel

private def box10542_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram32_left.bind (run row10542Orientation.signs 28 0x9052923190313240421050ba95b893b8ba85b384b08495a342a3b391a3914391ba41a941403185ba93b8b384b1849184a0834381a8418031))).map Grid.toRows)
private def box10542_15_gram33_run0 : Option (Grid 12) := box10542_15_gram33_run0Rows.map Grid.ofRows
private theorem box10542_15_gram33_run0_eq : (box10542_15_gram32_left.bind (run row10542Orientation.signs 28 0x9052923190313240421050ba95b893b8ba85b384b08495a342a3b391a3914391ba41a941403185ba93b8b384b1849184a0834381a8418031)) = box10542_15_gram33_run0 := by decide +kernel

private theorem box10542_15_gram33_run : box10542_15_gram32_left.bind (run row10542Orientation.signs 28 0x9052923190313240421050ba95b893b8ba85b384b08495a342a3b391a3914391ba41a941403185ba93b8b384b1849184a0834381a8418031) = box10542_15_gram33_run0 :=
  box10542_15_gram33_run0_eq

def box10542_15_gram33 : Tree 12 := .close 28 0x9052923190313240421050ba95b893b8ba85b384b08495a342a3b391a3914391ba41a941403185ba93b8b384b1849184a0834381a8418031
private theorem box10542_15_gram33_checked : box10542_15_gram33.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box10542_15_gram33_run (by decide +kernel)

private def box10542_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram32_right.bind (run row10542Orientation.signs 29 0x90626052923190313240421050ba93b860a8a697a8b5b384b08497a342a3a0b1b391a3914391ba41a9414031a680b1849184b084438140818031))).map Grid.toRows)
private def box10542_15_gram34_run0 : Option (Grid 12) := box10542_15_gram34_run0Rows.map Grid.ofRows
private theorem box10542_15_gram34_run0_eq : (box10542_15_gram32_right.bind (run row10542Orientation.signs 29 0x90626052923190313240421050ba93b860a8a697a8b5b384b08497a342a3a0b1b391a3914391ba41a9414031a680b1849184b084438140818031)) = box10542_15_gram34_run0 := by decide +kernel

private theorem box10542_15_gram34_run : box10542_15_gram32_right.bind (run row10542Orientation.signs 29 0x90626052923190313240421050ba93b860a8a697a8b5b384b08497a342a3a0b1b391a3914391ba41a9414031a680b1849184b084438140818031) = box10542_15_gram34_run0 :=
  box10542_15_gram34_run0_eq

def box10542_15_gram34 : Tree 12 := .close 29 0x90626052923190313240421050ba93b860a8a697a8b5b384b08497a342a3a0b1b391a3914391ba41a9414031a680b1849184b084438140818031
private theorem box10542_15_gram34_checked : box10542_15_gram34.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram34_run (by decide +kernel)

def box10542_15_gram32 : Tree 12 := .split 6 0xba8585baba8585baba41a841 1 8 (203442042571819) box10542_15_gram33 box10542_15_gram34
private theorem box10542_15_gram32_checked : box10542_15_gram32.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram32_run box10542_15_gram32_left_eq box10542_15_gram32_right_eq box10542_15_gram33_checked box10542_15_gram34_checked

private def box10542_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram31_right.bind (run row10542Orientation.signs 13 0x9052923132a0217050ba95a372a370a3a391a271ba41a941a041))).map Grid.toRows)
private def box10542_15_gram35_run0 : Option (Grid 12) := box10542_15_gram35_run0Rows.map Grid.ofRows
private theorem box10542_15_gram35_run0_eq : (box10542_15_gram31_right.bind (run row10542Orientation.signs 13 0x9052923132a0217050ba95a372a370a3a391a271ba41a941a041)) = box10542_15_gram35_run0 := by decide +kernel

private theorem box10542_15_gram35_run : box10542_15_gram31_right.bind (run row10542Orientation.signs 13 0x9052923132a0217050ba95a372a370a3a391a271ba41a941a041) = box10542_15_gram35_run0 :=
  box10542_15_gram35_run0_eq

def box10542_15_gram35 : Tree 12 := .close 13 0x9052923132a0217050ba95a372a370a3a391a271ba41a941a041
private theorem box10542_15_gram35_checked : box10542_15_gram35.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram35_run (by decide +kernel)

def box10542_15_gram31 : Tree 12 := .split 26 0x7093504353ba53a7ba85b084b0319031403185ba75ba54ba93b853b8ba85b384b7a1b791b391a3914391ba41a94185bab1849184 1 10 (160268610354187) box10542_15_gram32 box10542_15_gram35
private theorem box10542_15_gram31_checked : box10542_15_gram31.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram31_run box10542_15_gram31_left_eq box10542_15_gram31_right_eq box10542_15_gram32_checked box10542_15_gram35_checked

def box10542_15_gram27 : Tree 12 := .split 3 0xba85ba41a041 1 8 (197185227494199) box10542_15_gram28 box10542_15_gram31
private theorem box10542_15_gram27_checked : box10542_15_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram27_run box10542_15_gram27_left_eq box10542_15_gram27_right_eq box10542_15_gram28_checked box10542_15_gram31_checked

def box10542_15_gram21 : Tree 12 := .split 1 0xb184 1 10 (150382560895137) box10542_15_gram22 box10542_15_gram27
private theorem box10542_15_gram21_checked : box10542_15_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram21_run box10542_15_gram21_left_eq box10542_15_gram21_right_eq box10542_15_gram22_checked box10542_15_gram27_checked

def box10542_15_gram19 : Tree 12 := .split 0 0x0 1 8 (184671597338960) box10542_15_gram20 box10542_15_gram21
private theorem box10542_15_gram19_checked : box10542_15_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box10542_15_gram19_run box10542_15_gram19_left_eq box10542_15_gram19_right_eq box10542_15_gram20_checked box10542_15_gram21_checked

private def box10542_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_15_gram18_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_15_gram36_run0 : Option (Grid 12) := box10542_15_gram36_run0Rows.map Grid.ofRows
private theorem box10542_15_gram36_run0_eq : (box10542_15_gram18_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_15_gram36_run0 := by decide +kernel

private theorem box10542_15_gram36_run : box10542_15_gram18_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_15_gram36_run0 :=
  box10542_15_gram36_run0_eq

def box10542_15_gram36 : Tree 12 := .close 1 0xa031
private theorem box10542_15_gram36_checked : box10542_15_gram36.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box10542_15_gram36_run (by decide +kernel)

def box10542_15_gram18 : Tree 12 := .split 0 0x0 1 10 (170154659813238) box10542_15_gram19 box10542_15_gram36
private theorem box10542_15_gram18_checked : box10542_15_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram18_run box10542_15_gram18_left_eq box10542_15_gram18_right_eq box10542_15_gram19_checked box10542_15_gram36_checked

def box10542_15_gram16 : Tree 12 := .split 9 0x4310403143104031431081a3a391a0414031 1 8 (159644337028481) box10542_15_gram17 box10542_15_gram18
private theorem box10542_15_gram16_checked : box10542_15_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_15_gram16_run box10542_15_gram16_left_eq box10542_15_gram16_right_eq box10542_15_gram17_checked box10542_15_gram18_checked

def box10542_15_gram0 : Tree 12 := .split 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130 1 10 (130610461977037) box10542_15_gram1 box10542_15_gram16
private theorem box10542_15_gram0_checked : box10542_15_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_15_start = true :=
  Tree.checkToFrom_split_eq box10542_15_gram0_run box10542_15_gram0_left_eq box10542_15_gram0_right_eq box10542_15_gram1_checked box10542_15_gram16_checked

def box10542_15 : CoherenceTree 12 := .box box10542_15_gram0

theorem box10542_15_checked : box10542_15.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10542_15_gram0)
    box10542_15_start_eq box10542_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
