module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10459_5_start : Option (Grid 12) := box10459_5_startRows.map Grid.ofRows
private theorem box10459_5_start_eq : (some (angleStart row10459Pattern row10459Cuts (205635062673177, 206004498580110))) = box10459_5_start := by decide +kernel

private def box10459_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270))).map Grid.toRows)
private def box10459_5_gram0_run0 : Option (Grid 12) := box10459_5_gram0_run0Rows.map Grid.ofRows
private theorem box10459_5_gram0_run0_eq : (box10459_5_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270)) = box10459_5_gram0_run0 := by decide +kernel

private theorem box10459_5_gram0_run : box10459_5_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270) = box10459_5_gram0_run0 :=
  box10459_5_gram0_run0_eq

private def box10459_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram0_run0 0 0 4 7 (-117183125769715) false).map Grid.toRows)
private def box10459_5_gram0_left : Option (Grid 12) := box10459_5_gram0_leftRows.map Grid.ofRows
private theorem box10459_5_gram0_left_eq : splitChild? row10459Orientation.signs box10459_5_gram0_run0 0 0 4 7 (-117183125769715) false = box10459_5_gram0_left := by decide +kernel

private def box10459_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram0_run0 0 0 4 7 (-117183125769715) true).map Grid.toRows)
private def box10459_5_gram0_right : Option (Grid 12) := box10459_5_gram0_rightRows.map Grid.ofRows
private theorem box10459_5_gram0_right_eq : splitChild? row10459Orientation.signs box10459_5_gram0_run0 0 0 4 7 (-117183125769715) true = box10459_5_gram0_right := by decide +kernel

private def box10459_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_5_gram1_run0 : Option (Grid 12) := box10459_5_gram1_run0Rows.map Grid.ofRows
private theorem box10459_5_gram1_run0_eq : (box10459_5_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_5_gram1_run0 := by decide +kernel

private theorem box10459_5_gram1_run : box10459_5_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_5_gram1_run0 :=
  box10459_5_gram1_run0_eq

def box10459_5_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_5_gram1_checked : box10459_5_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_5_gram1_run (by decide +kernel)

private def box10459_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram0_right.bind (run row10459Orientation.signs 10 0x4310a97440314380431040314380431040314380))).map Grid.toRows)
private def box10459_5_gram2_run0 : Option (Grid 12) := box10459_5_gram2_run0Rows.map Grid.ofRows
private theorem box10459_5_gram2_run0_eq : (box10459_5_gram0_right.bind (run row10459Orientation.signs 10 0x4310a97440314380431040314380431040314380)) = box10459_5_gram2_run0 := by decide +kernel

private theorem box10459_5_gram2_run : box10459_5_gram0_right.bind (run row10459Orientation.signs 10 0x4310a97440314380431040314380431040314380) = box10459_5_gram2_run0 :=
  box10459_5_gram2_run0_eq

private def box10459_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram2_run0 0 0 3 4 (91899337755125) false).map Grid.toRows)
private def box10459_5_gram2_left : Option (Grid 12) := box10459_5_gram2_leftRows.map Grid.ofRows
private theorem box10459_5_gram2_left_eq : splitChild? row10459Orientation.signs box10459_5_gram2_run0 0 0 3 4 (91899337755125) false = box10459_5_gram2_left := by decide +kernel

private def box10459_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram2_run0 0 0 3 4 (91899337755125) true).map Grid.toRows)
private def box10459_5_gram2_right : Option (Grid 12) := box10459_5_gram2_rightRows.map Grid.ofRows
private theorem box10459_5_gram2_right_eq : splitChild? row10459Orientation.signs box10459_5_gram2_run0 0 0 3 4 (91899337755125) true = box10459_5_gram2_right := by decide +kernel

private def box10459_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram2_left.bind (run row10459Orientation.signs 6 0x814340314380403143804031))).map Grid.toRows)
private def box10459_5_gram3_run0 : Option (Grid 12) := box10459_5_gram3_run0Rows.map Grid.ofRows
private theorem box10459_5_gram3_run0_eq : (box10459_5_gram2_left.bind (run row10459Orientation.signs 6 0x814340314380403143804031)) = box10459_5_gram3_run0 := by decide +kernel

private theorem box10459_5_gram3_run : box10459_5_gram2_left.bind (run row10459Orientation.signs 6 0x814340314380403143804031) = box10459_5_gram3_run0 :=
  box10459_5_gram3_run0_eq

private def box10459_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram3_run0 0 0 4 7 (-78783892374805) false).map Grid.toRows)
private def box10459_5_gram3_left : Option (Grid 12) := box10459_5_gram3_leftRows.map Grid.ofRows
private theorem box10459_5_gram3_left_eq : splitChild? row10459Orientation.signs box10459_5_gram3_run0 0 0 4 7 (-78783892374805) false = box10459_5_gram3_left := by decide +kernel

private def box10459_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram3_run0 0 0 4 7 (-78783892374805) true).map Grid.toRows)
private def box10459_5_gram3_right : Option (Grid 12) := box10459_5_gram3_rightRows.map Grid.ofRows
private theorem box10459_5_gram3_right_eq : splitChild? row10459Orientation.signs box10459_5_gram3_run0 0 0 4 7 (-78783892374805) true = box10459_5_gram3_right := by decide +kernel

private def box10459_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram3_left.bind (run row10459Orientation.signs 3 0xa054705454a7))).map Grid.toRows)
private def box10459_5_gram4_run0 : Option (Grid 12) := box10459_5_gram4_run0Rows.map Grid.ofRows
private theorem box10459_5_gram4_run0_eq : (box10459_5_gram3_left.bind (run row10459Orientation.signs 3 0xa054705454a7)) = box10459_5_gram4_run0 := by decide +kernel

private theorem box10459_5_gram4_run : box10459_5_gram3_left.bind (run row10459Orientation.signs 3 0xa054705454a7) = box10459_5_gram4_run0 :=
  box10459_5_gram4_run0_eq

private def box10459_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram4_run0 0 0 3 4 (68935834562411) false).map Grid.toRows)
private def box10459_5_gram4_left : Option (Grid 12) := box10459_5_gram4_leftRows.map Grid.ofRows
private theorem box10459_5_gram4_left_eq : splitChild? row10459Orientation.signs box10459_5_gram4_run0 0 0 3 4 (68935834562411) false = box10459_5_gram4_left := by decide +kernel

private def box10459_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram4_run0 0 0 3 4 (68935834562411) true).map Grid.toRows)
private def box10459_5_gram4_right : Option (Grid 12) := box10459_5_gram4_rightRows.map Grid.ofRows
private theorem box10459_5_gram4_right_eq : splitChild? row10459Orientation.signs box10459_5_gram4_run0 0 0 3 4 (68935834562411) true = box10459_5_gram4_right := by decide +kernel

private def box10459_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram4_left.bind (run row10459Orientation.signs 32 0xb084b0525042b4a0b2a042a0ba80a280a840a0b8b0a882b5b2a3b052b271a840b740854032402130b0a8b1845074a254b4a37183708387438143a04370434380427087403240421070834083874380437043))).map Grid.toRows)
private def box10459_5_gram5_run0 : Option (Grid 12) := box10459_5_gram5_run0Rows.map Grid.ofRows
private theorem box10459_5_gram5_run0_eq : (box10459_5_gram4_left.bind (run row10459Orientation.signs 32 0xb084b0525042b4a0b2a042a0ba80a280a840a0b8b0a882b5b2a3b052b271a840b740854032402130b0a8b1845074a254b4a37183708387438143a04370434380427087403240421070834083874380437043)) = box10459_5_gram5_run0 := by decide +kernel

private def box10459_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram5_run0.bind (run row10459Orientation.signs 9 0xb084b0525042b4a0b2a042a0ba80a280a840))).map Grid.toRows)
private def box10459_5_gram5_run32 : Option (Grid 12) := box10459_5_gram5_run32Rows.map Grid.ofRows
private theorem box10459_5_gram5_run32_eq : (box10459_5_gram5_run0.bind (run row10459Orientation.signs 9 0xb084b0525042b4a0b2a042a0ba80a280a840)) = box10459_5_gram5_run32 := by decide +kernel

private theorem box10459_5_gram5_run : box10459_5_gram4_left.bind (run row10459Orientation.signs 41 0xb084b0525042b4a0b2a042a0ba80a280a840a0b8b0a882b5b2a3b052b271a840b740854032402130b0a8b1845074a254b4a37183708387438143a04370434380427087403240421070834083874380437043) = box10459_5_gram5_run32 :=
  run_from_eq row10459Orientation.signs 32 9 0xb084b0525042b4a0b2a042a0ba80a280a840a0b8b0a882b5b2a3b052b271a840b740854032402130b0a8b1845074a254b4a37183708387438143a04370434380427087403240421070834083874380437043 box10459_5_gram5_run0_eq (box10459_5_gram5_run32_eq)

def box10459_5_gram5 : Tree 12 := .close 41 0xb084b0525042b4a0b2a042a0ba80a280a840a0b8b0a882b5b2a3b052b271a840b740854032402130b0a8b1845074a254b4a37183708387438143a04370434380427087403240421070834083874380437043
private theorem box10459_5_gram5_checked : box10459_5_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_5_gram5_run (by decide +kernel)

private def box10459_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram4_right.bind (run row10459Orientation.signs 6 0x32404210b084b4a340315340))).map Grid.toRows)
private def box10459_5_gram6_run0 : Option (Grid 12) := box10459_5_gram6_run0Rows.map Grid.ofRows
private theorem box10459_5_gram6_run0_eq : (box10459_5_gram4_right.bind (run row10459Orientation.signs 6 0x32404210b084b4a340315340)) = box10459_5_gram6_run0 := by decide +kernel

private theorem box10459_5_gram6_run : box10459_5_gram4_right.bind (run row10459Orientation.signs 6 0x32404210b084b4a340315340) = box10459_5_gram6_run0 :=
  box10459_5_gram6_run0_eq

private def box10459_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram6_run0 0 0 4 7 (-97983509072260) false).map Grid.toRows)
private def box10459_5_gram6_left : Option (Grid 12) := box10459_5_gram6_leftRows.map Grid.ofRows
private theorem box10459_5_gram6_left_eq : splitChild? row10459Orientation.signs box10459_5_gram6_run0 0 0 4 7 (-97983509072260) false = box10459_5_gram6_left := by decide +kernel

private def box10459_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram6_run0 0 0 4 7 (-97983509072260) true).map Grid.toRows)
private def box10459_5_gram6_right : Option (Grid 12) := box10459_5_gram6_rightRows.map Grid.ofRows
private theorem box10459_5_gram6_right_eq : splitChild? row10459Orientation.signs box10459_5_gram6_run0 0 0 4 7 (-97983509072260) true = box10459_5_gram6_right := by decide +kernel

private def box10459_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram6_left.bind (run row10459Orientation.signs 29 0x4082804242718231423121303210218782b5b2a3874085403240213074a55074a2548254423185403240421054a7507470544273874370432130))).map Grid.toRows)
private def box10459_5_gram7_run0 : Option (Grid 12) := box10459_5_gram7_run0Rows.map Grid.ofRows
private theorem box10459_5_gram7_run0_eq : (box10459_5_gram6_left.bind (run row10459Orientation.signs 29 0x4082804242718231423121303210218782b5b2a3874085403240213074a55074a2548254423185403240421054a7507470544273874370432130)) = box10459_5_gram7_run0 := by decide +kernel

private theorem box10459_5_gram7_run : box10459_5_gram6_left.bind (run row10459Orientation.signs 29 0x4082804242718231423121303210218782b5b2a3874085403240213074a55074a2548254423185403240421054a7507470544273874370432130) = box10459_5_gram7_run0 :=
  box10459_5_gram7_run0_eq

def box10459_5_gram7 : Tree 12 := .close 29 0x4082804242718231423121303210218782b5b2a3874085403240213074a55074a2548254423185403240421054a7507470544273874370432130
private theorem box10459_5_gram7_checked : box10459_5_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box10459_5_gram7_run (by decide +kernel)

private def box10459_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram6_right.bind (run row10459Orientation.signs 23 0xba80a84080baa0b8b052b2712130b0a8b795b1845074b4533240b3a895a754a7a974a3745374a074714370434271))).map Grid.toRows)
private def box10459_5_gram8_run0 : Option (Grid 12) := box10459_5_gram8_run0Rows.map Grid.ofRows
private theorem box10459_5_gram8_run0_eq : (box10459_5_gram6_right.bind (run row10459Orientation.signs 23 0xba80a84080baa0b8b052b2712130b0a8b795b1845074b4533240b3a895a754a7a974a3745374a074714370434271)) = box10459_5_gram8_run0 := by decide +kernel

private theorem box10459_5_gram8_run : box10459_5_gram6_right.bind (run row10459Orientation.signs 23 0xba80a84080baa0b8b052b2712130b0a8b795b1845074b4533240b3a895a754a7a974a3745374a074714370434271) = box10459_5_gram8_run0 :=
  box10459_5_gram8_run0_eq

def box10459_5_gram8 : Tree 12 := .close 23 0xba80a84080baa0b8b052b2712130b0a8b795b1845074b4533240b3a895a754a7a974a3745374a074714370434271
private theorem box10459_5_gram8_checked : box10459_5_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box10459_5_gram8_run (by decide +kernel)

def box10459_5_gram6 : Tree 12 := .split 6 0x32404210b084b4a340315340 4 7 (-97983509072260) box10459_5_gram7 box10459_5_gram8
private theorem box10459_5_gram6_checked : box10459_5_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_5_gram6_run box10459_5_gram6_left_eq box10459_5_gram6_right_eq box10459_5_gram7_checked box10459_5_gram8_checked

def box10459_5_gram4 : Tree 12 := .split 3 0xa054705454a7 3 4 (68935834562411) box10459_5_gram5 box10459_5_gram6
private theorem box10459_5_gram4_checked : box10459_5_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_5_gram4_run box10459_5_gram4_left_eq box10459_5_gram4_right_eq box10459_5_gram5_checked box10459_5_gram6_checked

private def box10459_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram3_right.bind (run row10459Orientation.signs 29 0xb052b271b1845074b4538740b3a8a397b7957495935495a7b084a9745374b083b453b3a8a397749593545374a0542170534095a75497a9747043))).map Grid.toRows)
private def box10459_5_gram9_run0 : Option (Grid 12) := box10459_5_gram9_run0Rows.map Grid.ofRows
private theorem box10459_5_gram9_run0_eq : (box10459_5_gram3_right.bind (run row10459Orientation.signs 29 0xb052b271b1845074b4538740b3a8a397b7957495935495a7b084a9745374b083b453b3a8a397749593545374a0542170534095a75497a9747043)) = box10459_5_gram9_run0 := by decide +kernel

private theorem box10459_5_gram9_run : box10459_5_gram3_right.bind (run row10459Orientation.signs 29 0xb052b271b1845074b4538740b3a8a397b7957495935495a7b084a9745374b083b453b3a8a397749593545374a0542170534095a75497a9747043) = box10459_5_gram9_run0 :=
  box10459_5_gram9_run0_eq

private def box10459_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram9_run0 0 0 3 4 (68935834562411) false).map Grid.toRows)
private def box10459_5_gram9_left : Option (Grid 12) := box10459_5_gram9_leftRows.map Grid.ofRows
private theorem box10459_5_gram9_left_eq : splitChild? row10459Orientation.signs box10459_5_gram9_run0 0 0 3 4 (68935834562411) false = box10459_5_gram9_left := by decide +kernel

private def box10459_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_5_gram9_run0 0 0 3 4 (68935834562411) true).map Grid.toRows)
private def box10459_5_gram9_right : Option (Grid 12) := box10459_5_gram9_rightRows.map Grid.ofRows
private theorem box10459_5_gram9_right_eq : splitChild? row10459Orientation.signs box10459_5_gram9_run0 0 0 3 4 (68935834562411) true = box10459_5_gram9_right := by decide +kernel

private def box10459_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram9_left.bind (run row10459Orientation.signs 11 0xb052b2712170b0a8b1845074b4a3a043704350434031))).map Grid.toRows)
private def box10459_5_gram10_run0 : Option (Grid 12) := box10459_5_gram10_run0Rows.map Grid.ofRows
private theorem box10459_5_gram10_run0_eq : (box10459_5_gram9_left.bind (run row10459Orientation.signs 11 0xb052b2712170b0a8b1845074b4a3a043704350434031)) = box10459_5_gram10_run0 := by decide +kernel

private theorem box10459_5_gram10_run : box10459_5_gram9_left.bind (run row10459Orientation.signs 11 0xb052b2712170b0a8b1845074b4a3a043704350434031) = box10459_5_gram10_run0 :=
  box10459_5_gram10_run0_eq

def box10459_5_gram10 : Tree 12 := .close 11 0xb052b2712170b0a8b1845074b4a3a043704350434031
private theorem box10459_5_gram10_checked : box10459_5_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box10459_5_gram10_run (by decide +kernel)

private def box10459_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram9_right.bind (run row10459Orientation.signs 17 0x40b8b052b271b4a02170a0b8b0a8b184a07450747183b4538743a043804370434031))).map Grid.toRows)
private def box10459_5_gram11_run0 : Option (Grid 12) := box10459_5_gram11_run0Rows.map Grid.ofRows
private theorem box10459_5_gram11_run0_eq : (box10459_5_gram9_right.bind (run row10459Orientation.signs 17 0x40b8b052b271b4a02170a0b8b0a8b184a07450747183b4538743a043804370434031)) = box10459_5_gram11_run0 := by decide +kernel

private theorem box10459_5_gram11_run : box10459_5_gram9_right.bind (run row10459Orientation.signs 17 0x40b8b052b271b4a02170a0b8b0a8b184a07450747183b4538743a043804370434031) = box10459_5_gram11_run0 :=
  box10459_5_gram11_run0_eq

def box10459_5_gram11 : Tree 12 := .close 17 0x40b8b052b271b4a02170a0b8b0a8b184a07450747183b4538743a043804370434031
private theorem box10459_5_gram11_checked : box10459_5_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box10459_5_gram11_run (by decide +kernel)

def box10459_5_gram9 : Tree 12 := .split 29 0xb052b271b1845074b4538740b3a8a397b7957495935495a7b084a9745374b083b453b3a8a397749593545374a0542170534095a75497a9747043 3 4 (68935834562411) box10459_5_gram10 box10459_5_gram11
private theorem box10459_5_gram9_checked : box10459_5_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_5_gram9_run box10459_5_gram9_left_eq box10459_5_gram9_right_eq box10459_5_gram10_checked box10459_5_gram11_checked

def box10459_5_gram3 : Tree 12 := .split 6 0x814340314380403143804031 4 7 (-78783892374805) box10459_5_gram4 box10459_5_gram9
private theorem box10459_5_gram3_checked : box10459_5_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_5_gram3_run box10459_5_gram3_left_eq box10459_5_gram3_right_eq box10459_5_gram4_checked box10459_5_gram9_checked

private def box10459_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram2_right.bind (run row10459Orientation.signs 32 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240a14021304310b3a8a0438043504342314031a840324021304310539793a4b184b4a38143a0438043a04142314031324043104210a18381434031431042a34031))).map Grid.toRows)
private def box10459_5_gram12_run0 : Option (Grid 12) := box10459_5_gram12_run0Rows.map Grid.ofRows
private theorem box10459_5_gram12_run0_eq : (box10459_5_gram2_right.bind (run row10459Orientation.signs 32 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240a14021304310b3a8a0438043504342314031a840324021304310539793a4b184b4a38143a0438043a04142314031324043104210a18381434031431042a34031)) = box10459_5_gram12_run0 := by decide +kernel

private def box10459_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram12_run0.bind (run row10459Orientation.signs 32 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240))).map Grid.toRows)
private def box10459_5_gram12_run32 : Option (Grid 12) := box10459_5_gram12_run32Rows.map Grid.ofRows
private theorem box10459_5_gram12_run32_eq : (box10459_5_gram12_run0.bind (run row10459Orientation.signs 32 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240)) = box10459_5_gram12_run32 := by decide +kernel

private def box10459_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_5_gram12_run32.bind (run row10459Orientation.signs 2 0xb09690a4))).map Grid.toRows)
private def box10459_5_gram12_run64 : Option (Grid 12) := box10459_5_gram12_run64Rows.map Grid.ofRows
private theorem box10459_5_gram12_run64_eq : (box10459_5_gram12_run32.bind (run row10459Orientation.signs 2 0xb09690a4)) = box10459_5_gram12_run64 := by decide +kernel

private theorem box10459_5_gram12_run : box10459_5_gram2_right.bind (run row10459Orientation.signs 66 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240a14021304310b3a8a0438043504342314031a840324021304310539793a4b184b4a38143a0438043a04142314031324043104210a18381434031431042a34031) = box10459_5_gram12_run64 :=
  run_from_eq row10459Orientation.signs 32 34 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240a14021304310b3a8a0438043504342314031a840324021304310539793a4b184b4a38143a0438043a04142314031324043104210a18381434031431042a34031 box10459_5_gram12_run0_eq (run_from_eq row10459Orientation.signs 32 2 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240 box10459_5_gram12_run32_eq (box10459_5_gram12_run64_eq))

def box10459_5_gram12 : Tree 12 := .close 66 0xb09690a4b084a0b26072b432b9714231b721b940b24032402130b420b4a8b3a8b1a8b0a842a591a490a4a2b3b2a3a243a1438143a04380437043b05242314031a8403240a14021304310b3a8a0438043504342314031a840324021304310539793a4b184b4a38143a0438043a04142314031324043104210a18381434031431042a34031
private theorem box10459_5_gram12_checked : box10459_5_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_5_gram12_run (by decide +kernel)

def box10459_5_gram2 : Tree 12 := .split 10 0x4310a97440314380431040314380431040314380 3 4 (91899337755125) box10459_5_gram3 box10459_5_gram12
private theorem box10459_5_gram2_checked : box10459_5_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_5_gram2_run box10459_5_gram2_left_eq box10459_5_gram2_right_eq box10459_5_gram3_checked box10459_5_gram12_checked

def box10459_5_gram0 : Tree 12 := .split 6 0xb0832130b3a8429692763270 4 7 (-117183125769715) box10459_5_gram1 box10459_5_gram2
private theorem box10459_5_gram0_checked : box10459_5_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_5_start = true :=
  Tree.checkToFrom_split_eq box10459_5_gram0_run box10459_5_gram0_left_eq box10459_5_gram0_right_eq box10459_5_gram1_checked box10459_5_gram2_checked

def box10459_5 : CoherenceTree 12 := .box box10459_5_gram0

theorem box10459_5_checked : box10459_5.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10459_5_gram0)
    box10459_5_start_eq box10459_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
