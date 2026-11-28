module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13229_2_start : Option (Grid 12) := box13229_2_startRows.map Grid.ofRows
private theorem box13229_2_start_eq : (some (angleStart row13229Pattern row13229Cuts (204526754952379, 204896190859312))) = box13229_2_start := by decide +kernel

private def box13229_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_start.bind (run row13229Orientation.signs 13 0x42a6a2962130321092a6a29692a6a29661a4b694a08321303210))).map Grid.toRows)
private def box13229_2_gram0_run0 : Option (Grid 12) := box13229_2_gram0_run0Rows.map Grid.ofRows
private theorem box13229_2_gram0_run0_eq : (box13229_2_start.bind (run row13229Orientation.signs 13 0x42a6a2962130321092a6a29692a6a29661a4b694a08321303210)) = box13229_2_gram0_run0 := by decide +kernel

private theorem box13229_2_gram0_run : box13229_2_start.bind (run row13229Orientation.signs 13 0x42a6a2962130321092a6a29692a6a29661a4b694a08321303210) = box13229_2_gram0_run0 :=
  box13229_2_gram0_run0_eq

private def box13229_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram0_run0 0 0 3 10 (-110324860391599) false).map Grid.toRows)
private def box13229_2_gram0_left : Option (Grid 12) := box13229_2_gram0_leftRows.map Grid.ofRows
private theorem box13229_2_gram0_left_eq : splitChild? row13229Orientation.signs box13229_2_gram0_run0 0 0 3 10 (-110324860391599) false = box13229_2_gram0_left := by decide +kernel

private def box13229_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram0_run0 0 0 3 10 (-110324860391599) true).map Grid.toRows)
private def box13229_2_gram0_right : Option (Grid 12) := box13229_2_gram0_rightRows.map Grid.ofRows
private theorem box13229_2_gram0_right_eq : splitChild? row13229Orientation.signs box13229_2_gram0_run0 0 0 3 10 (-110324860391599) true = box13229_2_gram0_right := by decide +kernel

private def box13229_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1))).map Grid.toRows)
private def box13229_2_gram1_run0 : Option (Grid 12) := box13229_2_gram1_run0Rows.map Grid.ofRows
private theorem box13229_2_gram1_run0_eq : (box13229_2_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1)) = box13229_2_gram1_run0 := by decide +kernel

private theorem box13229_2_gram1_run : box13229_2_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1) = box13229_2_gram1_run0 :=
  box13229_2_gram1_run0_eq

private def box13229_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram1_run0 0 0 3 4 (77747045627367) false).map Grid.toRows)
private def box13229_2_gram1_left : Option (Grid 12) := box13229_2_gram1_leftRows.map Grid.ofRows
private theorem box13229_2_gram1_left_eq : splitChild? row13229Orientation.signs box13229_2_gram1_run0 0 0 3 4 (77747045627367) false = box13229_2_gram1_left := by decide +kernel

private def box13229_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram1_run0 0 0 3 4 (77747045627367) true).map Grid.toRows)
private def box13229_2_gram1_right : Option (Grid 12) := box13229_2_gram1_rightRows.map Grid.ofRows
private theorem box13229_2_gram1_right_eq : splitChild? row13229Orientation.signs box13229_2_gram1_run0 0 0 3 4 (77747045627367) true = box13229_2_gram1_right := by decide +kernel

private def box13229_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram1_left.bind (run row13229Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box13229_2_gram2_run0 : Option (Grid 12) := box13229_2_gram2_run0Rows.map Grid.ofRows
private theorem box13229_2_gram2_run0_eq : (box13229_2_gram1_left.bind (run row13229Orientation.signs 1 0xb3a7)) = box13229_2_gram2_run0 := by decide +kernel

private theorem box13229_2_gram2_run : box13229_2_gram1_left.bind (run row13229Orientation.signs 1 0xb3a7) = box13229_2_gram2_run0 :=
  box13229_2_gram2_run0_eq

private def box13229_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram2_run0 0 0 3 10 (-146236053148046) false).map Grid.toRows)
private def box13229_2_gram2_left : Option (Grid 12) := box13229_2_gram2_leftRows.map Grid.ofRows
private theorem box13229_2_gram2_left_eq : splitChild? row13229Orientation.signs box13229_2_gram2_run0 0 0 3 10 (-146236053148046) false = box13229_2_gram2_left := by decide +kernel

private def box13229_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram2_run0 0 0 3 10 (-146236053148046) true).map Grid.toRows)
private def box13229_2_gram2_right : Option (Grid 12) := box13229_2_gram2_rightRows.map Grid.ofRows
private theorem box13229_2_gram2_right_eq : splitChild? row13229Orientation.signs box13229_2_gram2_run0 0 0 3 10 (-146236053148046) true = box13229_2_gram2_right := by decide +kernel

private def box13229_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram2_left.bind (run row13229Orientation.signs 2 0xa083ba43))).map Grid.toRows)
private def box13229_2_gram3_run0 : Option (Grid 12) := box13229_2_gram3_run0Rows.map Grid.ofRows
private theorem box13229_2_gram3_run0_eq : (box13229_2_gram2_left.bind (run row13229Orientation.signs 2 0xa083ba43)) = box13229_2_gram3_run0 := by decide +kernel

private theorem box13229_2_gram3_run : box13229_2_gram2_left.bind (run row13229Orientation.signs 2 0xa083ba43) = box13229_2_gram3_run0 :=
  box13229_2_gram3_run0_eq

private def box13229_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram3_run0 0 0 3 4 (46750287775626) false).map Grid.toRows)
private def box13229_2_gram3_left : Option (Grid 12) := box13229_2_gram3_leftRows.map Grid.ofRows
private theorem box13229_2_gram3_left_eq : splitChild? row13229Orientation.signs box13229_2_gram3_run0 0 0 3 4 (46750287775626) false = box13229_2_gram3_left := by decide +kernel

private def box13229_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram3_run0 0 0 3 4 (46750287775626) true).map Grid.toRows)
private def box13229_2_gram3_right : Option (Grid 12) := box13229_2_gram3_rightRows.map Grid.ofRows
private theorem box13229_2_gram3_right_eq : splitChild? row13229Orientation.signs box13229_2_gram3_run0 0 0 3 4 (46750287775626) true = box13229_2_gram3_right := by decide +kernel

private def box13229_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram3_left.bind (run row13229Orientation.signs 17 0xa23032b992a6a29692b3b9433260b3a7ba736043a031b3a793a463a4a39463944031))).map Grid.toRows)
private def box13229_2_gram4_run0 : Option (Grid 12) := box13229_2_gram4_run0Rows.map Grid.ofRows
private theorem box13229_2_gram4_run0_eq : (box13229_2_gram3_left.bind (run row13229Orientation.signs 17 0xa23032b992a6a29692b3b9433260b3a7ba736043a031b3a793a463a4a39463944031)) = box13229_2_gram4_run0 := by decide +kernel

private theorem box13229_2_gram4_run : box13229_2_gram3_left.bind (run row13229Orientation.signs 17 0xa23032b992a6a29692b3b9433260b3a7ba736043a031b3a793a463a4a39463944031) = box13229_2_gram4_run0 :=
  box13229_2_gram4_run0_eq

def box13229_2_gram4 : Tree 12 := .close 17 0xa23032b992a6a29692b3b9433260b3a7ba736043a031b3a793a463a4a39463944031
private theorem box13229_2_gram4_checked : box13229_2_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_2_gram4_run (by decide +kernel)

private def box13229_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram3_right.bind (run row13229Orientation.signs 1 0x94a3))).map Grid.toRows)
private def box13229_2_gram5_run0 : Option (Grid 12) := box13229_2_gram5_run0Rows.map Grid.ofRows
private theorem box13229_2_gram5_run0_eq : (box13229_2_gram3_right.bind (run row13229Orientation.signs 1 0x94a3)) = box13229_2_gram5_run0 := by decide +kernel

private theorem box13229_2_gram5_run : box13229_2_gram3_right.bind (run row13229Orientation.signs 1 0x94a3) = box13229_2_gram5_run0 :=
  box13229_2_gram5_run0_eq

def box13229_2_gram5 : Tree 12 := .close 1 0x94a3
private theorem box13229_2_gram5_checked : box13229_2_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram5_run (by decide +kernel)

def box13229_2_gram3 : Tree 12 := .split 2 0xa083ba43 3 4 (46750287775626) box13229_2_gram4 box13229_2_gram5
private theorem box13229_2_gram3_checked : box13229_2_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram3_run box13229_2_gram3_left_eq box13229_2_gram3_right_eq box13229_2_gram4_checked box13229_2_gram5_checked

private def box13229_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3))).map Grid.toRows)
private def box13229_2_gram6_run0 : Option (Grid 12) := box13229_2_gram6_run0Rows.map Grid.ofRows
private theorem box13229_2_gram6_run0_eq : (box13229_2_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3)) = box13229_2_gram6_run0 := by decide +kernel

private theorem box13229_2_gram6_run : box13229_2_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3) = box13229_2_gram6_run0 :=
  box13229_2_gram6_run0_eq

private def box13229_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram6_run0 0 0 3 4 (46750287775626) false).map Grid.toRows)
private def box13229_2_gram6_left : Option (Grid 12) := box13229_2_gram6_leftRows.map Grid.ofRows
private theorem box13229_2_gram6_left_eq : splitChild? row13229Orientation.signs box13229_2_gram6_run0 0 0 3 4 (46750287775626) false = box13229_2_gram6_left := by decide +kernel

private def box13229_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram6_run0 0 0 3 4 (46750287775626) true).map Grid.toRows)
private def box13229_2_gram6_right : Option (Grid 12) := box13229_2_gram6_rightRows.map Grid.ofRows
private theorem box13229_2_gram6_right_eq : splitChild? row13229Orientation.signs box13229_2_gram6_run0 0 0 3 4 (46750287775626) true = box13229_2_gram6_right := by decide +kernel

private def box13229_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram6_left.bind (run row13229Orientation.signs 2 0x63944031))).map Grid.toRows)
private def box13229_2_gram7_run0 : Option (Grid 12) := box13229_2_gram7_run0Rows.map Grid.ofRows
private theorem box13229_2_gram7_run0_eq : (box13229_2_gram6_left.bind (run row13229Orientation.signs 2 0x63944031)) = box13229_2_gram7_run0 := by decide +kernel

private theorem box13229_2_gram7_run : box13229_2_gram6_left.bind (run row13229Orientation.signs 2 0x63944031) = box13229_2_gram7_run0 :=
  box13229_2_gram7_run0_eq

private def box13229_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram7_run0 0 0 3 10 (-128280456769823) false).map Grid.toRows)
private def box13229_2_gram7_left : Option (Grid 12) := box13229_2_gram7_leftRows.map Grid.ofRows
private theorem box13229_2_gram7_left_eq : splitChild? row13229Orientation.signs box13229_2_gram7_run0 0 0 3 10 (-128280456769823) false = box13229_2_gram7_left := by decide +kernel

private def box13229_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram7_run0 0 0 3 10 (-128280456769823) true).map Grid.toRows)
private def box13229_2_gram7_right : Option (Grid 12) := box13229_2_gram7_rightRows.map Grid.ofRows
private theorem box13229_2_gram7_right_eq : splitChild? row13229Orientation.signs box13229_2_gram7_run0 0 0 3 10 (-128280456769823) true = box13229_2_gram7_right := by decide +kernel

private def box13229_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43))).map Grid.toRows)
private def box13229_2_gram8_run0 : Option (Grid 12) := box13229_2_gram8_run0Rows.map Grid.ofRows
private theorem box13229_2_gram8_run0_eq : (box13229_2_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43)) = box13229_2_gram8_run0 := by decide +kernel

private theorem box13229_2_gram8_run : box13229_2_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43) = box13229_2_gram8_run0 :=
  box13229_2_gram8_run0_eq

private def box13229_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram8_run0 0 0 3 4 (31251908849756) false).map Grid.toRows)
private def box13229_2_gram8_left : Option (Grid 12) := box13229_2_gram8_leftRows.map Grid.ofRows
private theorem box13229_2_gram8_left_eq : splitChild? row13229Orientation.signs box13229_2_gram8_run0 0 0 3 4 (31251908849756) false = box13229_2_gram8_left := by decide +kernel

private def box13229_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram8_run0 0 0 3 4 (31251908849756) true).map Grid.toRows)
private def box13229_2_gram8_right : Option (Grid 12) := box13229_2_gram8_rightRows.map Grid.ofRows
private theorem box13229_2_gram8_right_eq : splitChild? row13229Orientation.signs box13229_2_gram8_run0 0 0 3 4 (31251908849756) true = box13229_2_gram8_right := by decide +kernel

private def box13229_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram8_left.bind (run row13229Orientation.signs 11 0x32b4326442b3b2634263b6433260634063a460434031))).map Grid.toRows)
private def box13229_2_gram9_run0 : Option (Grid 12) := box13229_2_gram9_run0Rows.map Grid.ofRows
private theorem box13229_2_gram9_run0_eq : (box13229_2_gram8_left.bind (run row13229Orientation.signs 11 0x32b4326442b3b2634263b6433260634063a460434031)) = box13229_2_gram9_run0 := by decide +kernel

private theorem box13229_2_gram9_run : box13229_2_gram8_left.bind (run row13229Orientation.signs 11 0x32b4326442b3b2634263b6433260634063a460434031) = box13229_2_gram9_run0 :=
  box13229_2_gram9_run0_eq

def box13229_2_gram9 : Tree 12 := .close 11 0x32b4326442b3b2634263b6433260634063a460434031
private theorem box13229_2_gram9_checked : box13229_2_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_2_gram9_run (by decide +kernel)

private def box13229_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_2_gram10_run0 : Option (Grid 12) := box13229_2_gram10_run0Rows.map Grid.ofRows
private theorem box13229_2_gram10_run0_eq : (box13229_2_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_2_gram10_run0 := by decide +kernel

private theorem box13229_2_gram10_run : box13229_2_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_2_gram10_run0 :=
  box13229_2_gram10_run0_eq

def box13229_2_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_2_gram10_checked : box13229_2_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram10_run (by decide +kernel)

def box13229_2_gram8 : Tree 12 := .split 3 0xb3a763a4ba43 3 4 (31251908849756) box13229_2_gram9 box13229_2_gram10
private theorem box13229_2_gram8_checked : box13229_2_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram8_run box13229_2_gram8_left_eq box13229_2_gram8_right_eq box13229_2_gram9_checked box13229_2_gram10_checked

private def box13229_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram7_right.bind (run row13229Orientation.signs 2 0x604363a4))).map Grid.toRows)
private def box13229_2_gram11_run0 : Option (Grid 12) := box13229_2_gram11_run0Rows.map Grid.ofRows
private theorem box13229_2_gram11_run0_eq : (box13229_2_gram7_right.bind (run row13229Orientation.signs 2 0x604363a4)) = box13229_2_gram11_run0 := by decide +kernel

private theorem box13229_2_gram11_run : box13229_2_gram7_right.bind (run row13229Orientation.signs 2 0x604363a4) = box13229_2_gram11_run0 :=
  box13229_2_gram11_run0_eq

private def box13229_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram11_run0 0 0 3 4 (31251908849756) false).map Grid.toRows)
private def box13229_2_gram11_left : Option (Grid 12) := box13229_2_gram11_leftRows.map Grid.ofRows
private theorem box13229_2_gram11_left_eq : splitChild? row13229Orientation.signs box13229_2_gram11_run0 0 0 3 4 (31251908849756) false = box13229_2_gram11_left := by decide +kernel

private def box13229_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram11_run0 0 0 3 4 (31251908849756) true).map Grid.toRows)
private def box13229_2_gram11_right : Option (Grid 12) := box13229_2_gram11_rightRows.map Grid.ofRows
private theorem box13229_2_gram11_right_eq : splitChild? row13229Orientation.signs box13229_2_gram11_run0 0 0 3 4 (31251908849756) true = box13229_2_gram11_right := by decide +kernel

private def box13229_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram11_left.bind (run row13229Orientation.signs 17 0x4320321032b44263b24332402140b3a7b2a34263ba433260b3a763a4ba4360434031))).map Grid.toRows)
private def box13229_2_gram12_run0 : Option (Grid 12) := box13229_2_gram12_run0Rows.map Grid.ofRows
private theorem box13229_2_gram12_run0_eq : (box13229_2_gram11_left.bind (run row13229Orientation.signs 17 0x4320321032b44263b24332402140b3a7b2a34263ba433260b3a763a4ba4360434031)) = box13229_2_gram12_run0 := by decide +kernel

private theorem box13229_2_gram12_run : box13229_2_gram11_left.bind (run row13229Orientation.signs 17 0x4320321032b44263b24332402140b3a7b2a34263ba433260b3a763a4ba4360434031) = box13229_2_gram12_run0 :=
  box13229_2_gram12_run0_eq

def box13229_2_gram12 : Tree 12 := .close 17 0x4320321032b44263b24332402140b3a7b2a34263ba433260b3a763a4ba4360434031
private theorem box13229_2_gram12_checked : box13229_2_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_2_gram12_run (by decide +kernel)

private def box13229_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram11_right.bind (run row13229Orientation.signs 5 0x64306320604340316340))).map Grid.toRows)
private def box13229_2_gram13_run0 : Option (Grid 12) := box13229_2_gram13_run0Rows.map Grid.ofRows
private theorem box13229_2_gram13_run0_eq : (box13229_2_gram11_right.bind (run row13229Orientation.signs 5 0x64306320604340316340)) = box13229_2_gram13_run0 := by decide +kernel

private theorem box13229_2_gram13_run : box13229_2_gram11_right.bind (run row13229Orientation.signs 5 0x64306320604340316340) = box13229_2_gram13_run0 :=
  box13229_2_gram13_run0_eq

def box13229_2_gram13 : Tree 12 := .close 5 0x64306320604340316340
private theorem box13229_2_gram13_checked : box13229_2_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram13_run (by decide +kernel)

def box13229_2_gram11 : Tree 12 := .split 2 0x604363a4 3 4 (31251908849756) box13229_2_gram12 box13229_2_gram13
private theorem box13229_2_gram11_checked : box13229_2_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_2_gram11_run box13229_2_gram11_left_eq box13229_2_gram11_right_eq box13229_2_gram12_checked box13229_2_gram13_checked

def box13229_2_gram7 : Tree 12 := .split 2 0x63944031 3 10 (-128280456769823) box13229_2_gram8 box13229_2_gram11
private theorem box13229_2_gram7_checked : box13229_2_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram7_run box13229_2_gram7_left_eq box13229_2_gram7_right_eq box13229_2_gram8_checked box13229_2_gram11_checked

private def box13229_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram6_right.bind (run row13229Orientation.signs 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031))).map Grid.toRows)
private def box13229_2_gram14_run0 : Option (Grid 12) := box13229_2_gram14_run0Rows.map Grid.ofRows
private theorem box13229_2_gram14_run0_eq : (box13229_2_gram6_right.bind (run row13229Orientation.signs 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031)) = box13229_2_gram14_run0 := by decide +kernel

private theorem box13229_2_gram14_run : box13229_2_gram6_right.bind (run row13229Orientation.signs 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031) = box13229_2_gram14_run0 :=
  box13229_2_gram14_run0_eq

def box13229_2_gram14 : Tree 12 := .close 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031
private theorem box13229_2_gram14_checked : box13229_2_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram14_run (by decide +kernel)

def box13229_2_gram6 : Tree 12 := .split 2 0xb07370a3 3 4 (46750287775626) box13229_2_gram7 box13229_2_gram14
private theorem box13229_2_gram6_checked : box13229_2_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_2_gram6_run box13229_2_gram6_left_eq box13229_2_gram6_right_eq box13229_2_gram7_checked box13229_2_gram14_checked

def box13229_2_gram2 : Tree 12 := .split 1 0xb3a7 3 10 (-146236053148046) box13229_2_gram3 box13229_2_gram6
private theorem box13229_2_gram2_checked : box13229_2_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram2_run box13229_2_gram2_left_eq box13229_2_gram2_right_eq box13229_2_gram3_checked box13229_2_gram6_checked

private def box13229_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a39484a3ba434031))).map Grid.toRows)
private def box13229_2_gram15_run0 : Option (Grid 12) := box13229_2_gram15_run0Rows.map Grid.ofRows
private theorem box13229_2_gram15_run0_eq : (box13229_2_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a39484a3ba434031)) = box13229_2_gram15_run0 := by decide +kernel

private theorem box13229_2_gram15_run : box13229_2_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a39484a3ba434031) = box13229_2_gram15_run0 :=
  box13229_2_gram15_run0_eq

def box13229_2_gram15 : Tree 12 := .close 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a39484a3ba434031
private theorem box13229_2_gram15_checked : box13229_2_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram15_run (by decide +kernel)

def box13229_2_gram1 : Tree 12 := .split 3 0xa083ba4343a1 3 4 (77747045627367) box13229_2_gram2 box13229_2_gram15
private theorem box13229_2_gram1_checked : box13229_2_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram1_run box13229_2_gram1_left_eq box13229_2_gram1_right_eq box13229_2_gram2_checked box13229_2_gram15_checked

private theorem box13229_2_gram16_run : box13229_2_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_2_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_2_gram0_right

private def box13229_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram0_right 0 0 3 4 (105053565890281) false).map Grid.toRows)
private def box13229_2_gram16_left : Option (Grid 12) := box13229_2_gram16_leftRows.map Grid.ofRows
private theorem box13229_2_gram16_left_eq : splitChild? row13229Orientation.signs box13229_2_gram0_right 0 0 3 4 (105053565890281) false = box13229_2_gram16_left := by decide +kernel

private def box13229_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram0_right 0 0 3 4 (105053565890281) true).map Grid.toRows)
private def box13229_2_gram16_right : Option (Grid 12) := box13229_2_gram16_rightRows.map Grid.ofRows
private theorem box13229_2_gram16_right_eq : splitChild? row13229Orientation.signs box13229_2_gram0_right 0 0 3 4 (105053565890281) true = box13229_2_gram16_right := by decide +kernel

private theorem box13229_2_gram17_run : box13229_2_gram16_left.bind (run row13229Orientation.signs 0 0x0) = box13229_2_gram16_left :=
  run_from_zero row13229Orientation.signs 0 box13229_2_gram16_left

private def box13229_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram16_left 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box13229_2_gram17_left : Option (Grid 12) := box13229_2_gram17_leftRows.map Grid.ofRows
private theorem box13229_2_gram17_left_eq : splitChild? row13229Orientation.signs box13229_2_gram16_left 0 0 3 10 (-63039195157743) false = box13229_2_gram17_left := by decide +kernel

private def box13229_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram16_left 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box13229_2_gram17_right : Option (Grid 12) := box13229_2_gram17_rightRows.map Grid.ofRows
private theorem box13229_2_gram17_right_eq : splitChild? row13229Orientation.signs box13229_2_gram16_left 0 0 3 10 (-63039195157743) true = box13229_2_gram17_right := by decide +kernel

private def box13229_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_2_gram18_run0 : Option (Grid 12) := box13229_2_gram18_run0Rows.map Grid.ofRows
private theorem box13229_2_gram18_run0_eq : (box13229_2_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_2_gram18_run0 := by decide +kernel

private theorem box13229_2_gram18_run : box13229_2_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_2_gram18_run0 :=
  box13229_2_gram18_run0_eq

private def box13229_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram18_run0 0 0 3 4 (60403547907083) false).map Grid.toRows)
private def box13229_2_gram18_left : Option (Grid 12) := box13229_2_gram18_leftRows.map Grid.ofRows
private theorem box13229_2_gram18_left_eq : splitChild? row13229Orientation.signs box13229_2_gram18_run0 0 0 3 4 (60403547907083) false = box13229_2_gram18_left := by decide +kernel

private def box13229_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram18_run0 0 0 3 4 (60403547907083) true).map Grid.toRows)
private def box13229_2_gram18_right : Option (Grid 12) := box13229_2_gram18_rightRows.map Grid.ofRows
private theorem box13229_2_gram18_right_eq : splitChild? row13229Orientation.signs box13229_2_gram18_run0 0 0 3 4 (60403547907083) true = box13229_2_gram18_right := by decide +kernel

private def box13229_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram18_left.bind (run row13229Orientation.signs 4 0x639493a481434031))).map Grid.toRows)
private def box13229_2_gram19_run0 : Option (Grid 12) := box13229_2_gram19_run0Rows.map Grid.ofRows
private theorem box13229_2_gram19_run0_eq : (box13229_2_gram18_left.bind (run row13229Orientation.signs 4 0x639493a481434031)) = box13229_2_gram19_run0 := by decide +kernel

private theorem box13229_2_gram19_run : box13229_2_gram18_left.bind (run row13229Orientation.signs 4 0x639493a481434031) = box13229_2_gram19_run0 :=
  box13229_2_gram19_run0_eq

private def box13229_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram19_run0 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box13229_2_gram19_left : Option (Grid 12) := box13229_2_gram19_leftRows.map Grid.ofRows
private theorem box13229_2_gram19_left_eq : splitChild? row13229Orientation.signs box13229_2_gram19_run0 0 0 3 10 (-86682027774671) false = box13229_2_gram19_left := by decide +kernel

private def box13229_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram19_run0 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box13229_2_gram19_right : Option (Grid 12) := box13229_2_gram19_rightRows.map Grid.ofRows
private theorem box13229_2_gram19_right_eq : splitChild? row13229Orientation.signs box13229_2_gram19_run0 0 0 3 10 (-86682027774671) true = box13229_2_gram19_right := by decide +kernel

private def box13229_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram19_left.bind (run row13229Orientation.signs 10 0x429692a6a29692a6a23076a3a03163a481a3a083))).map Grid.toRows)
private def box13229_2_gram20_run0 : Option (Grid 12) := box13229_2_gram20_run0Rows.map Grid.ofRows
private theorem box13229_2_gram20_run0_eq : (box13229_2_gram19_left.bind (run row13229Orientation.signs 10 0x429692a6a29692a6a23076a3a03163a481a3a083)) = box13229_2_gram20_run0 := by decide +kernel

private theorem box13229_2_gram20_run : box13229_2_gram19_left.bind (run row13229Orientation.signs 10 0x429692a6a29692a6a23076a3a03163a481a3a083) = box13229_2_gram20_run0 :=
  box13229_2_gram20_run0_eq

private def box13229_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram20_run0 0 0 3 4 (38078538915484) false).map Grid.toRows)
private def box13229_2_gram20_left : Option (Grid 12) := box13229_2_gram20_leftRows.map Grid.ofRows
private theorem box13229_2_gram20_left_eq : splitChild? row13229Orientation.signs box13229_2_gram20_run0 0 0 3 4 (38078538915484) false = box13229_2_gram20_left := by decide +kernel

private def box13229_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram20_run0 0 0 3 4 (38078538915484) true).map Grid.toRows)
private def box13229_2_gram20_right : Option (Grid 12) := box13229_2_gram20_rightRows.map Grid.ofRows
private theorem box13229_2_gram20_right_eq : splitChild? row13229Orientation.signs box13229_2_gram20_run0 0 0 3 4 (38078538915484) true = box13229_2_gram20_right := by decide +kernel

private def box13229_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram20_left.bind (run row13229Orientation.signs 10 0x8493746387a193a463a4619491438143a0434031))).map Grid.toRows)
private def box13229_2_gram21_run0 : Option (Grid 12) := box13229_2_gram21_run0Rows.map Grid.ofRows
private theorem box13229_2_gram21_run0_eq : (box13229_2_gram20_left.bind (run row13229Orientation.signs 10 0x8493746387a193a463a4619491438143a0434031)) = box13229_2_gram21_run0 := by decide +kernel

private theorem box13229_2_gram21_run : box13229_2_gram20_left.bind (run row13229Orientation.signs 10 0x8493746387a193a463a4619491438143a0434031) = box13229_2_gram21_run0 :=
  box13229_2_gram21_run0_eq

private def box13229_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram21_run0 0 0 3 10 (-98503444083135) false).map Grid.toRows)
private def box13229_2_gram21_left : Option (Grid 12) := box13229_2_gram21_leftRows.map Grid.ofRows
private theorem box13229_2_gram21_left_eq : splitChild? row13229Orientation.signs box13229_2_gram21_run0 0 0 3 10 (-98503444083135) false = box13229_2_gram21_left := by decide +kernel

private def box13229_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram21_run0 0 0 3 10 (-98503444083135) true).map Grid.toRows)
private def box13229_2_gram21_right : Option (Grid 12) := box13229_2_gram21_rightRows.map Grid.ofRows
private theorem box13229_2_gram21_right_eq : splitChild? row13229Orientation.signs box13229_2_gram21_run0 0 0 3 10 (-98503444083135) true = box13229_2_gram21_right := by decide +kernel

private def box13229_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram21_left.bind (run row13229Orientation.signs 32 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321214021306120321072b9b29792a621a3a2634263603272613240213072634263b6436143604332a0a2307230b3a776a463a487a374a371a370a3ba43a043a031))).map Grid.toRows)
private def box13229_2_gram22_run0 : Option (Grid 12) := box13229_2_gram22_run0Rows.map Grid.ofRows
private theorem box13229_2_gram22_run0_eq : (box13229_2_gram21_left.bind (run row13229Orientation.signs 32 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321214021306120321072b9b29792a621a3a2634263603272613240213072634263b6436143604332a0a2307230b3a776a463a487a374a371a370a3ba43a043a031)) = box13229_2_gram22_run0 := by decide +kernel

private def box13229_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram22_run0.bind (run row13229Orientation.signs 13 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321))).map Grid.toRows)
private def box13229_2_gram22_run32 : Option (Grid 12) := box13229_2_gram22_run32Rows.map Grid.ofRows
private theorem box13229_2_gram22_run32_eq : (box13229_2_gram22_run0.bind (run row13229Orientation.signs 13 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321)) = box13229_2_gram22_run32 := by decide +kernel

private theorem box13229_2_gram22_run : box13229_2_gram21_left.bind (run row13229Orientation.signs 45 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321214021306120321072b9b29792a621a3a2634263603272613240213072634263b6436143604332a0a2307230b3a776a463a487a374a371a370a3ba43a043a031) = box13229_2_gram22_run32 :=
  run_from_eq row13229Orientation.signs 32 13 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321214021306120321072b9b29792a621a3a2634263603272613240213072634263b6436143604332a0a2307230b3a776a463a487a374a371a370a3ba43a043a031 box13229_2_gram22_run0_eq (box13229_2_gram22_run32_eq)

def box13229_2_gram22 : Tree 12 := .close 45 0xb29792a6b285b9a4b873a263ba43b36282a1a261726132616321214021306120321072b9b29792a621a3a2634263603272613240213072634263b6436143604332a0a2307230b3a776a463a487a374a371a370a3ba43a043a031
private theorem box13229_2_gram22_checked : box13229_2_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_2_gram22_run (by decide +kernel)

private def box13229_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram21_right.bind (run row13229Orientation.signs 27 0x76212130321072b9b29792a621a676a421a374837183a2637263614332a0a230213076a463a487a384a374a381a3a043a03132a0a230))).map Grid.toRows)
private def box13229_2_gram23_run0 : Option (Grid 12) := box13229_2_gram23_run0Rows.map Grid.ofRows
private theorem box13229_2_gram23_run0_eq : (box13229_2_gram21_right.bind (run row13229Orientation.signs 27 0x76212130321072b9b29792a621a676a421a374837183a2637263614332a0a230213076a463a487a384a374a381a3a043a03132a0a230)) = box13229_2_gram23_run0 := by decide +kernel

private theorem box13229_2_gram23_run : box13229_2_gram21_right.bind (run row13229Orientation.signs 27 0x76212130321072b9b29792a621a676a421a374837183a2637263614332a0a230213076a463a487a384a374a381a3a043a03132a0a230) = box13229_2_gram23_run0 :=
  box13229_2_gram23_run0_eq

def box13229_2_gram23 : Tree 12 := .close 27 0x76212130321072b9b29792a621a676a421a374837183a2637263614332a0a230213076a463a487a384a374a381a3a043a03132a0a230
private theorem box13229_2_gram23_checked : box13229_2_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram23_run (by decide +kernel)

def box13229_2_gram21 : Tree 12 := .split 10 0x8493746387a193a463a4619491438143a0434031 3 10 (-98503444083135) box13229_2_gram22 box13229_2_gram23
private theorem box13229_2_gram21_checked : box13229_2_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram21_run box13229_2_gram21_left_eq box13229_2_gram21_right_eq box13229_2_gram22_checked box13229_2_gram23_checked

private def box13229_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram20_right.bind (run row13229Orientation.signs 8 0x6043603263403240421063a460434031))).map Grid.toRows)
private def box13229_2_gram24_run0 : Option (Grid 12) := box13229_2_gram24_run0Rows.map Grid.ofRows
private theorem box13229_2_gram24_run0_eq : (box13229_2_gram20_right.bind (run row13229Orientation.signs 8 0x6043603263403240421063a460434031)) = box13229_2_gram24_run0 := by decide +kernel

private theorem box13229_2_gram24_run : box13229_2_gram20_right.bind (run row13229Orientation.signs 8 0x6043603263403240421063a460434031) = box13229_2_gram24_run0 :=
  box13229_2_gram24_run0_eq

def box13229_2_gram24 : Tree 12 := .close 8 0x6043603263403240421063a460434031
private theorem box13229_2_gram24_checked : box13229_2_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram24_run (by decide +kernel)

def box13229_2_gram20 : Tree 12 := .split 10 0x429692a6a29692a6a23076a3a03163a481a3a083 3 4 (38078538915484) box13229_2_gram21 box13229_2_gram24
private theorem box13229_2_gram20_checked : box13229_2_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram20_run box13229_2_gram20_left_eq box13229_2_gram20_right_eq box13229_2_gram21_checked box13229_2_gram24_checked

private def box13229_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram19_right.bind (run row13229Orientation.signs 20 0x63212130321021a663a232a1a26121306120321021a3604360324081843132a0a23063a481a3a031))).map Grid.toRows)
private def box13229_2_gram25_run0 : Option (Grid 12) := box13229_2_gram25_run0Rows.map Grid.ofRows
private theorem box13229_2_gram25_run0_eq : (box13229_2_gram19_right.bind (run row13229Orientation.signs 20 0x63212130321021a663a232a1a26121306120321021a3604360324081843132a0a23063a481a3a031)) = box13229_2_gram25_run0 := by decide +kernel

private theorem box13229_2_gram25_run : box13229_2_gram19_right.bind (run row13229Orientation.signs 20 0x63212130321021a663a232a1a26121306120321021a3604360324081843132a0a23063a481a3a031) = box13229_2_gram25_run0 :=
  box13229_2_gram25_run0_eq

def box13229_2_gram25 : Tree 12 := .close 20 0x63212130321021a663a232a1a26121306120321021a3604360324081843132a0a23063a481a3a031
private theorem box13229_2_gram25_checked : box13229_2_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram25_run (by decide +kernel)

def box13229_2_gram19 : Tree 12 := .split 4 0x639493a481434031 3 10 (-86682027774671) box13229_2_gram20 box13229_2_gram25
private theorem box13229_2_gram19_checked : box13229_2_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram19_run box13229_2_gram19_left_eq box13229_2_gram19_right_eq box13229_2_gram20_checked box13229_2_gram25_checked

private def box13229_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram18_right.bind (run row13229Orientation.signs 3 0x63a4a0414031))).map Grid.toRows)
private def box13229_2_gram26_run0 : Option (Grid 12) := box13229_2_gram26_run0Rows.map Grid.ofRows
private theorem box13229_2_gram26_run0_eq : (box13229_2_gram18_right.bind (run row13229Orientation.signs 3 0x63a4a0414031)) = box13229_2_gram26_run0 := by decide +kernel

private theorem box13229_2_gram26_run : box13229_2_gram18_right.bind (run row13229Orientation.signs 3 0x63a4a0414031) = box13229_2_gram26_run0 :=
  box13229_2_gram26_run0_eq

private def box13229_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram26_run0 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box13229_2_gram26_left : Option (Grid 12) := box13229_2_gram26_leftRows.map Grid.ofRows
private theorem box13229_2_gram26_left_eq : splitChild? row13229Orientation.signs box13229_2_gram26_run0 0 0 3 10 (-86682027774671) false = box13229_2_gram26_left := by decide +kernel

private def box13229_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram26_run0 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box13229_2_gram26_right : Option (Grid 12) := box13229_2_gram26_rightRows.map Grid.ofRows
private theorem box13229_2_gram26_right_eq : splitChild? row13229Orientation.signs box13229_2_gram26_run0 0 0 3 10 (-86682027774671) true = box13229_2_gram26_right := by decide +kernel

private def box13229_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram26_left.bind (run row13229Orientation.signs 8 0x429660a363a892a68640a23063a4a031))).map Grid.toRows)
private def box13229_2_gram27_run0 : Option (Grid 12) := box13229_2_gram27_run0Rows.map Grid.ofRows
private theorem box13229_2_gram27_run0_eq : (box13229_2_gram26_left.bind (run row13229Orientation.signs 8 0x429660a363a892a68640a23063a4a031)) = box13229_2_gram27_run0 := by decide +kernel

private theorem box13229_2_gram27_run : box13229_2_gram26_left.bind (run row13229Orientation.signs 8 0x429660a363a892a68640a23063a4a031) = box13229_2_gram27_run0 :=
  box13229_2_gram27_run0_eq

private def box13229_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram27_run0 0 0 3 4 (82728556898682) false).map Grid.toRows)
private def box13229_2_gram27_left : Option (Grid 12) := box13229_2_gram27_leftRows.map Grid.ofRows
private theorem box13229_2_gram27_left_eq : splitChild? row13229Orientation.signs box13229_2_gram27_run0 0 0 3 4 (82728556898682) false = box13229_2_gram27_left := by decide +kernel

private def box13229_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_2_gram27_run0 0 0 3 4 (82728556898682) true).map Grid.toRows)
private def box13229_2_gram27_right : Option (Grid 12) := box13229_2_gram27_rightRows.map Grid.ofRows
private theorem box13229_2_gram27_right_eq : splitChild? row13229Orientation.signs box13229_2_gram27_run0 0 0 3 4 (82728556898682) true = box13229_2_gram27_right := by decide +kernel

private def box13229_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram27_left.bind (run row13229Orientation.signs 7 0x436263403240421063a463944031))).map Grid.toRows)
private def box13229_2_gram28_run0 : Option (Grid 12) := box13229_2_gram28_run0Rows.map Grid.ofRows
private theorem box13229_2_gram28_run0_eq : (box13229_2_gram27_left.bind (run row13229Orientation.signs 7 0x436263403240421063a463944031)) = box13229_2_gram28_run0 := by decide +kernel

private theorem box13229_2_gram28_run : box13229_2_gram27_left.bind (run row13229Orientation.signs 7 0x436263403240421063a463944031) = box13229_2_gram28_run0 :=
  box13229_2_gram28_run0_eq

def box13229_2_gram28 : Tree 12 := .close 7 0x436263403240421063a463944031
private theorem box13229_2_gram28_checked : box13229_2_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box13229_2_gram28_run (by decide +kernel)

private def box13229_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram27_right.bind (run row13229Orientation.signs 7 0x806386406340431063a484a34031))).map Grid.toRows)
private def box13229_2_gram29_run0 : Option (Grid 12) := box13229_2_gram29_run0Rows.map Grid.ofRows
private theorem box13229_2_gram29_run0_eq : (box13229_2_gram27_right.bind (run row13229Orientation.signs 7 0x806386406340431063a484a34031)) = box13229_2_gram29_run0 := by decide +kernel

private theorem box13229_2_gram29_run : box13229_2_gram27_right.bind (run row13229Orientation.signs 7 0x806386406340431063a484a34031) = box13229_2_gram29_run0 :=
  box13229_2_gram29_run0_eq

def box13229_2_gram29 : Tree 12 := .close 7 0x806386406340431063a484a34031
private theorem box13229_2_gram29_checked : box13229_2_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram29_run (by decide +kernel)

def box13229_2_gram27 : Tree 12 := .split 8 0x429660a363a892a68640a23063a4a031 3 4 (82728556898682) box13229_2_gram28 box13229_2_gram29
private theorem box13229_2_gram27_checked : box13229_2_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram27_run box13229_2_gram27_left_eq box13229_2_gram27_right_eq box13229_2_gram28_checked box13229_2_gram29_checked

private def box13229_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram26_right.bind (run row13229Orientation.signs 8 0x312032a621a363a032a0a23060a3a031))).map Grid.toRows)
private def box13229_2_gram30_run0 : Option (Grid 12) := box13229_2_gram30_run0Rows.map Grid.ofRows
private theorem box13229_2_gram30_run0_eq : (box13229_2_gram26_right.bind (run row13229Orientation.signs 8 0x312032a621a363a032a0a23060a3a031)) = box13229_2_gram30_run0 := by decide +kernel

private theorem box13229_2_gram30_run : box13229_2_gram26_right.bind (run row13229Orientation.signs 8 0x312032a621a363a032a0a23060a3a031) = box13229_2_gram30_run0 :=
  box13229_2_gram30_run0_eq

def box13229_2_gram30 : Tree 12 := .close 8 0x312032a621a363a032a0a23060a3a031
private theorem box13229_2_gram30_checked : box13229_2_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram30_run (by decide +kernel)

def box13229_2_gram26 : Tree 12 := .split 3 0x63a4a0414031 3 10 (-86682027774671) box13229_2_gram27 box13229_2_gram30
private theorem box13229_2_gram26_checked : box13229_2_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_2_gram26_run box13229_2_gram26_left_eq box13229_2_gram26_right_eq box13229_2_gram27_checked box13229_2_gram30_checked

def box13229_2_gram18 : Tree 12 := .split 1 0xa083 3 4 (60403547907083) box13229_2_gram19 box13229_2_gram26
private theorem box13229_2_gram18_checked : box13229_2_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram18_run box13229_2_gram18_left_eq box13229_2_gram18_right_eq box13229_2_gram19_checked box13229_2_gram26_checked

private def box13229_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram17_right.bind (run row13229Orientation.signs 12 0x82a992a6a29682a1a2312130321092a621a3a230a08181a3))).map Grid.toRows)
private def box13229_2_gram31_run0 : Option (Grid 12) := box13229_2_gram31_run0Rows.map Grid.ofRows
private theorem box13229_2_gram31_run0_eq : (box13229_2_gram17_right.bind (run row13229Orientation.signs 12 0x82a992a6a29682a1a2312130321092a621a3a230a08181a3)) = box13229_2_gram31_run0 := by decide +kernel

private theorem box13229_2_gram31_run : box13229_2_gram17_right.bind (run row13229Orientation.signs 12 0x82a992a6a29682a1a2312130321092a621a3a230a08181a3) = box13229_2_gram31_run0 :=
  box13229_2_gram31_run0_eq

def box13229_2_gram31 : Tree 12 := .close 12 0x82a992a6a29682a1a2312130321092a621a3a230a08181a3
private theorem box13229_2_gram31_checked : box13229_2_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram31_run (by decide +kernel)

def box13229_2_gram17 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box13229_2_gram18 box13229_2_gram31
private theorem box13229_2_gram17_checked : box13229_2_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_2_gram17_run box13229_2_gram17_left_eq box13229_2_gram17_right_eq box13229_2_gram18_checked box13229_2_gram31_checked

private def box13229_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_2_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_2_gram32_run0 : Option (Grid 12) := box13229_2_gram32_run0Rows.map Grid.ofRows
private theorem box13229_2_gram32_run0_eq : (box13229_2_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_2_gram32_run0 := by decide +kernel

private theorem box13229_2_gram32_run : box13229_2_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_2_gram32_run0 :=
  box13229_2_gram32_run0_eq

def box13229_2_gram32 : Tree 12 := .close 1 0x3041
private theorem box13229_2_gram32_checked : box13229_2_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_2_gram32_run (by decide +kernel)

def box13229_2_gram16 : Tree 12 := .split 0 0x0 3 4 (105053565890281) box13229_2_gram17 box13229_2_gram32
private theorem box13229_2_gram16_checked : box13229_2_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_2_gram16_run box13229_2_gram16_left_eq box13229_2_gram16_right_eq box13229_2_gram17_checked box13229_2_gram32_checked

def box13229_2_gram0 : Tree 12 := .split 13 0x42a6a2962130321092a6a29692a6a29661a4b694a08321303210 3 10 (-110324860391599) box13229_2_gram1 box13229_2_gram16
private theorem box13229_2_gram0_checked : box13229_2_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_2_start = true :=
  Tree.checkToFrom_split_eq box13229_2_gram0_run box13229_2_gram0_left_eq box13229_2_gram0_right_eq box13229_2_gram1_checked box13229_2_gram16_checked

def box13229_2 : CoherenceTree 12 := .box box13229_2_gram0

theorem box13229_2_checked : box13229_2.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13229_2_gram0)
    box13229_2_start_eq box13229_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
